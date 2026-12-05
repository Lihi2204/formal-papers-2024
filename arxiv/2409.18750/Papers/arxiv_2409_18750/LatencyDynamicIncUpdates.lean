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

public import Papers.arxiv_2409_18750.LatencyDynamicState
import Mathlib.Tactic.Ring

/-!
# Single-Copy Incremental Latency Forest Updates (`addLabel`, `link`) (Section 4)

This module implements and verifies the single-copy incremental latency auxiliary-forest update
procedures (`addLabel` and `link`, `main.tex:549-568`), together with shared subforest cut/head
helpers reused by the decremental update module (`LatencyDynamicDecUpdates`), and the
uniform-latency `R = ∅` worst-case specializations (`cor:uniform_latencies`).

## Main definitions

* `latFilterGt`: guard filtering an optional block maximum against domination threshold `ℓm`.
* `latCopyCutAndDelHead`: Phase-1 helper cutting a node from `auxF` and deleting it from `ℋ_p`.
* `latPopHeadsInRange`: pop all heads `x ∈ ℋ_u` with `ℓm < x.arrival ∧ x < aMax`.
* `latCopyInsertNode`: single-copy 3-phase insertion shared by `addLabel` and `link`.

## Main results

* `latCopyAddLabel_spec`, `latCopyLink_spec`: exact `O((|R| + 1) log (M + 1))` `CostHoare` specs
  for `addLabel` and `link`.
* `latCopyAddLabel_uniform_spec`, `latCopyLink_uniform_spec`: worst-case `O(log (M + 1))`
  under `IsUniformLatency`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section LatencyIncUpdates

variable {V : Type} [LinearOrder V]

/-! ### Shared Subforest & Affected-Block Helpers -/

/-- Guard filtering an optional block maximum `m` against domination threshold `ℓm`. -/
@[expose] def latFilterGt (ℓm : WithBot ℤ) : Option (LatNode V) → Option (LatNode V)
  | some m => if ℓm < (m.arrival : WithBot ℤ) then some m else none
  | none => none

theorem latCopySubforestInv_of_inv (F : LatencyTemporalForest V)
    {e : (latCopyLowerSpec V).State} (h : latCopyInv F e) : latCopySubforestInv F ∅ e := by
  obtain ⟨haux, hD, hB, hH⟩ := h
  refine ⟨?_, fun x => ?_, fun x => ?_, hD, hB, fun v => by simpa using hH v⟩
  · rw [haux]; exact latAuxForest_verts F
  · simp only [Finset.notMem_empty, ↓reduceIte]; rw [haux]; exact latAuxForest_parent F x
  · simp only [Finset.notMem_empty, ↓reduceIte]; rw [haux]

theorem max_filter_lt_eq_finsetStrictPred_lat (S : Finset (LatNode V)) (a : LatNode V) :
    WithBot.recBotCoe (none : Option (LatNode V)) some
        ((S.filter (fun x => x < a)).max) =
      finsetStrictPred S a := by
  cases hm : (S.filter (fun x => x < a)).max with
  | bot =>
    rw [WithBot.recBotCoe_bot]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
    symm; rw [finsetStrictPred_eq_none_iff]
    intro x hx; exact not_lt.mp (hm hx)
  | coe m =>
    rw [WithBot.recBotCoe_coe]
    have hmem := Finset.mem_filter.mp (Finset.mem_of_max hm)
    symm; refine finsetStrictPred_eq_some_iff.mpr ⟨hmem.1, hmem.2, fun x hx hxa => ?_⟩
    exact Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hx, hxa⟩) hm

theorem latAffectedBlock_max_eq (F : LatencyTemporalForest V) (u : V) (ℓ α : ℤ) :
    latFilterGt (domThreshold (F.labels u) ℓ α)
      (WithBot.recBotCoe none some (((latAuxBlock F u).filter (fun x => x.arrival ≤ ℓ)).max)) =
      WithBot.recBotCoe none some (latAffectedBlock F u ℓ α).max := by
  let ℓm := domThreshold (F.labels u) ℓ α
  change latFilterGt ℓm _ = _
  cases hm : ((latAuxBlock F u).filter (fun x => x.arrival ≤ ℓ)).max with
  | bot =>
    rw [WithBot.recBotCoe_bot, latFilterGt]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
    have hA : latAffectedBlock F u ℓ α = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxf := (mem_latAffectedBlock_iff F).mp hx
      exact hm hxf.1 hxf.2.2
    rw [hA, Finset.max_empty, WithBot.recBotCoe_bot]
  | coe m =>
    rw [WithBot.recBotCoe_coe, latFilterGt]
    have hm_f := Finset.mem_filter.mp (Finset.mem_of_max hm)
    by_cases hgt : ℓm < (m.arrival : WithBot ℤ)
    · simp only [hgt, ↓reduceIte]
      have hmA : m ∈ latAffectedBlock F u ℓ α :=
        (mem_latAffectedBlock_iff F).mpr ⟨hm_f.1, hgt, hm_f.2⟩
      have hmaxA : (latAffectedBlock F u ℓ α).max = (m : WithBot (LatNode V)) := by
        refine le_antisymm ?_ (Finset.le_max hmA)
        rw [Finset.max_le_iff]
        intro x hx
        have hxf := (mem_latAffectedBlock_iff F).mp hx
        exact WithBot.coe_le_coe.mpr
          (Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hxf.1, hxf.2.2⟩) hm)
      rw [hmaxA, WithBot.recBotCoe_coe]
    · simp only [hgt, ↓reduceIte]
      have hA : latAffectedBlock F u ℓ α = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxf := (mem_latAffectedBlock_iff F).mp hx
        have hxm : x ≤ m := Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hxf.1, hxf.2.2⟩) hm
        have harr : x.arrival ≤ m.arrival := LatNode.arrival_le_of_le hxm
        exact hgt (lt_of_lt_of_le hxf.2.1 (WithBot.coe_le_coe.mpr harr))
      rw [hA, Finset.max_empty, WithBot.recBotCoe_bot]

theorem latAffectedBlock_nonmax_red (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hpu' : F'.forest.parent u = some v)
    (hBu_eq : latAuxBlock F' u = latAuxBlock F u)
    (hlab_u' : F'.labels u = insert (ℓ, α) (F.labels u))
    {a m : LatNode V} (haA : a ∈ latAffectedBlock F u ℓ α)
    (hmA : m ∈ latAffectedBlock F u ℓ α) (ham : a < m) :
    ∃ c, finsetStrictSucc (latAuxBlock F u) a = some c ∧
      latSigma F' a = some c ∧ latEdgeWeight F' a c = 0 := by
  have haB : a ∈ latAuxBlock F u := ((mem_latAffectedBlock_iff F).mp haA).1
  have hmB : m ∈ latAuxBlock F u := ((mem_latAffectedBlock_iff F).mp hmA).1
  have hm_le : m.arrival ≤ ℓ := ((mem_latAffectedBlock_iff F).mp hmA).2.2
  cases hs : finsetStrictSucc (latAuxBlock F u) a with
  | none => exact (not_le_of_gt ham ((finsetStrictSucc_eq_none_iff.mp hs) m hmB)).elim
  | some c =>
    have hc := finsetStrictSucc_eq_some_iff.mp hs
    have hc_le : c.arrival ≤ ℓ := (LatNode.arrival_le_of_le (hc.2.2 m hmB ham)).trans hm_le
    have haB' : a ∈ latAuxBlock F' u := hBu_eq.symm ▸ haB
    have hcB' : c ∈ latAuxBlock F' u := hBu_eq.symm ▸ hc.1
    have haF' : a ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' haB'
    have hpa' : F'.forest.parent a.vertex = some u := ((mem_latAuxBlock_iff F').mp haB').1
    have hpc' : F'.forest.parent c.vertex = some u := ((mem_latAuxBlock_iff F').mp hcB').1
    have hnh' : nextHopLabel (F'.labels u) a.arrival = some (ℓ, α) := by
      rw [hlab_u']; exact nextHopLabel_insert_iff.1.mpr ((mem_latAffectedBlock_iff F).mp haA).2
    have hsig' : latSigma F' a = some c := by
      rw [latSigma_of_parent_nonroot F' haF' hpa' hpu', hBu_eq, hs, hnh']; simp [hc_le]
    exact ⟨c, rfl, hsig', by rw [latEdgeWeight_eq, hpa', hpc']; simp⟩

theorem ofLatAuxForest_weight_eq_of_sigma_eq (F F' : LatencyTemporalForest V)
    {a : LatNode V} (ha : a ∈ latAuxNodes F)
    (hpar_nodes : ∀ x ∈ latAuxNodes F, F'.forest.parent x.vertex = F.forest.parent x.vertex)
    (hsig : latSigma F a = latSigma F' a) :
    (WeightedRootedForest.ofLatAuxForest F).weight a =
      (WeightedRootedForest.ofLatAuxForest F').weight a := by
  change (match latSigma F a with | none => 0 | some b => latEdgeWeight F a b) =
    (match latSigma F' a with | none => 0 | some b => latEdgeWeight F' a b)
  rw [← hsig]
  cases h : latSigma F a with
  | none => rfl
  | some b =>
    have hb := latSigma_mem F h
    dsimp only
    rw [latEdgeWeight_eq, latEdgeWeight_eq, hpar_nodes a ha, hpar_nodes b hb]

theorem latIsHead_iff_of_sigma_eq (F F' : LatencyTemporalForest V)
    {a : LatNode V} (ha : a ∈ latAuxNodes F) (ha' : a ∈ latAuxNodes F')
    (hpar_nodes : ∀ x ∈ latAuxNodes F, F'.forest.parent x.vertex = F.forest.parent x.vertex)
    (hsig : latSigma F a = latSigma F' a) :
    latIsHead F a ↔ latIsHead F' a := by
  rw [latIsHead_iff, latIsHead_iff]
  refine ⟨fun ⟨_, h⟩ => ⟨ha', fun b hb => ?_⟩, fun ⟨_, h⟩ => ⟨ha, fun b hb => ?_⟩⟩
  · have hbF : latSigma F a = some b := hsig.trans hb
    have hb_mem := latSigma_mem F hbF
    rw [latEdgeWeight_eq, hpar_nodes a ha, hpar_nodes b hb_mem, ← latEdgeWeight_eq]
    exact h b hbF
  · have hbF' : latSigma F' a = some b := hsig.symm.trans hb
    have hb_mem := latSigma_mem F hb
    have hw := h b hbF'
    rw [latEdgeWeight_eq, hpar_nodes a ha, hpar_nodes b hb_mem, ← latEdgeWeight_eq] at hw
    exact hw

private theorem latInsert_R_eq_heads_filter (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hpu' : F'.forest.parent u = some v)
    (hpar_nodes : ∀ a ∈ latAuxNodes F, F'.forest.parent a.vertex = F.forest.parent a.vertex)
    (hBu_eq : latAuxBlock F' u = latAuxBlock F u)
    (hlab_u' : F'.labels u = insert (ℓ, α) (F.labels u))
    (hR_head : ∀ a ∈ (latAffectedBlock F u ℓ α).filter
      (fun a => (∃ c ∈ latAffectedBlock F u ℓ α, a < c) ∧ latSigma F a ≠ latSigma F' a),
      latIsHead F a)
    {m : LatNode V} (hm : (latAffectedBlock F u ℓ α).max = (m : WithBot (LatNode V))) :
    let A := latAffectedBlock F u ℓ α
    A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a) =
      (latHeads F u).filter
        (fun x => domThreshold (F.labels u) ℓ α < (x.arrival : WithBot ℤ) ∧ x < m) := by
  intro A
  have hmA : m ∈ A := Finset.mem_of_max hm
  have hm_le : m.arrival ≤ ℓ := ((mem_latAffectedBlock_iff F).mp hmA).2.2
  ext x
  simp only [Finset.mem_filter, mem_latHeads_iff]
  constructor
  · rintro ⟨hxA, ⟨c, hcA, hxc⟩, hdiff⟩
    have hxR : x ∈ A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a) :=
      Finset.mem_filter.mpr ⟨hxA, ⟨c, hcA, hxc⟩, hdiff⟩
    have hxhead := hR_head x hxR
    have hxf := (mem_latAffectedBlock_iff F).mp hxA
    have hcm : c ≤ m := Finset.le_max_of_eq hcA hm
    exact ⟨⟨hxf.1, hxhead⟩, hxf.2.1, lt_of_lt_of_le hxc hcm⟩
  · rintro ⟨⟨hxB, hxhead⟩, hdom, hxm⟩
    have hx_le : x.arrival ≤ ℓ := (LatNode.arrival_le_of_lt hxm).trans hm_le
    have hxA : x ∈ A := (mem_latAffectedBlock_iff F).mpr ⟨hxB, hdom, hx_le⟩
    refine ⟨hxA, ⟨m, hmA, hxm⟩, ?_⟩
    obtain ⟨c, hs, hsig', hw0'⟩ :=
      latAffectedBlock_nonmax_red F F' hpu' hBu_eq hlab_u' hxA hmA hxm
    intro heq
    have hxF : x ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hxB
    have hcF : c ∈ latAuxNodes F :=
      mem_latAuxNodes_of_mem_latAuxBlock F (finsetStrictSucc_eq_some_iff.mp hs).1
    have hsigF : latSigma F x = some c := heq.trans hsig'
    have hw1 : latEdgeWeight F x c = 1 := ((latIsHead_iff F x).mp hxhead).2 c hsigF
    have hw0 : latEdgeWeight F x c = 0 := by
      rw [latEdgeWeight_eq] at hw0' ⊢
      rwa [hpar_nodes x hxF, hpar_nodes c hcF] at hw0'
    omega

/-! ### Phase-1 Cut-and-Remove Helper (`latCopyCutAndDelHead`) -/

/-- Cut node `a` from `auxF` (if it has a parent) and remove `a` from `ℋ_p`. -/
noncomputable def latCopyCutAndDelHead (p : V) (a : LatNode V) :
    (latCopyLowerSpec V).Client Unit := do
  let par ← lcAux (.parent a)
  doOpt par fun _ => lcAux (.cut a)
  lcDictH (.delete p a)

theorem latCopyCutAndDelHead_spec (F : LatencyTemporalForest V) (U : Finset (LatNode V))
    (p : V) (a : LatNode V) (ha_mem : a ∈ latAuxNodes F)
    (hpa : F.forest.parent a.vertex = some p) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F U)
      (latCopyCutAndDelHead p a)
      (fun _ e' => latCopySubforestInv F (insert a U) e')
      (fun _ => 4 * logBound F.totalLabels) := by
  unfold latCopyCutAndDelHead
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  obtain ⟨hverts, hpar, hwt, hD, hB, hH⟩ := hi_e
  have hcard_aux : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hverts, latAuxNodes_card]
  have hcard_H : (e₀.2.2.2.setAt p).card ≤ F.totalLabels := by
    rw [hH p]; exact (Finset.card_filter_le _ _).trans (card_latHeads_le F p)
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcAux (.parent a))
      (fun r e => r = e₀.1.forest.parent a ∧ e = e₀)
      (fun _ => logBound F.totalLabels) :=
    lcAux_costHoare _ _ _ _ fun e he => by
      subst e; exact ⟨trivial, ⟨rfl, rfl⟩, by rw [dwfCharge_eq_logBound, hcard_aux]⟩
  have hH_del : ∀ v, (e₀.2.2.2.deleteKey p a).setAt v =
      (latHeads F v).filter (· ∉ insert a U) := by
    intro v; rw [AVLDictFamilyState.deleteKey_setAt, hH p, hH v]
    ext x
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte, Finset.mem_erase, Finset.mem_filter, Finset.mem_insert]
      tauto
    · simp only [hvp, ↓reduceIte, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxU⟩
        refine ⟨hx, fun h => ?_⟩
        rcases h with rfl | hmem
        · have hpv := ((mem_latAuxBlock_iff F).mp ((mem_latHeads_iff F v x).mp hx).1).1
          rw [hpa] at hpv; exact hvp (Option.some.inj hpv).symm
        · exact hxU hmem
      · rintro ⟨hx, hnot⟩; exact ⟨hx, fun h => hnot (Or.inr h)⟩
  refine costHoare_bind_val hs1 (next := fun _ => 3 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  cases hpar_a : e₀.1.forest.parent a with
  | none =>
    rw [doOpt_none]
    refine costHoare_seq (StateTransitionSpec.CostHoare.pure () fun _ h => h)
      (next := fun _ => 3 * logBound F.totalLabels) ?_ (fun _ _ _ _ => by omega)
    refine lcDictH_costHoare _ _ _ _ fun e he => ?_
    subst e
    refine ⟨⟨hverts, fun x => ?_, fun x => ?_, hD, hB, hH_del⟩, ?_⟩
    · by_cases hxa : x = a
      · subst hxa; simp [hpar_a]
      · simp [hpar x, hxa]
    · by_cases hxa : x = a
      · subst hxa; simp [e₀.1.weight_root x hpar_a]
      · simp [hwt x, hxa]
    · rw [avlDictCharge_delete]
      have := Nat.mul_le_mul_left 2 (logBound_mono hcard_H); omega
  | some q =>
    rw [doOpt_some]
    have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcAux (.cut a))
        (fun _ e => e = (e₀.1.cut a, e₀.2))
        (fun _ => logBound F.totalLabels) :=
      lcAux_costHoare _ _ _ _ fun e he => by
        subst e
        exact ⟨show a ∈ e₀.1.forest.verts from hverts ▸ ha_mem, rfl,
          by rw [dwfCharge_eq_logBound, hcard_aux]⟩
    refine costHoare_seq hs2 (next := fun _ => 2 * logBound F.totalLabels) ?_
      (fun _ _ _ _ => by omega)
    refine lcDictH_costHoare _ _ _ _ fun e he => ?_
    subst e
    refine ⟨⟨by simp [hverts], fun x => ?_, fun x => ?_, hD, hB, hH_del⟩, ?_⟩
    · rw [e₀.1.cut_parent]; by_cases hxa : x = a <;> simp [hxa, hpar x]
    · rw [e₀.1.cut_weight]; by_cases hxa : x = a <;> simp [hxa, hwt x]
    · rw [avlDictCharge_delete]
      exact Nat.mul_le_mul_left 2 (logBound_mono hcard_H)

/-! ### Incremental Head-Popping Loop (`latPopHeadsInRange`, `main.tex:559-560`) -/

/-- Fuel-bounded loop popping all heads `x ∈ ℋ_u` with `ℓm < x.arrival ∧ x < aMax`, cutting each
from `auxF` and deleting it from `ℋ_u`, returning them in strictly ascending order. -/
noncomputable def latPopHeadsLoop (u : V) (ℓm : WithBot ℤ) (aMax : LatNode V) :
    ℕ → (latCopyLowerSpec V).Client (List (LatNode V))
  | 0 => pure []
  | fuel + 1 => do
    let xOpt ← lcDictH (.minSuffix u (fun x => decide (ℓm < (x.arrival : WithBot ℤ))))
    match xOpt with
    | some x =>
      if x < aMax then do
        latCopyCutAndDelHead u x
        let rest ← latPopHeadsLoop u ℓm aMax fuel
        pure (x :: rest)
      else pure []
    | none => pure []

/-- Pop all heads `x ∈ ℋ_u` with `ℓm < x.arrival ∧ x < aMax` using fuel `2 ^ height(ℋ_u)`. -/
noncomputable def latPopHeadsInRange (u : V) (ℓm : WithBot ℤ) (aMax : LatNode V) :
    (latCopyLowerSpec V).Client (List (LatNode V)) := do
  let h ← lcDictH (.height u)
  latPopHeadsLoop u ℓm aMax (2 ^ h)

private theorem latPopHeadsLoop_spec (F : LatencyTemporalForest V) (u : V) (ℓm : WithBot ℤ)
    (aMax : LatNode V) :
    ∀ (fuel : ℕ) (U : Finset (LatNode V)),
      let rem := ((latHeads F u).filter (· ∉ U)).filter
        (fun x => ℓm < (x.arrival : WithBot ℤ) ∧ x < aMax)
      rem.card < fuel →
      StateTransitionSpec.CostHoare (latCopyCharge V)
        (latCopySubforestInv F U)
        (latPopHeadsLoop u ℓm aMax fuel)
        (fun R e' => R.Nodup ∧ R.toFinset = rem ∧ latCopySubforestInv F (U ∪ rem) e')
        (fun _ => 2 * logBound F.totalLabels + rem.card * (6 * logBound F.totalLabels)) := by
  intro fuel
  induction fuel with
  | zero => intro U _ hlt; omega
  | succ f ih =>
    intro U rem hlt
    unfold latPopHeadsLoop
    refine costHoare_of_pointwise fun e₀ hi_e => ?_
    let S_cand := ((latHeads F u).filter (· ∉ U)).filter (fun x => ℓm < (x.arrival : WithBot ℤ))
    let xVal : Option (LatNode V) := WithTop.recTopCoe none some S_cand.min
    have hcard_H : (e₀.2.2.2.setAt u).card ≤ F.totalLabels := by
      rw [hi_e.2.2.2.2.2 u]; exact (Finset.card_filter_le _ _).trans (card_latHeads_le F u)
    have hmin_eq : avlMinSuffix (fun x => decide (ℓm < (x.arrival : WithBot ℤ)))
        (e₀.2.2.2.trees u) = xVal := by
      have hmono : ∀ x y : LatNode V, x ≤ y →
          decide (ℓm < (x.arrival : WithBot ℤ)) = true →
          decide (ℓm < (y.arrival : WithBot ℤ)) = true := by
        intro x y hxy hx; simp only [decide_eq_true_eq] at hx ⊢
        exact lt_of_lt_of_le hx (WithBot.coe_le_coe.mpr (LatNode.arrival_le_of_le hxy))
      rw [avlMinSuffix_eq_min _ hmono (e₀.2.2.2.valid u).ordered]
      have hfilt : (e₀.2.2.2.trees u).elements.filter
          (fun x => decide (ℓm < (x.arrival : WithBot ℤ)) = true) = S_cand := by
        have := hi_e.2.2.2.2.2 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
        ext x; simp [S_cand, ← this]
      rw [hfilt]
    have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
        (lcDictH (.minSuffix u (fun x => decide (ℓm < (x.arrival : WithBot ℤ)))))
        (fun r e => r = xVal ∧ e = e₀)
        (fun _ => 2 * logBound F.totalLabels) :=
      lcDictH_costHoare _ _ _ _ fun e he => by
        subst e; refine ⟨⟨hmin_eq, rfl⟩, ?_⟩
        rw [avlDictCharge_minSuffix]; exact Nat.mul_le_mul_left 2 (logBound_mono hcard_H)
    refine costHoare_bind_val hs1
      (next := fun _ => rem.card * (6 * logBound F.totalLabels)) ?_ (fun _ _ _ _ => by omega)
    dsimp only [xVal]
    cases hm : S_cand.min with
    | top =>
      rw [WithTop.recTopCoe_top]
      have hrem_empty : rem = ∅ := by
        rw [Finset.min_eq_top] at hm
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxf := Finset.mem_filter.mp hx
        have hxS : x ∈ S_cand := Finset.mem_filter.mpr ⟨hxf.1, hxf.2.1⟩
        rw [hm] at hxS; exact Finset.notMem_empty _ hxS
      refine (StateTransitionSpec.CostHoare.pure [] fun e he => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      subst he; rw [hrem_empty]; simpa using hi_e
    | coe x =>
      rw [WithTop.recTopCoe_coe]
      have hxS := Finset.mem_of_min hm
      have hxSf := Finset.mem_filter.mp hxS
      have hxHU := Finset.mem_filter.mp hxSf.1
      by_cases hlt_x : x < aMax
      · simp only [hlt_x, ↓reduceIte]
        have hx_rem : x ∈ rem := Finset.mem_filter.mpr ⟨hxSf.1, hxSf.2, hlt_x⟩
        have hx_blk : x ∈ latAuxBlock F u := ((mem_latHeads_iff F u x).mp hxHU.1).1
        have hx_mem : x ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hx_blk
        have hpx : F.forest.parent x.vertex = some u := ((mem_latAuxBlock_iff F).mp hx_blk).1
        have hcut : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
            (latCopyCutAndDelHead u x) (fun _ e' => latCopySubforestInv F (insert x U) e')
            (fun _ => 4 * logBound F.totalLabels) :=
          (latCopyCutAndDelHead_spec F U u x hx_mem hpx).consequence
            (fun e he => by subst he; exact hi_e) (fun _ _ h => h) (fun _ _ => le_rfl)
        let rem' := ((latHeads F u).filter (· ∉ insert x U)).filter
          (fun y => ℓm < (y.arrival : WithBot ℤ) ∧ y < aMax)
        have hrem'_eq : rem' = rem.erase x := by
          ext y; simp [rem', rem, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]; tauto
        have hcard_rem : rem'.card + 1 = rem.card := by
          rw [hrem'_eq]; exact Finset.card_erase_add_one hx_rem
        have hih : StateTransitionSpec.CostHoare (latCopyCharge V)
            (latCopySubforestInv F (insert x U)) (latPopHeadsLoop u ℓm aMax f)
            (fun R e' => R.Nodup ∧ R.toFinset = rem' ∧
              latCopySubforestInv F (insert x U ∪ rem') e')
            (fun _ => 2 * logBound F.totalLabels + rem'.card * (6 * logBound F.totalLabels)) :=
          ih (insert x U) (show rem'.card < f by omega)
        refine costHoare_seq hcut (next := fun _ =>
            2 * logBound F.totalLabels + rem'.card * (6 * logBound F.totalLabels)) ?_
          (fun _ _ _ _ => by rw [← hcard_rem, Nat.add_mul, Nat.one_mul]; omega)
        refine hih.bind (next := fun _ _ => 0) (fun rest =>
            StateTransitionSpec.CostHoare.pure (x :: rest) fun e' ⟨hnd, hfin, hinv'⟩ => ?_)
          (fun _ _ _ _ _ => by omega)
        have hx_not_rest : x ∉ rest := fun hx_in => by
          have : x ∈ rem' := hfin ▸ List.mem_toFinset.mpr hx_in
          rw [hrem'_eq] at this; exact (Finset.mem_erase.mp this).1 rfl
        have hto : (x :: rest).toFinset = rem := by
          rw [List.toFinset_cons, hfin, hrem'_eq, Finset.insert_erase hx_rem]
        have hunion : insert x U ∪ rem' = U ∪ rem := by
          rw [hrem'_eq]; ext y
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ((rfl | hyU) | ⟨_, hyr⟩)
            · exact Or.inr hx_rem
            · exact Or.inl hyU
            · exact Or.inr hyr
          · rintro (hyU | hyr)
            · exact Or.inl (Or.inr hyU)
            · by_cases hyx : y = x
              · exact Or.inl (Or.inl hyx)
              · exact Or.inr ⟨hyx, hyr⟩
        exact ⟨List.nodup_cons.mpr ⟨hx_not_rest, hnd⟩, hto, hunion ▸ hinv'⟩
      · simp only [hlt_x, ↓reduceIte]
        have hrem_empty : rem = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hyf := Finset.mem_filter.mp hy
          have hyS : y ∈ S_cand := Finset.mem_filter.mpr ⟨hyf.1, hyf.2.1⟩
          have hxy : x ≤ y := Finset.min_le_of_eq hyS hm
          exact hlt_x (lt_of_le_of_lt hxy hyf.2.2)
        refine (StateTransitionSpec.CostHoare.pure [] fun e he => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        subst he; rw [hrem_empty]; simpa using hi_e

private theorem latPopHeadsInRange_spec (F : LatencyTemporalForest V) (u : V) (ℓm : WithBot ℤ)
    (aMax : LatNode V) :
    let R_set := (latHeads F u).filter (fun x => ℓm < (x.arrival : WithBot ℤ) ∧ x < aMax)
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv F)
      (latPopHeadsInRange u ℓm aMax)
      (fun R e' => R.Nodup ∧ R.toFinset = R_set ∧ latCopySubforestInv F R_set e')
      (fun _ => 3 * logBound F.totalLabels + R_set.card * (6 * logBound F.totalLabels)) := by
  intro R_set
  unfold latPopHeadsInRange
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  have h1M := one_le_logBound F.totalLabels
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictH (.height u))
      (fun h e => h = (e₀.2.2.2.trees u).cachedHeight ∧ e = e₀)
      (fun _ => 1) :=
    lcDictH_costHoare _ _ _ _ fun e he => by subst e; exact ⟨⟨rfl, rfl⟩, le_rfl⟩
  have hfuel_gt : R_set.card < 2 ^ (e₀.2.2.2.trees u).cachedHeight := by
    have hle1 : R_set.card ≤ (latHeads F u).card := Finset.card_filter_le _ _
    have hle2 : (latHeads F u).card = (e₀.2.2.2.trees u).elements.card := by
      have := hi_e.2.2.2 u; rw [AVLDictFamilyState.setAt_eq_elements] at this; rw [this]
    have hpow := elements_card_add_one_le_two_pow_cachedHeight (e₀.2.2.2.valid u).heightConsistent
    omega
  refine costHoare_bind_val hs1
    (next := fun _ => 2 * logBound F.totalLabels + R_set.card * (6 * logBound F.totalLabels))
    ?_ (fun _ _ _ _ => by omega)
  have hloop := latPopHeadsLoop_spec F u ℓm aMax (2 ^ (e₀.2.2.2.trees u).cachedHeight) ∅
    (by simpa [R_set] using hfuel_gt)
  have hrem_eq : ((latHeads F u).filter (· ∉ (∅ : Finset (LatNode V)))).filter
      (fun x => ℓm < (x.arrival : WithBot ℤ) ∧ x < aMax) = R_set := by
    ext x; simp [R_set]
  rw [hrem_eq, Finset.empty_union] at hloop
  exact hloop.consequence (fun e he => by subst he; exact latCopySubforestInv_of_inv F hi_e)
    (fun _ _ h => h) (fun _ _ => le_rfl)

/-! ### Single-Copy Incremental Insertion (`addLabel` and `link`, `main.tex:552-568`) -/

/-- Single-copy 3-phase insertion of `(ℓ, α)` on edge `e_u = (u, v)` (where `gv = parent v`),
shared by `addLabel` and `link`. -/
noncomputable def latCopyInsertNode (u v : V) (gv : Option V) (ℓ α : ℤ) :
    (latCopyLowerSpec V).Client Unit :=
  let aNew : LatNode V := ⟨α, ℓ, u⟩
  (lcDictD (.domThresholdQuery u ℓ α)).bind fun ℓm =>
  (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ ℓ)))).bind fun mOpt =>
  let aMaxOpt := latFilterGt ℓm mOpt
  (lcDictB (.maxPrefix v (fun x => decide (x < aNew)))).bind fun sPredOpt =>
  (match aMaxOpt with
   | some aMax => latPopHeadsInRange u ℓm aMax
   | none => pure []).bind fun R => do
    doOpt aMaxOpt fun aMax => latCopyCutAndDelHead u aMax
    doOpt sPredOpt fun sp => latCopyCutAndDelHead v sp
    lcAux (.addSingleton aNew)
    lcDictD (.insert u ℓ α)
    lcDictB (.insert v aNew)
    latCopyLinkFromDict aNew v gv
    doOpt sPredOpt fun sp => latCopyLinkFromDict sp v gv
    doOpt aMaxOpt fun aMax => latCopyLinkFromDict aMax u (some v)
    latCopyLinkList u (some v) R

private theorem latCopyInsertNode_spec (F F' : LatencyTemporalForest V) {u v : V} {gv : Option V}
    {ℓ α : ℤ} (huv : u ≠ v)
    (hpu' : F'.forest.parent u = some v) (hgv' : F'.forest.parent v = gv)
    (hnotmem : (⟨α, ℓ, u⟩ : LatNode V) ∉ latAuxNodes F)
    (hnodes : latAuxNodes F' = insert ⟨α, ℓ, u⟩ (latAuxNodes F))
    (hD' : ∀ x, F'.labels x = if x = u then insert (ℓ, α) (F.labels u) else F.labels x)
    (hB' : ∀ x, latAuxBlock F' x =
      if x = v then insert ⟨α, ℓ, u⟩ (latAuxBlock F v) else latAuxBlock F x)
    (hpar_nodes : ∀ a ∈ latAuxNodes F, F'.forest.parent a.vertex = F.forest.parent a.vertex)
    (hM' : F'.totalLabels = F.totalLabels + 1)
    (hunchanged : ∀ a ∈ latAuxNodes F, a ∉ latAffectedBlock F u ℓ α →
      finsetStrictPred (latAuxBlock F v) ⟨α, ℓ, u⟩ ≠ some a → latSigma F a = latSigma F' a)
    (hR_head : ∀ a ∈ (latAffectedBlock F u ℓ α).filter
      (fun a => (∃ c ∈ latAffectedBlock F u ℓ α, a < c) ∧ latSigma F a ≠ latSigma F' a),
      latIsHead F a) :
    let A := latAffectedBlock F u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a)
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv F)
      (latCopyInsertNode u v gv ℓ α)
      (fun _ e' => latCopyInv F' e')
      (fun _ => 47 * logBound (F.totalLabels + 1) +
        R_set.card * (13 * logBound (F.totalLabels + 1))) := by
  intro A R_set
  unfold latCopyInsertNode
  let aNew : LatNode V := ⟨α, ℓ, u⟩
  let ℓm := domThreshold (F.labels u) ℓ α
  let mVal : Option (LatNode V) := WithBot.recBotCoe none some
    (((latAuxBlock F u).filter (fun x => x.arrival ≤ ℓ)).max)
  let aMaxVal : Option (LatNode V) := WithBot.recBotCoe none some A.max
  let sPredVal := finsetStrictPred (latAuxBlock F v) aNew
  have hlog_le : logBound F.totalLabels ≤ logBound (F.totalLabels + 1) :=
    logBound_mono (Nat.le_succ _)
  have hBu_eq : latAuxBlock F' u = latAuxBlock F u := by simp [hB' u, huv]
  have hlab_u' : F'.labels u = insert (ℓ, α) (F.labels u) := by simp [hD' u]
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv F)
      (lcDictD (.domThresholdQuery u ℓ α))
      (fun r e => r = ℓm ∧ latCopyInv F e)
      (fun _ => 4 * logBound F.totalLabels) :=
    lcDictD_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [latDictStep_domThresholdQuery]; dsimp only [ℓm]
        rw [avlDomThreshold_eq_domThreshold ℓ α (e.2.1.arrValid u).ordered,
          ← e.2.1.synced u]
        exact congrArg (fun S => domThreshold S ℓ α) (hi_e.2.1 u)
      · rw [latDictCharge_domThresholdQuery, hi_e.2.1 u]
        exact Nat.mul_le_mul_left 4 (logBound_mono (card_latLabels_le F u))
  have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv F)
      (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ ℓ))))
      (fun r e => r = mVal ∧ latCopyInv F e)
      (fun _ => 2 * logBound F.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]; dsimp only [mVal]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y.arrival ≤ ℓ) = true →
            decide (x.arrival ≤ ℓ) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢
          exact (LatNode.arrival_le_of_le hxy).trans hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid u).ordered]
        have hfilt : (e.2.2.1.trees u).elements.filter (fun x => decide (x.arrival ≤ ℓ) = true) =
            (latAuxBlock F u).filter (fun x => x.arrival ≤ ℓ) := by
          have := hi_e.2.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
          ext x; simp [← this]
        rw [hfilt]
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 u]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le F u))
  have hs3 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv F)
      (lcDictB (.maxPrefix v (fun x => decide (x < aNew))))
      (fun r e => r = sPredVal ∧ latCopyInv F e)
      (fun _ => 2 * logBound F.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]; dsimp only [sPredVal]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y < aNew) = true →
            decide (x < aNew) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid v).ordered]
        have hfilt : (e.2.2.1.trees v).elements.filter (fun x => decide (x < aNew) = true) =
            (latAuxBlock F v).filter (fun x => x < aNew) := by
          have := hi_e.2.2.1 v; rw [AVLDictFamilyState.setAt_eq_elements] at this
          ext x; simp [← this]
        rw [hfilt]; exact max_filter_lt_eq_finsetStrictPred_lat (latAuxBlock F v) aNew
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 v]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le F v))
  refine costHoare_bind_val hs1 (next := fun _ =>
      43 * logBound (F.totalLabels + 1) + R_set.card * (13 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs2 (next := fun _ =>
      41 * logBound (F.totalLabels + 1) + R_set.card * (13 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  have haMax_eq : latFilterGt ℓm mVal = aMaxVal := latAffectedBlock_max_eq F u ℓ α
  dsimp only
  rw [haMax_eq]
  refine costHoare_bind_val hs3 (next := fun _ =>
      39 * logBound (F.totalLabels + 1) + R_set.card * (13 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 1a: pop `R` from `ℋ_u`.
  have hpop : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv F)
      (match aMaxVal with
       | some aMax => latPopHeadsInRange u ℓm aMax
       | none => pure [])
      (fun R e' => R.Nodup ∧ R.toFinset = R_set ∧ latCopySubforestInv F R_set e')
      (fun _ => 3 * logBound F.totalLabels + R_set.card * (6 * logBound F.totalLabels)) := by
    dsimp only [aMaxVal]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot]
      have hA0 : A = ∅ := Finset.max_eq_bot.mp hm
      have hR0 : R_set = ∅ := by dsimp only [R_set]; rw [hA0]; simp
      refine (StateTransitionSpec.CostHoare.pure [] fun e hi => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      rw [hR0]; exact ⟨List.nodup_nil, rfl, latCopySubforestInv_of_inv F hi⟩
    | coe m =>
      rw [WithBot.recBotCoe_coe]
      have hR_eq := latInsert_R_eq_heads_filter F F' hpu' hpar_nodes hBu_eq hlab_u' hR_head hm
      have hpop_m := latPopHeadsInRange_spec F u ℓm m
      dsimp only [ℓm] at hpop_m ⊢
      rw [← hR_eq] at hpop_m
      exact hpop_m
  refine hpop.bind (next := fun R _ =>
      36 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1)))
    (fun R => ?_) (fun _ _ R _ ⟨hnd, hto, _⟩ => by
      have hlen : R.length = R_set.card := by rw [← hto, List.toFinset_card_of_nodup hnd]
      rw [hlen]
      have hm1 := Nat.mul_le_mul_left R_set.card (Nat.mul_le_mul_left 6 hlog_le)
      have hmul : R_set.card * (13 * logBound (F.totalLabels + 1)) =
          R_set.card * (6 * logBound (F.totalLabels + 1)) +
          R_set.card * (7 * logBound (F.totalLabels + 1)) := by ring
      omega)
  refine costHoare_of_pointwise fun e₁ ⟨hR_nd, hR_to, hinv₁⟩ => ?_
  -- Phase 1b: cut `aMaxVal` and `sPredVal`.
  let U1 := R_set ∪ aMaxVal.toFinset
  let U2 := U1 ∪ sPredVal.toFinset
  have hcut_aMax : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e => e = e₁)
      (doOpt aMaxVal fun aMax => latCopyCutAndDelHead u aMax)
      (fun _ e' => latCopySubforestInv F U1 e')
      (fun _ => 4 * logBound F.totalLabels) := by
    dsimp only [aMaxVal, U1]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      refine (StateTransitionSpec.CostHoare.pure () fun e he => by
        subst he; simpa using hinv₁).consequence (fun _ h => h) (fun _ _ h => h)
        (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmA : m ∈ A := Finset.mem_of_max hm
      have hmB : m ∈ latAuxBlock F u := ((mem_latAffectedBlock_iff F).mp hmA).1
      have hset : insert m R_set = R_set ∪ {m} := by ext x; simp
      exact (latCopyCutAndDelHead_spec F R_set u m (mem_latAuxNodes_of_mem_latAuxBlock F hmB)
        ((mem_latAuxBlock_iff F).mp hmB).1).consequence
        (fun e he => by subst he; exact hinv₁) (fun _ _ h => hset ▸ h) (fun _ _ => le_rfl)
  have hcut_sp : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F U1)
      (doOpt sPredVal fun sp => latCopyCutAndDelHead v sp)
      (fun _ e' => latCopySubforestInv F U2 e')
      (fun _ => 4 * logBound F.totalLabels) := by
    dsimp only [sPredVal, U2]
    cases hsp : finsetStrictPred (latAuxBlock F v) aNew with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      refine (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB : sp ∈ latAuxBlock F v := (finsetStrictPred_eq_some_iff.mp hsp).1
      have hset : insert sp U1 = U1 ∪ {sp} := by ext x; simp
      exact (latCopyCutAndDelHead_spec F U1 v sp (mem_latAuxNodes_of_mem_latAuxBlock F hspB)
        ((mem_latAuxBlock_iff F).mp hspB).1).consequence
        (fun _ h => h) (fun _ _ h => hset ▸ h) (fun _ _ => le_rfl)
  refine costHoare_seq hcut_aMax (next := fun _ =>
      32 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hcut_sp (next := fun _ =>
      28 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 2: add `aNew` to `auxF`, `(ℓ, α)` to `D_u`, `aNew` to `ℬ_v`.
  let U3 := insert aNew U2
  have hsame_sig : ∀ x, x ∉ U3 → latSigma F x = latSigma F' x := by
    intro x hxU3
    have hx_ne : x ≠ aNew := fun h => hxU3 (h ▸ Finset.mem_insert_self _ _)
    have hxU2 : x ∉ U2 := fun h => hxU3 (Finset.mem_insert_of_mem h)
    by_cases hxF : x ∈ latAuxNodes F
    · have hnot_sp : sPredVal ≠ some x := fun h => hxU2 (Finset.mem_union_right _ (by simp [h]))
      by_cases hxA : x ∈ A
      · by_contra hdiff
        by_cases hhas : ∃ c ∈ A, x < c
        · exact hxU2 (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxA, hhas, hdiff⟩)))
        · obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨x, hxA⟩
          have hxm : x = m := le_antisymm (Finset.le_max_of_eq hxA hm)
            (not_lt.mp fun hlt => hhas ⟨m, Finset.mem_of_max hm, hlt⟩)
          exact hxU2 (Finset.mem_union_left _ (Finset.mem_union_right _
            (by dsimp only [aMaxVal]; rw [hm, WithBot.recBotCoe_coe]; simp [hxm])))
      · exact hunchanged x hxF hxA hnot_sp
    · rw [latSigma_of_notMem F hxF,
        latSigma_of_notMem F' (by rw [hnodes, Finset.mem_insert]; push Not; exact ⟨hx_ne, hxF⟩)]
  have hadd_aux : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F U2)
      (lcAux (.addSingleton aNew))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U3 then none else latSigma F' x) ∧
        (∀ x, e'.1.weight x = if x ∈ U3 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e'.2.1.setAt x = F.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads F x).filter (· ∉ U2)))
      (fun _ => logBound (F.totalLabels + 1)) :=
    lcAux_costHoare _ _ _ _ fun e hi_e => by
      obtain ⟨hverts, hpar, hwt, hD, hB, hH⟩ := hi_e
      have hnot_v : aNew ∉ e.1.forest.verts := hverts ▸ hnotmem
      refine ⟨hnot_v, ⟨?_, fun x => ?_, fun x => ?_, hD, hB, hH⟩, ?_⟩
      · rw [dwfStep_addSingleton]; dsimp only [aNew]; rw [e.1.addSingleton_verts, hverts, hnodes]
      · rw [dwfStep_addSingleton]; rw [e.1.addSingleton_parent, hpar x]
        by_cases hxU3 : x ∈ U3
        · simp only [hxU3, ↓reduceIte]
          by_cases hxa : x = aNew
          · subst hxa
            by_cases h2 : aNew ∈ U2
            · simp [h2]
            · simp only [h2, ↓reduceIte]; exact latSigma_of_notMem F hnotmem
          · simp [(Finset.mem_insert.mp hxU3).resolve_left hxa]
        · have hxU2 : x ∉ U2 := fun h => hxU3 (Finset.mem_insert_of_mem h)
          simp only [hxU3, hxU2, ↓reduceIte]; exact hsame_sig x hxU3
      · rw [dwfStep_addSingleton]; rw [e.1.addSingleton_weight, hwt x]
        by_cases hxU3 : x ∈ U3
        · simp only [hxU3, ↓reduceIte]
          by_cases hxa : x = aNew
          · subst hxa
            by_cases h2 : aNew ∈ U2
            · simp [h2]
            · simp only [h2, ↓reduceIte, WeightedRootedForest.ofLatAuxForest_weight]
              rw [latSigma_of_notMem F hnotmem]
          · simp [(Finset.mem_insert.mp hxU3).resolve_left hxa]
        · have hxU2 : x ∉ U2 := fun h => hxU3 (Finset.mem_insert_of_mem h)
          simp only [hxU3, hxU2, ↓reduceIte]
          by_cases hxF : x ∈ latAuxNodes F
          · exact ofLatAuxForest_weight_eq_of_sigma_eq F F' hxF hpar_nodes (hsame_sig x hxU3)
          · have hxF' : x ∉ latAuxNodes F' := by
              rw [hnodes, Finset.mem_insert]; push Not
              exact ⟨fun h => hxU3 (h ▸ Finset.mem_insert_self _ _), hxF⟩
            change (match latSigma F x with | none => 0 | some _ => _) =
              (match latSigma F' x with | none => 0 | some _ => _)
            rw [latSigma_of_notMem F hxF, latSigma_of_notMem F' hxF']
      · rw [dwfCharge_eq_logBound, hverts, latAuxNodes_card]; exact hlog_le
  have hadd_D : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U3 then none else latSigma F' x) ∧
        (∀ x, e.1.weight x = if x ∈ U3 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e.2.1.setAt x = F.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads F x).filter (· ∉ U2)))
      (lcDictD (.insert u ℓ α))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U3 then none else latSigma F' x) ∧
        (∀ x, e'.1.weight x = if x ∈ U3 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e'.2.1.setAt x = F'.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads F x).filter (· ∉ U2)))
      (fun _ => 4 * logBound (F.totalLabels + 1)) :=
    lcDictD_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, fun x => ?_, h5, h6⟩, ?_⟩
      · rw [latDictStep_insert]
        rw [LatencyDictFamilyState.insertPair_setAt, h4 u, h4 x, hD' x]
      · rw [latDictCharge_insert, h4 u]
        exact Nat.mul_le_mul_left 4
          (logBound_mono ((card_latLabels_le F u).trans (Nat.le_succ _)))
  have hadd_B : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U3 then none else latSigma F' x) ∧
        (∀ x, e.1.weight x = if x ∈ U3 then 0
          else (WeightedRootedForest.ofLatAuxForest F').weight x) ∧
        (∀ x, e.2.1.setAt x = F'.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads F x).filter (· ∉ U2)))
      (lcDictB (.insert v aNew))
      (fun _ e' => latCopySubforestInv F' U3 e')
      (fun _ => 2 * logBound (F.totalLabels + 1)) :=
    lcDictB_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, h4, fun x => ?_, fun x => ?_⟩, ?_⟩
      · rw [avlDictStep_insert]; dsimp only [aNew]
        rw [AVLDictFamilyState.insertKey_setAt, h5 v, h5 x, hB' x]
        convert rfl
      · rw [h6 x]; ext y
        simp only [Finset.mem_filter, mem_latHeads_iff]
        constructor
        · rintro ⟨⟨hyB, hyhead⟩, hyU2⟩
          have hyF : y ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hyB
          have hy_ne : y ≠ aNew := fun h => hnotmem (by dsimp only [aNew] at h; rwa [← h])
          have hyU3 : y ∉ U3 := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2
            · exact hy_ne rfl
            · exact hyU2 h2
          have hyB' : y ∈ latAuxBlock F' x := by
            rw [hB' x]; by_cases hxv : x = v
            · subst hxv; simp only [↓reduceIte]; exact Finset.mem_insert_of_mem hyB
            · simp only [hxv, ↓reduceIte]; exact hyB
          have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
          exact ⟨⟨hyB', (latIsHead_iff_of_sigma_eq F F' hyF hyF' hpar_nodes
            (hsame_sig y hyU3)).mp hyhead⟩, hyU3⟩
        · rintro ⟨⟨hyB', hyhead'⟩, hyU3⟩
          have hy_ne : y ≠ aNew := fun h => hyU3 (h ▸ Finset.mem_insert_self _ _)
          have hyU2 : y ∉ U2 := fun h => hyU3 (Finset.mem_insert_of_mem h)
          have hyB : y ∈ latAuxBlock F x := by
            rw [hB' x] at hyB'; by_cases hxv : x = v
            · subst hxv; simp only [↓reduceIte] at hyB'
              exact (Finset.mem_insert.mp hyB').resolve_left hy_ne
            · simp only [hxv, ↓reduceIte] at hyB'; exact hyB'
          have hyF : y ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hyB
          have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
          exact ⟨⟨hyB, (latIsHead_iff_of_sigma_eq F F' hyF hyF' hpar_nodes
            (hsame_sig y hyU3)).mpr hyhead'⟩, hyU2⟩
      · rw [avlDictCharge_insert, h5 v]
        exact Nat.mul_le_mul_left 2
          (logBound_mono ((card_latAuxBlock_le F v).trans (Nat.le_succ _)))
  refine costHoare_seq hadd_aux (next := fun _ =>
      27 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hadd_D (next := fun _ =>
      23 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hadd_B (next := fun _ =>
      21 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 3: link `aNew`, `sPredVal`, `aMaxVal`, and `R`.
  have haNew_not_U2 : aNew ∉ U2 := by
    intro h
    have hmemF : aNew ∈ latAuxNodes F := by
      rcases Finset.mem_union.mp h with h1 | hsp
      · rcases Finset.mem_union.mp h1 with hR | hm
        · exact mem_latAuxNodes_of_mem_latAuxBlock F
            ((mem_latAffectedBlock_iff F).mp (Finset.mem_filter.mp hR).1).1
        · dsimp only [aMaxVal] at hm; cases hmx : A.max with
          | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
          | coe m =>
            rw [hmx, WithBot.recBotCoe_coe] at hm
            have heq : aNew = m := by simpa using hm
            exact mem_latAuxNodes_of_mem_latAuxBlock F
              ((mem_latAffectedBlock_iff F).mp (heq ▸ Finset.mem_of_max hmx)).1
      · dsimp only [sPredVal] at hsp; cases hsp_eq : finsetStrictPred (latAuxBlock F v) aNew with
        | none => rw [hsp_eq] at hsp; simp at hsp
        | some sp =>
          rw [hsp_eq] at hsp
          have heq : aNew = sp := by simpa using hsp
          exact mem_latAuxNodes_of_mem_latAuxBlock F
            (heq ▸ (finsetStrictPred_eq_some_iff.mp hsp_eq).1)
    exact hnotmem hmemF
  have haNew_mem' : aNew ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_self _ _
  have hl1 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U3)
      (latCopyLinkFromDict aNew v gv)
      (fun _ e' => latCopySubforestInv F' U2 e')
      (fun _ => 7 * logBound (F.totalLabels + 1)) := by
    have h := latCopyLinkFromDict_spec F' U3 aNew v gv haNew_mem' (Finset.mem_insert_self _ _)
      hpu' hgv'
    rw [Finset.erase_insert haNew_not_U2, hM'] at h; exact h
  have hsp_not_U1 : ∀ sp, sPredVal = some sp → sp ∉ U1 := by
    intro sp hsp hmem
    have hsp_par : F.forest.parent sp.vertex = some v :=
      ((mem_latAuxBlock_iff F).mp (finsetStrictPred_eq_some_iff.mp hsp).1).1
    have hsp_u : F.forest.parent sp.vertex = some u := by
      rcases Finset.mem_union.mp hmem with hR | hm
      · exact ((mem_latAuxBlock_iff F).mp
          ((mem_latAffectedBlock_iff F).mp (Finset.mem_filter.mp hR).1).1).1
      · dsimp only [aMaxVal] at hm; cases hmx : A.max with
        | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
        | coe m =>
          rw [hmx, WithBot.recBotCoe_coe] at hm
          have heq : sp = m := by simpa using hm
          exact ((mem_latAuxBlock_iff F).mp
            ((mem_latAffectedBlock_iff F).mp (heq ▸ Finset.mem_of_max hmx)).1).1
    rw [hsp_par] at hsp_u; exact huv (Option.some.inj hsp_u).symm
  have hl2 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U2)
      (doOpt sPredVal fun sp => latCopyLinkFromDict sp v gv)
      (fun _ e' => latCopySubforestInv F' U1 e')
      (fun _ => 7 * logBound (F.totalLabels + 1)) := by
    dsimp only [U2]
    cases hsp : sPredVal with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      refine (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB : sp ∈ latAuxBlock F v := (finsetStrictPred_eq_some_iff.mp hsp).1
      have hspF : sp ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hspB
      have hspF' : sp ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem hspF
      have hpsp' : F'.forest.parent sp.vertex = some v :=
        (hpar_nodes sp hspF).trans ((mem_latAuxBlock_iff F).mp hspB).1
      have h := latCopyLinkFromDict_spec F' (U1 ∪ {sp}) sp v gv hspF' (by simp) hpsp' hgv'
      have hset : (U1 ∪ {sp}).erase sp = U1 := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h1 | rfl⟩
          · exact h1
          · exact (hne rfl).elim
        · intro hx; exact ⟨fun heq => hsp_not_U1 sp hsp (heq ▸ hx), Or.inl hx⟩
      rw [hset, hM'] at h; exact h
  have hl3 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U1)
      (doOpt aMaxVal fun aMax => latCopyLinkFromDict aMax u (some v))
      (fun _ e' => latCopySubforestInv F' R_set e')
      (fun _ => 7 * logBound (F.totalLabels + 1)) := by
    dsimp only [U1, aMaxVal]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      refine (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmA : m ∈ A := Finset.mem_of_max hm
      have hmB : m ∈ latAuxBlock F u := ((mem_latAffectedBlock_iff F).mp hmA).1
      have hmF : m ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hmB
      have hmF' : m ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem hmF
      have hpm' : F'.forest.parent m.vertex = some u :=
        (hpar_nodes m hmF).trans ((mem_latAuxBlock_iff F).mp hmB).1
      have hm_not_R : m ∉ R_set := by
        intro hmem; rcases (Finset.mem_filter.mp hmem).2.1 with ⟨c, hcA, hmc⟩
        exact not_le_of_gt hmc (Finset.le_max_of_eq hcA hm)
      have h := latCopyLinkFromDict_spec F' (R_set ∪ {m}) m u (some v) hmF' (by simp) hpm' hpu'
      have hset : (R_set ∪ {m}).erase m = R_set := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, h1 | rfl⟩
          · exact h1
          · exact (hne rfl).elim
        · intro hx; exact ⟨fun heq => hm_not_R (heq ▸ hx), Or.inl hx⟩
      rw [hset, hM'] at h; exact h
  have hl4 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' R_set)
      (latCopyLinkList u (some v) R)
      (fun _ e' => latCopyInv F' e')
      (fun _ => R.length * (7 * logBound (F.totalLabels + 1))) := by
    have hall : ∀ a ∈ R, a ∈ latAuxNodes F' ∧ a ∈ R_set ∧ F'.forest.parent a.vertex = some u := by
      intro a ha
      have haR : a ∈ R_set := hR_to ▸ List.mem_toFinset.mpr ha
      have haB : a ∈ latAuxBlock F u :=
        ((mem_latAffectedBlock_iff F).mp (Finset.mem_filter.mp haR).1).1
      have haF : a ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F haB
      exact ⟨hnodes ▸ Finset.mem_insert_of_mem haF, haR,
        (hpar_nodes a haF).trans ((mem_latAuxBlock_iff F).mp haB).1⟩
    have h := latCopyLinkList_spec F' u (some v) hpu' R R_set hR_nd hall
    rw [hR_to, Finset.sdiff_self, hM'] at h
    exact h.consequence (fun _ h => h) (fun _ _ hi => latCopySubforestInv_empty hi)
      (fun _ _ => le_rfl)
  refine costHoare_seq hl1 (next := fun _ =>
      14 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hl2 (next := fun _ =>
      7 * logBound (F.totalLabels + 1) + R.length * (7 * logBound (F.totalLabels + 1))) ?_
    (fun _ _ _ _ => by omega)
  exact costHoare_seq hl3 hl4 (fun _ _ _ _ => by omega)

/-! ### Top-Level Incremental Specs & Uniform-Latency Corollaries -/

theorem latCopyAddLabel_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V}
    {ℓ α : ℤ} (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hvalid : ℓ ≤ α) (hnotmem : (ℓ, α) ∉ S.F.labels u) :
    let F' := (S.addLabel u ℓ α).F
    let A := latAffectedBlock S.F u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma S.F a ≠ latSigma F' a)
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyInsertNode u v gv ℓ α)
      (fun _ e' => latCopyInv F' e')
      (fun _ => 47 * logBound (S.totalLabels + 1) +
        R_set.card * (13 * logBound (S.totalLabels + 1))) := by
  intro F' A R_set
  have hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ α := ⟨by simp [hpu], hvalid⟩
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor : S.F.forest = F'.forest :=
    (S.addLabel_F_forest_of_valid hcond).symm
  have hD' : ∀ x, F'.labels x =
      if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x :=
    S.addLabel_F_labels_of_valid hcond
  have hB' : ∀ x, latAuxBlock F' x =
      if x = v then insert ⟨α, ℓ, u⟩ (latAuxBlock S.F v) else latAuxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_insert, mem_latAuxBlock_iff, ← hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, LatNode.ext_iff]; tauto
      · simp [hau, show a ≠ ⟨α, ℓ, u⟩ from fun h => hau (congrArg LatNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_latAuxBlock_iff, ← hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hM' : F'.totalLabels = S.F.totalLabels + 1 := by
    rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, ← hfor]
    rw [← Finset.add_sum_erase _ _ hu_v,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu_v]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => (F'.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    rw [hsum, hD' u]; simp [hnotmem]; omega
  have hadd := lat_addLabel_affected S.F F' hfor hpu hnotmem (by simp [hD' u])
    (fun x hx => by simp [hD' x, hx])
  exact latCopyInsertNode_spec S.F F' huv (hfor ▸ hpu) (hfor ▸ hgv)
    (by rw [mem_latAuxNodes_iff]; rintro ⟨_, h⟩; exact hnotmem h)
    hadd.1 hD' hB' (fun _ _ => by rw [← hfor]) hM' hadd.2.1 (fun a ha => (hadd.2.2.1 a ha).1)

theorem latCopyLink_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V} {ℓ α : ℤ}
    (hu : u ∈ S.F.forest.verts) (hv : v ∈ S.F.forest.verts)
    (hroot : S.F.forest.parent u = none) (hdiff : S.F.forest.rootOf u ≠ S.F.forest.rootOf v)
    (hvalid : ℓ ≤ α) (hgv : S.F.forest.parent v = gv) :
    let F' := (S.link u v ℓ α).F
    let A := latAffectedBlock S.F u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma S.F a ≠ latSigma F' a)
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyInsertNode u v gv ℓ α)
      (fun _ e' => latCopyInv F' e')
      (fun _ => 47 * logBound (S.totalLabels + 1) +
        R_set.card * (13 * logBound (S.totalLabels + 1))) := by
  intro F' A R_set
  have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α := ⟨hu, hv, hroot, hdiff, hvalid⟩
  have huv : u ≠ v := fun h => hdiff (by rw [h])
  have hlab_u0 : S.F.labels u = ∅ := S.F.labels_empty_of_root u hroot
  have hfor' : F'.forest = S.F.forest.link u v hu hv hroot hdiff :=
    S.link_F_forest_of_valid hcond
  have hD' : ∀ x, F'.labels x =
      if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x := fun x => by
    rw [S.link_F_labels_of_valid hcond x, hlab_u0]; by_cases hxu : x = u <;> simp [hxu]
  have hB' : ∀ x, latAuxBlock F' x =
      if x = v then insert ⟨α, ℓ, u⟩ (latAuxBlock S.F v) else latAuxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_insert, mem_latAuxBlock_iff, hfor',
        RootedForest.parent_link, hD', hlab_u0]
      by_cases hau : a.vertex = u
      · subst hau; simp [hroot, LatNode.ext_iff]; tauto
      · simp [hau, show a ≠ ⟨α, ℓ, u⟩ from fun h => hau (congrArg LatNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_latAuxBlock_iff, hfor', RootedForest.parent_link,
        hD', hlab_u0]
      by_cases hau : a.vertex = u
      · subst hau; simp [hroot, Ne.symm hxv]
      · simp [hau]
  have hpar_nodes : ∀ a ∈ latAuxNodes S.F,
      F'.forest.parent a.vertex = S.F.forest.parent a.vertex := by
    intro a ha
    have hau : a.vertex ≠ u := fun h => by
      have hm := ((mem_latAuxNodes_iff S.F).mp ha).2
      rw [h, hlab_u0] at hm; exact Finset.notMem_empty _ hm
    rw [hfor', RootedForest.parent_link]; simp [hau]
  have hM' : F'.totalLabels = S.F.totalLabels + 1 := by
    rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, hfor',
      RootedForest.verts_link]
    rw [← Finset.add_sum_erase _ _ hu,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => (F'.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    rw [hsum, hD' u, hlab_u0]; simp; omega
  have hlink := lat_link_affected (ℓ := ℓ) (α := α) S.F F' hu hv hroot hdiff hfor'
    (by simp [hD' u, hlab_u0]) (fun x hx => by simp [hD' x, hx])
  have hR_head : ∀ a ∈ R_set, latIsHead S.F a := by
    intro a haR
    exfalso
    rcases Finset.mem_filter.mp haR with ⟨haA, ⟨c₀, hc₀A, hac₀⟩, hdiff_sig⟩
    have haB : a ∈ latAuxBlock S.F u := ((mem_latAffectedBlock_iff S.F).mp haA).1
    have haF : a ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F haB
    have hpa : S.F.forest.parent a.vertex = some u := ((mem_latAuxBlock_iff S.F).mp haB).1
    have hpu' : F'.forest.parent u = some v := by rw [hfor', RootedForest.parent_link]; simp
    have hBu_eq : latAuxBlock F' u = latAuxBlock S.F u := by simp [hB' u, huv]
    obtain ⟨c, hs, hsig', _⟩ := latAffectedBlock_nonmax_red S.F F' hpu' hBu_eq (by simp [hD' u])
      haA hc₀A hac₀
    have hsigF : latSigma S.F a = some c := by
      rw [latSigma_of_parent_root S.F haF hpa hroot, hs]
    exact hdiff_sig (hsigF.trans hsig'.symm)
  exact latCopyInsertNode_spec S.F F' huv
    (by rw [hfor', RootedForest.parent_link]; simp)
    (by rw [hfor', RootedForest.parent_link]; simp [huv.symm, hgv])
    (by rw [mem_latAuxNodes_iff, hlab_u0]; simp)
    hlink.1 hD' hB' hpar_nodes hM' hlink.2.1 hR_head

/-- Under uniform latency `δ`, `latCopyInsertNode` for `addLabel` has `R = ∅` and worst-case
cost `≤ 47 * logBound (M + 1)` (`cor:uniform_latencies`). -/
theorem latCopyAddLabel_uniform_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V}
    {ℓ δ : ℤ} (huni : IsUniformLatency S.F δ)
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hnotmem : (ℓ, ℓ + δ) ∉ S.F.labels u) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyInsertNode u v gv ℓ (ℓ + δ))
      (fun _ e' => latCopyInv (S.addLabel u ℓ (ℓ + δ)).F e')
      (fun _ => 47 * logBound (S.totalLabels + 1)) := by
  have hvalid : ℓ ≤ ℓ + δ := by have := ((isUniformLatency_iff S.F δ).mp huni).1; omega
  have hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ ℓ + δ := ⟨by simp [hpu], hvalid⟩
  have hfor : S.F.forest = (S.addLabel u ℓ (ℓ + δ)).F.forest :=
    (S.addLabel_F_forest_of_valid hcond).symm
  have hlab_u : (S.addLabel u ℓ (ℓ + δ)).F.labels u = insert (ℓ, ℓ + δ) (S.F.labels u) := by
    rw [S.addLabel_F_labels_of_valid hcond u]; simp
  have hsame : ∀ x, x ≠ u → S.F.labels x = (S.addLabel u ℓ (ℓ + δ)).F.labels x := fun x hx => by
    rw [S.addLabel_F_labels_of_valid hcond x]; simp [hx]
  have hR0 := lat_uniform_addLabel_R_empty S.F (S.addLabel u ℓ (ℓ + δ)).F huni hfor hpu hnotmem
    hlab_u hsame
  have h := latCopyAddLabel_spec S hpu hgv hvalid hnotmem
  dsimp only at h; rw [hR0] at h; simpa using h

/-- For `link` (from any state, including uniform latency), `R = ∅` and worst-case cost is
`≤ 47 * logBound (M + 1)` (`cor:uniform_latencies`). -/
theorem latCopyLink_uniform_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V}
    {ℓ α : ℤ} (hvalid : ℓ ≤ α) (hu : u ∈ S.F.forest.verts) (hv : v ∈ S.F.forest.verts)
    (hroot : S.F.forest.parent u = none) (hdiff : S.F.forest.rootOf u ≠ S.F.forest.rootOf v)
    (hgv : S.F.forest.parent v = gv) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyInsertNode u v gv ℓ α)
      (fun _ e' => latCopyInv (S.link u v ℓ α).F e')
      (fun _ => 47 * logBound (S.totalLabels + 1)) := by
  have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ α := ⟨hu, hv, hroot, hdiff, hvalid⟩
  have huv : u ≠ v := fun h => hdiff (by rw [h])
  have hlab_u0 : S.F.labels u = ∅ := S.F.labels_empty_of_root u hroot
  have hfor' : (S.link u v ℓ α).F.forest = S.F.forest.link u v hu hv hroot hdiff :=
    S.link_F_forest_of_valid hcond
  have hpu' : (S.link u v ℓ α).F.forest.parent u = some v := by
    rw [hfor', RootedForest.parent_link]; simp
  have hD' : ∀ x, (S.link u v ℓ α).F.labels x =
      if x = u then insert (ℓ, α) (S.F.labels u) else S.F.labels x := fun x => by
    rw [S.link_F_labels_of_valid hcond x, hlab_u0]; by_cases hxu : x = u <;> simp [hxu]
  have hBu_eq : latAuxBlock (S.link u v ℓ α).F u = latAuxBlock S.F u := by
    ext a; simp only [mem_latAuxBlock_iff, hfor', RootedForest.parent_link, hD']
    by_cases hau : a.vertex = u
    · subst hau; simp [hroot, huv.symm]
    · simp [hau]
  have hR0 : (latAffectedBlock S.F u ℓ α).filter
      (fun a => (∃ c ∈ latAffectedBlock S.F u ℓ α, a < c) ∧
        latSigma S.F a ≠ latSigma (S.link u v ℓ α).F a) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro a haA ⟨⟨c₀, hc₀A, hac₀⟩, hdiff_sig⟩
    have haB : a ∈ latAuxBlock S.F u := ((mem_latAffectedBlock_iff S.F).mp haA).1
    have haF : a ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F haB
    have hpa : S.F.forest.parent a.vertex = some u := ((mem_latAuxBlock_iff S.F).mp haB).1
    obtain ⟨c, hs, hsig', _⟩ := latAffectedBlock_nonmax_red S.F (S.link u v ℓ α).F
      hpu' hBu_eq (by simp [hD' u]) haA hc₀A hac₀
    have hsigF : latSigma S.F a = some c := by
      rw [latSigma_of_parent_root S.F haF hpa hroot, hs]
    exact hdiff_sig (hsigF.trans hsig'.symm)
  have h := latCopyLink_spec S hu hv hroot hdiff hvalid hgv
  dsimp only at h; rw [hR0] at h; simpa using h

end LatencyIncUpdates

end Papers.arxiv_2409_18750
