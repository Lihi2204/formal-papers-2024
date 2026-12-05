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

public import Papers.arxiv_2409_18750.DynamicForestState

/-!
# Dynamic Temporal Forest Single-Copy Updates (Section 3, Lemmas 2 & Link/Cut)

This module implements and verifies all single-copy update operations for dynamic latency-free
temporal forests (`main.tex:366-416, 478-484`) in `O(log M)` worst-case time:

## Main definitions

* `dynCopyInsertNode`: unified 3-phase cycle-free insertion (`addLabel` and `link`).
* `dynCopyRemoveNode`: unified 3-phase cycle-free removal (`delLabel` and `cut`).
* `dynCopyCut`: `cut u` retrieving the unique label `ℓ` from `D_u` (`main.tex:483`).

## Main results

* `dynCopyInsertNode_spec`, `dynCopyAddLabel_spec`, `dynCopyLink_spec`: `O(log M)` `CostHoare`
  verification for label additions and links (via `lm_correct_updates` and `auxSigma_link_eq`).
* `dynCopyRemoveNode_spec`, `dynCopyDelLabel_spec`, `dynCopyCut_spec`: `O(log M)` `CostHoare`
  verification for label deletions and cuts (via `lm_correct_updates` and `auxSigma_cut_eq`).
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section DynamicUpdates

variable {V : Type} [LinearOrder V]

/-- Helper for cutting an optional node in a `WeightedRootedForest`. -/
private def dcCutOpt (W : WeightedRootedForest (AuxNode V)) :
    Option (AuxNode V) → WeightedRootedForest (AuxNode V)
  | none => W
  | some a => W.cut a

/-- Helper for Phase-1 `p₁` lookup in `ℬ_u` (`blockPredAtTime F u ℓ`). -/
private noncomputable def dcQueryP1 (u : V) (ℓ : ℤ) :
    (dynCopyLowerSpec V).Client (Option (AuxNode V)) :=
  dcDictB (.maxPrefix u (fun a => decide (a.time ≤ ℓ)))

/-- Helper for Phase-1 `p₂` lookup in `ℬ_v` (`finsetStrictPred (auxBlock F v) ⟨ℓ, u⟩`). -/
private noncomputable def dcQueryP2 (u v : V) (ℓ : ℤ) :
    (dynCopyLowerSpec V).Client (Option (AuxNode V)) :=
  dcDictB (.maxPrefix v (fun a => decide (a < ⟨ℓ, u⟩)))

/-- Unified 3-phase cycle-free node insertion for both `addLabel` and `link` (`main.tex:367-369,
479`): inserts `ℓ` into `D_u`, `⟨ℓ, u⟩` into `ℬ_v`, and `⟨ℓ, u⟩` into `auxF`, then cuts and
re-links the at most 3 affected nodes `{⟨ℓ, u⟩, p₁, p₂}` in `O(log M)` worst-case time. -/
noncomputable def dynCopyInsertNode (u v : V) (gv : Option V) (ℓ : ℤ) :
    (dynCopyLowerSpec V).Client Unit := do
  let p₁ ← dcQueryP1 u ℓ
  let p₂ ← dcQueryP2 u v ℓ
  dcDictD (.insert u ℓ)
  dcDictB (.insert v ⟨ℓ, u⟩)
  dcAux (.addSingleton ⟨ℓ, u⟩)
  doOpt p₁ fun a₁ => dcAux (.cut a₁)
  doOpt p₂ fun a₂ => dcAux (.cut a₂)
  dynCopyLinkFromDict ⟨ℓ, u⟩ v gv
  doOpt p₁ fun a₁ => dynCopyLinkFromDict a₁ u (some v)
  doOpt p₂ fun a₂ => dynCopyLinkFromDict a₂ v gv

/-- Unified 3-phase cycle-free node removal for both `delLabel` (`gp_u = some v`) and `cut`
(`gp_u = none`) (`main.tex:372-374, 483`): deletes `ℓ` from `D_u` and `⟨ℓ, u⟩` from `ℬ_v`, cuts
`⟨ℓ, u⟩`, `p₁`, `p₂`, deletes `⟨ℓ, u⟩` from `auxF`, and re-links `p₁`, `p₂` in `O(log M)`. -/
noncomputable def dynCopyRemoveNode (u v : V) (gp_u gv : Option V) (ℓ : ℤ) :
    (dynCopyLowerSpec V).Client Unit := do
  let p₁ ← dcQueryP1 u ℓ
  let p₂ ← dcQueryP2 u v ℓ
  dcDictD (.delete u ℓ)
  dcDictB (.delete v ⟨ℓ, u⟩)
  dcAux (.cut ⟨ℓ, u⟩)
  doOpt p₁ fun a₁ => dcAux (.cut a₁)
  doOpt p₂ fun a₂ => dcAux (.cut a₂)
  dcAux (.delSingleton ⟨ℓ, u⟩)
  doOpt p₁ fun a₁ => dynCopyLinkFromDict a₁ u gp_u
  doOpt p₂ fun a₂ => dynCopyLinkFromDict a₂ v gv

/-- Single-copy `cut u` (`main.tex:483`): reads the unique label `ℓ` from `D_u` and removes
`⟨ℓ, u⟩` via `dynCopyRemoveNode u v none gv ℓ`. -/
noncomputable def dynCopyCut (u v : V) (gv : Option V) :
    (dynCopyLowerSpec V).Client Unit := do
  let ℓOpt ← dcDictD (.minSuffix u (fun _ => true))
  doOpt ℓOpt fun ℓ => dynCopyRemoveNode u v none gv ℓ

private theorem card_auxBlock_le (F : TemporalForest V) (x : V) :
    (auxBlock F x).card ≤ F.totalLabels := by
  rw [← auxNodes_card F]
  exact Finset.card_le_card fun a ha =>
    (mem_auxNodes_iff F).mpr ⟨F.forest.mem_of_parent_some ((mem_auxBlock_iff F).mp ha).1,
      ((mem_auxBlock_iff F).mp ha).2⟩

private theorem card_labels_le (F : TemporalForest V) (x : V) :
    (F.labels x).card ≤ F.totalLabels := by
  by_cases hx : x ∈ F.forest.verts
  · rw [TemporalForest.totalLabels_eq]
    exact Finset.single_le_sum (f := fun y => (F.labels y).card) (fun _ _ => Nat.zero_le _) hx
  · rw [F.labels_empty_of_root x (F.forest.parent_of_notMem x hx), Finset.card_empty]
    exact Nat.zero_le _

private theorem max_filter_le_eq_blockPredAtTime (F : TemporalForest V) (u : V) (ℓ : ℤ) :
    WithBot.recBotCoe none some ((auxBlock F u).filter (fun a => a.time ≤ ℓ)).max =
      blockPredAtTime F u ℓ := by
  cases hmax : ((auxBlock F u).filter (fun a => a.time ≤ ℓ)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot]; symm; rw [blockPredAtTime_eq_none_iff]
    intro a ha; by_contra hle; push Not at hle
    exact Finset.notMem_empty a
      (by rw [← Finset.max_eq_bot.mp hmax]; exact Finset.mem_filter.mpr ⟨ha, hle⟩)
  | coe m =>
    simp only [WithBot.recBotCoe_coe]; symm; rw [blockPredAtTime_eq_some_iff]
    have hm := Finset.mem_filter.mp (Finset.mem_of_max hmax)
    exact ⟨hm.1, hm.2, fun y hy hyle =>
      Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hy, hyle⟩) hmax⟩

private theorem max_filter_lt_eq_finsetStrictPred {α : Type*} [LinearOrder α]
    (S : Finset α) (a : α) :
    WithBot.recBotCoe none some (S.filter (fun b => b < a)).max = finsetStrictPred S a := by
  cases hmax : (S.filter (fun b => b < a)).max with
  | bot =>
    simp only [WithBot.recBotCoe_bot]; symm; rw [finsetStrictPred_eq_none_iff]
    intro y hy; by_contra hlt; push Not at hlt
    exact Finset.notMem_empty y
      (by rw [← Finset.max_eq_bot.mp hmax]; exact Finset.mem_filter.mpr ⟨hy, hlt⟩)
  | coe m =>
    simp only [WithBot.recBotCoe_coe]; symm; rw [finsetStrictPred_eq_some_iff]
    have hm := Finset.mem_filter.mp (Finset.mem_of_max hmax)
    exact ⟨hm.1, hm.2, fun y hy hylt =>
      Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hy, hylt⟩) hmax⟩

private theorem ofAuxForest_weight_eq_of_sigma_eq (F F' : TemporalForest V) {a p : AuxNode V}
    (hsig : auxSigma F a = auxSigma F' a) (hp : auxSigma F a = some p)
    (hpa : F.forest.parent a.vertex = F'.forest.parent a.vertex)
    (hpp : F.forest.parent p.vertex = F'.forest.parent p.vertex) :
    (WeightedRootedForest.ofAuxForest F).weight a =
      (WeightedRootedForest.ofAuxForest F').weight a := by
  rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
    ← hsig, hp]; dsimp only
  rw [auxEdgeWeight_eq, auxEdgeWeight_eq, hpa, hpp]

theorem dynCopyInsertNode_spec (F F' : TemporalForest V) {u v : V} {gv : Option V} {ℓ : ℤ}
    (huv_ne : u ≠ v)
    (hnot : (⟨ℓ, u⟩ : AuxNode V) ∉ auxNodes F)
    (hpu' : F'.forest.parent u = some v) (hgv' : F'.forest.parent v = gv)
    (hD' : ∀ x, F'.labels x = if x = u then insert ℓ (F.labels u) else F.labels x)
    (hB' : ∀ x, auxBlock F' x = if x = v then insert ⟨ℓ, u⟩ (auxBlock F v) else auxBlock F x)
    (hpar_old : ∀ x, x ≠ u → F'.forest.parent x = F.forest.parent x)
    (hM' : F'.totalLabels = F.totalLabels + 1)
    (hupd : auxNodes F' = insert ⟨ℓ, u⟩ (auxNodes F) ∧
      ∀ a ∈ auxNodes F, a ∉ updateAffectedSet F u v ℓ → auxSigma F a = auxSigma F' a) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv F)
      (dynCopyInsertNode u v gv ℓ)
      (fun _ e' => dynCopyInv F' e')
      (fun _ => 27 * logBound (F.totalLabels + 1)) := by
  unfold dynCopyInsertNode
  let p₁Val := blockPredAtTime F u ℓ
  let p₂Val := finsetStrictPred (auxBlock F v) ⟨ℓ, u⟩
  let U := updateAffectedSet F u v ℓ
  have hU_eq : U = insert ⟨ℓ, u⟩ (p₁Val.toFinset ∪ p₂Val.toFinset) :=
    updateAffectedSet_eq F u v ℓ
  have hnew_mem : (⟨ℓ, u⟩ : AuxNode V) ∈ auxNodes F' :=
    hupd.1 ▸ Finset.mem_insert_self _ _
  have hp₁_mem : ∀ a₁, p₁Val = some a₁ → a₁ ∈ auxNodes F := fun a₁ h => by
    have hb := (blockPredAtTime_eq_some_iff F).mp h
    exact (mem_auxNodes_iff F).mpr ⟨F.forest.mem_of_parent_some ((mem_auxBlock_iff F).mp hb.1).1,
      ((mem_auxBlock_iff F).mp hb.1).2⟩
  have hp₂_mem : ∀ a₂, p₂Val = some a₂ → a₂ ∈ auxNodes F := fun a₂ h => by
    have hb := (finsetStrictPred_eq_some_iff.mp h).1
    exact (mem_auxNodes_iff F).mpr ⟨F.forest.mem_of_parent_some ((mem_auxBlock_iff F).mp hb).1,
      ((mem_auxBlock_iff F).mp hb).2⟩
  have hp₁_par' : ∀ a₁, p₁Val = some a₁ → F'.forest.parent a₁.vertex = some u := fun a₁ h => by
    have hb := ((mem_auxBlock_iff F).mp ((blockPredAtTime_eq_some_iff F).mp h).1).1
    have hne : a₁.vertex ≠ u := fun heq => by
      have := F.forest.depth_lt_of_parent_some hb; rw [heq] at this; omega
    rw [hpar_old _ hne, hb]
  have hp₂_par' : ∀ a₂, p₂Val = some a₂ → F'.forest.parent a₂.vertex = some v := fun a₂ h => by
    have hb := ((mem_auxBlock_iff F).mp (finsetStrictPred_eq_some_iff.mp h).1).1
    by_cases hne : a₂.vertex = u
    · rw [hne, hpu']
    · rw [hpar_old _ hne, hb]
  -- Phase 3: link `⟨ℓ, u⟩`, `p₁Val`, `p₂Val` from `dynCopySubforestInv F' U`.
  have hphase3 : StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopySubforestInv F' U)
      (do
        dynCopyLinkFromDict ⟨ℓ, u⟩ v gv
        doOpt p₁Val (fun a₁ => dynCopyLinkFromDict a₁ u (some v))
        doOpt p₂Val (fun a₂ => dynCopyLinkFromDict a₂ v gv))
      (fun _ e' => dynCopyInv F' e')
      (fun _ => 15 * logBound (F.totalLabels + 1)) := by
    have h1 := dynCopyLinkFromDict_spec F' U ⟨ℓ, u⟩ v gv hnew_mem
      (by rw [hU_eq]; exact Finset.mem_insert_self _ _) hpu' hgv'
    have h2 : StateTransitionSpec.CostHoare (dynCopyCharge V)
        (dynCopySubforestInv F' (U.erase ⟨ℓ, u⟩))
        (doOpt p₁Val fun a₁ => dynCopyLinkFromDict a₁ u (some v))
        (fun _ e' => dynCopySubforestInv F' ((U.erase ⟨ℓ, u⟩).erase (p₁Val.getD ⟨ℓ, u⟩)) e')
        (fun _ => 5 * logBound F'.totalLabels) := by
      cases hp1 : p₁Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        simpa [hp1] using h
      | some a₁ =>
        rw [doOpt_some]
        have ha₁_ne : a₁ ≠ ⟨ℓ, u⟩ := fun heq => hnot (heq ▸ hp₁_mem a₁ hp1)
        have ha₁_in : a₁ ∈ U.erase ⟨ℓ, u⟩ := by
          rw [Finset.mem_erase, hU_eq, hp1]
          exact ⟨ha₁_ne, Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp))⟩
        exact dynCopyLinkFromDict_spec F' (U.erase ⟨ℓ, u⟩) a₁ u (some v)
          (hupd.1 ▸ Finset.mem_insert_of_mem (hp₁_mem a₁ hp1)) ha₁_in (hp₁_par' a₁ hp1) hpu'
    let U₂ := (U.erase ⟨ℓ, u⟩).erase (p₁Val.getD ⟨ℓ, u⟩)
    have h3 : StateTransitionSpec.CostHoare (dynCopyCharge V)
        (dynCopySubforestInv F' U₂)
        (doOpt p₂Val fun a₂ => dynCopyLinkFromDict a₂ v gv)
        (fun _ e' => dynCopyInv F' e')
        (fun _ => 5 * logBound F'.totalLabels) := by
      cases hp2 : p₂Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        apply dynCopySubforestInv_empty
        have hU2_empty : U₂ = ∅ := by
          ext x; dsimp only [U₂]; rw [hU_eq, hp2]
          cases hp1 : p₁Val <;> simp; tauto
        rwa [← hU2_empty]
      | some a₂ =>
        rw [doOpt_some]
        have ha₂_ne : a₂ ≠ ⟨ℓ, u⟩ := fun heq => hnot (heq ▸ hp₂_mem a₂ hp2)
        have ha₂_in : a₂ ∈ U₂ := by
          simp only [U₂, Finset.mem_erase, hU_eq, hp2, Finset.mem_insert, Finset.mem_union,
            Option.mem_toFinset, Option.mem_def, or_true, and_true]
          refine ⟨?_, ha₂_ne⟩
          cases hp1 : p₁Val with
          | none => exact ha₂_ne
          | some a₁ =>
            intro heq; subst heq
            have h1p := ((mem_auxBlock_iff F).mp ((blockPredAtTime_eq_some_iff F).mp hp1).1).1
            have h2p := ((mem_auxBlock_iff F).mp (finsetStrictPred_eq_some_iff.mp hp2).1).1
            rw [h1p] at h2p
            exact huv_ne (Option.some.inj h2p)
        refine (dynCopyLinkFromDict_spec F' U₂ a₂ v gv
          (hupd.1 ▸ Finset.mem_insert_of_mem (hp₂_mem a₂ hp2)) ha₂_in
          (hp₂_par' a₂ hp2) hgv').consequence
          (fun _ h => h) (fun _ e' h => ?_) (fun _ _ => le_rfl)
        apply dynCopySubforestInv_empty
        have hemp : U₂.erase a₂ = ∅ := by
          ext x; simp only [U₂, Finset.mem_erase, hU_eq, hp2, Finset.notMem_empty, iff_false]
          cases hp1 : p₁Val <;> simp <;> tauto
        rwa [← hemp]
    have h23 := h2.bind (fun _ => h3) (fun _ _ _ _ _ => le_rfl)
    refine (h1.bind (fun _ => h23) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hM']; omega)
  -- Pointwise compositional verification of all 10 steps via `CostHoare.bind`.
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  have hcard_F : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hi_e.1]; change (auxForest F).verts.card = _; rw [auxForest_verts, auxNodes_card]
  have hp1_eq : avlMaxPrefix (fun a => decide (a.time ≤ ℓ)) (e₀.2.2.trees u) = p₁Val := by
    have hanti : ∀ x y : AuxNode V, x ≤ y → decide (y.time ≤ ℓ) = true →
        decide (x.time ≤ ℓ) = true := by
      intro x y hxy hy
      simp only [decide_eq_true_eq] at hy ⊢
      rcases AuxNode.le_iff.mp hxy with hlt | ⟨heq, _⟩ <;> omega
    rw [avlMaxPrefix_eq_max _ hanti (e₀.2.2.valid u).ordered]
    have hfilt : (e₀.2.2.trees u).elements.filter (fun a => decide (a.time ≤ ℓ) = true) =
        (auxBlock F u).filter (fun a => a.time ≤ ℓ) := by
      have := hi_e.2.2 u; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext a; simp [← this]
    rw [hfilt]
    exact max_filter_le_eq_blockPredAtTime F u ℓ
  have hp2_eq : avlMaxPrefix (fun a => decide (a < ⟨ℓ, u⟩)) (e₀.2.2.trees v) = p₂Val := by
    have hanti : ∀ x y : AuxNode V, x ≤ y → decide (y < ⟨ℓ, u⟩) = true →
        decide (x < ⟨ℓ, u⟩) = true := by
      intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy
    rw [avlMaxPrefix_eq_max _ hanti (e₀.2.2.valid v).ordered]
    have hfilt : (e₀.2.2.trees v).elements.filter (fun a => decide (a < ⟨ℓ, u⟩) = true) =
        (auxBlock F v).filter (fun a => a < ⟨ℓ, u⟩) := by
      have := hi_e.2.2 v; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext a; simp [← this]
    rw [hfilt]
    exact max_filter_lt_eq_finsetStrictPred (auxBlock F v) ⟨ℓ, u⟩
  let D1 := e₀.2.1.insertKey u ℓ
  let B1 := e₀.2.2.insertKey v ⟨ℓ, u⟩
  let W0 := e₀.1.addSingleton ⟨ℓ, u⟩
  let W1 := dcCutOpt W0 p₁Val
  let W2 := dcCutOpt W1 p₂Val
  have hW0_v : W0.forest.verts = auxNodes F' := by
    dsimp only [W0]; rw [e₀.1.addSingleton_verts, hi_e.1, hupd.1]
    change insert _ (auxForest F).verts = _; rw [auxForest_verts]
  have hW1_v : W1.forest.verts = auxNodes F' := by
    dsimp only [W1, dcCutOpt]; cases p₁Val <;> simp [hW0_v]
  have hW2_v : W2.forest.verts = auxNodes F' := by
    dsimp only [W2, dcCutOpt]; cases p₂Val <;> simp [hW1_v]
  have hcard_W0 : W0.forest.verts.card = F.totalLabels + 1 := by
    rw [hW0_v, auxNodes_card, hM']
  have hcard_W1 : W1.forest.verts.card = F.totalLabels + 1 := by
    rw [hW1_v, auxNodes_card, hM']
  have hsubf : dynCopySubforestInv F' U (W2, (D1, B1)) := by
    have hpar_e : ∀ x, e₀.1.forest.parent x = auxSigma F x := fun x => by
      rw [hi_e.1]; change (auxForest F).parent x = _; exact auxForest_parent F x
    have hwt_e : ∀ x, e₀.1.weight x = (WeightedRootedForest.ofAuxForest F).weight x := fun x => by
      rw [hi_e.1]
    refine ⟨hW2_v, fun x => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
    · by_cases hxU : x ∈ U
      · simp only [hxU, ↓reduceIte]
        rw [hU_eq, Finset.mem_insert, Finset.mem_union] at hxU
        rcases hxU with rfl | h1 | h2
        · dsimp only [W2, W1, W0, dcCutOpt]
          have hn : auxSigma F ⟨ℓ, u⟩ = none := auxSigma_of_notMem F hnot
          cases p₂Val <;> cases p₁Val <;> simp [hpar_e, hn]
        · cases hp1 : p₁Val with
          | none => simp [hp1] at h1
          | some a₁ =>
            rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
            dsimp only [W2, W1, dcCutOpt]; rw [hp1]
            cases p₂Val <;> simp
        · cases hp2 : p₂Val with
          | none => simp [hp2] at h2
          | some a₂ =>
            rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
            dsimp only [W2, dcCutOpt]; rw [hp2]; simp
      · simp only [hxU, ↓reduceIte]
        have hx_ne : x ≠ ⟨ℓ, u⟩ := fun h => hxU (by rw [h, hU_eq]; exact Finset.mem_insert_self _ _)
        have hx1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 h =>
          hxU (by rw [h, hU_eq, hp1]; simp)
        have hx2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 h =>
          hxU (by rw [h, hU_eq, hp2]; simp)
        have hW2_x : W2.forest.parent x = auxSigma F x := by
          dsimp only [W2, W1, W0, dcCutOpt]
          cases hp2 : p₂Val with
          | none =>
            cases hp1 : p₁Val with
            | none => simp [hpar_e]
            | some a₁ => simp [hx1 a₁ hp1, hpar_e]
          | some a₂ =>
            simp only [WeightedRootedForest.cut_parent, hx2 a₂ hp2, ↓reduceIte]
            cases hp1 : p₁Val with
            | none => simp [hpar_e]
            | some a₁ => simp [hx1 a₁ hp1, hpar_e]
        rw [hW2_x]
        by_cases hxF : x ∈ auxNodes F
        · exact hupd.2 x hxF hxU
        · have hxF' : x ∉ auxNodes F' := by rw [hupd.1, Finset.mem_insert]; tauto
          rw [auxSigma_of_notMem F hxF, auxSigma_of_notMem F' hxF']
    · by_cases hxU : x ∈ U
      · simp only [hxU, ↓reduceIte]
        rw [hU_eq, Finset.mem_insert, Finset.mem_union] at hxU
        rcases hxU with rfl | h1 | h2
        · dsimp only [W2, W1, W0, dcCutOpt]
          cases p₂Val <;> cases p₁Val <;> simp [hwt_e, auxSigma_of_notMem F hnot]
        · cases hp1 : p₁Val with
          | none => simp [hp1] at h1
          | some a₁ =>
            rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
            dsimp only [W2, W1, dcCutOpt]; rw [hp1]
            cases p₂Val <;> simp
        · cases hp2 : p₂Val with
          | none => simp [hp2] at h2
          | some a₂ =>
            rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
            dsimp only [W2, dcCutOpt]; rw [hp2]; simp
      · simp only [hxU, ↓reduceIte]
        have hx_ne : x ≠ ⟨ℓ, u⟩ := fun h => hxU (by rw [h, hU_eq]; exact Finset.mem_insert_self _ _)
        have hx1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 h =>
          hxU (by rw [h, hU_eq, hp1]; simp)
        have hx2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 h =>
          hxU (by rw [h, hU_eq, hp2]; simp)
        have hW2_w : W2.weight x = (WeightedRootedForest.ofAuxForest F).weight x := by
          dsimp only [W2, W1, W0, dcCutOpt]
          cases hp2 : p₂Val with
          | none =>
            cases hp1 : p₁Val with
            | none => simp [hwt_e]
            | some a₁ => simp [hx1 a₁ hp1, hwt_e]
          | some a₂ =>
            simp only [WeightedRootedForest.cut_weight, hx2 a₂ hp2, ↓reduceIte]
            cases hp1 : p₁Val with
            | none => simp [hwt_e]
            | some a₁ => simp [hx1 a₁ hp1, hwt_e]
        rw [hW2_w]
        by_cases hxF : x ∈ auxNodes F
        · have hsig := hupd.2 x hxF hxU
          cases hs : auxSigma F x with
          | none =>
            rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
              ← hsig, hs]
          | some p =>
            have hpx_eq : F.forest.parent x.vertex = F'.forest.parent x.vertex := by
              by_cases hxu : x.vertex = u
              · rw [hxu, hpu']
                by_contra hne
                cases hp0 : F.forest.parent u with
                | none =>
                  have hx_lab := ((mem_auxNodes_iff F).mp hxF).2
                  rw [hxu, F.labels_empty_of_root u hp0] at hx_lab
                  exact Finset.notMem_empty _ hx_lab
                | some q =>
                  exact hne (by
                    have hxb : x ∈ auxBlock F q := (mem_auxBlock_iff F).mpr
                      ⟨hxu ▸ hp0, ((mem_auxNodes_iff F).mp hxF).2⟩
                    have hxb' : x ∈ auxBlock F' q := by
                      rw [hB' q]; by_cases hqv : q = v
                      · subst hqv; simp [hxb]
                      · simp [hqv, hxb]
                    have := ((mem_auxBlock_iff F').mp hxb').1
                    rw [hxu, hpu'] at this; exact hp0.trans this.symm)
              · exact (hpar_old x.vertex hxu).symm
            have hpp_eq : F.forest.parent p.vertex = F'.forest.parent p.vertex := by
              have hpF : p ∈ auxNodes F := auxSigma_mem F hs
              by_cases hpu_eq : p.vertex = u
              · cases hp0 : F.forest.parent u with
                | none =>
                  have hp_lab := ((mem_auxNodes_iff F).mp hpF).2
                  rw [hpu_eq, F.labels_empty_of_root u hp0] at hp_lab
                  exact (Finset.notMem_empty _ hp_lab).elim
                | some q =>
                  have hpb : p ∈ auxBlock F q :=
                    (mem_auxBlock_iff F).mpr ⟨hpu_eq ▸ hp0, ((mem_auxNodes_iff F).mp hpF).2⟩
                  have hpb' : p ∈ auxBlock F' q := by
                    rw [hB' q]; by_cases hqv : q = v
                    · subst hqv; simp [hpb]
                    · simp [hqv, hpb]
                  have := ((mem_auxBlock_iff F').mp hpb').1
                  rw [hpu_eq, hpu'] at this
                  rw [hpu_eq, hp0, hpu']; exact Option.some_inj.mpr (Option.some.inj this).symm
              · exact (hpar_old p.vertex hpu_eq).symm
            exact ofAuxForest_weight_eq_of_sigma_eq F F' hsig hs hpx_eq hpp_eq
        · have hxF' : x ∉ auxNodes F' := by rw [hupd.1, Finset.mem_insert]; tauto
          rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
            auxSigma_of_notMem F hxF, auxSigma_of_notMem F' hxF']
    · dsimp only [D1]; rw [AVLDictFamilyState.insertKey_setAt, hi_e.2.1 u, hi_e.2.1 y, hD' y]
    · dsimp only [B1]; rw [AVLDictFamilyState.insertKey_setAt, hi_e.2.2 v, hi_e.2.2 y, hB' y]
  have hlog_le := logBound_mono (show F.totalLabels ≤ F.totalLabels + 1 by omega)
  have hs1 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcQueryP1 u ℓ) (fun a e => a = p₁Val ∧ e = e₀) (fun _ => 2 * logBound (F.totalLabels + 1)) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨⟨hp1_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_maxPrefix, hi_e.2.2 u]
      exact (Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F u))).trans (by omega)
  have hs2 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcQueryP2 u v ℓ) (fun a e => a = p₂Val ∧ e = e₀)
      (fun _ => 2 * logBound (F.totalLabels + 1)) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨⟨hp2_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_maxPrefix, hi_e.2.2 v]
      exact (Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F v))).trans (by omega)
  have hs3 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcDictD (.insert u ℓ)) (fun _ e => e = (e₀.1, (D1, e₀.2.2)))
      (fun _ => 2 * logBound (F.totalLabels + 1)) :=
    dcDictD_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨rfl, ?_⟩
      rw [avlDictCharge_insert, hi_e.2.1 u]
      exact (Nat.mul_le_mul_left 2 (logBound_mono (card_labels_le F u))).trans (by omega)
  have hs4 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (e₀.1, (D1, e₀.2.2)))
      (dcDictB (.insert v ⟨ℓ, u⟩)) (fun _ e => e = (e₀.1, (D1, B1)))
      (fun _ => 2 * logBound (F.totalLabels + 1)) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨rfl, ?_⟩
      rw [avlDictCharge_insert, hi_e.2.2 v]
      exact (Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F v))).trans (by omega)
  have hs5 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (e₀.1, (D1, B1)))
      (dcAux (.addSingleton ⟨ℓ, u⟩)) (fun _ e => e = (W0, (D1, B1)))
      (fun _ => logBound (F.totalLabels + 1)) :=
    dcAux_costHoare _ _ _ _ fun e he => by
      subst e
      have hnotv : (⟨ℓ, u⟩ : AuxNode V) ∉ e₀.1.forest.verts := by
        rw [hi_e.1]; change _ ∉ (auxForest F).verts; rw [auxForest_verts]; exact hnot
      exact ⟨hnotv, rfl, by rw [dwfCharge_eq_logBound, hcard_F]; exact hlog_le⟩
  have hs6 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (W0, (D1, B1)))
      (doOpt p₁Val fun a₁ => dcAux (.cut a₁)) (fun _ e => e = (W1, (D1, B1)))
      (fun _ => logBound (F.totalLabels + 1)) := by
    dsimp only [W1, dcCutOpt]
    cases hp1 : p₁Val with
    | none =>
      rw [doOpt_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some a₁ =>
      rw [doOpt_some]
      exact dcAux_costHoare _ _ _ _ fun e he => by
        subst e
        have hm : a₁ ∈ W0.forest.verts := by
          rw [hW0_v, hupd.1]; exact Finset.mem_insert_of_mem (hp₁_mem a₁ hp1)
        exact ⟨hm, rfl, by rw [dwfCharge_eq_logBound, hcard_W0]⟩
  have hs7 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (W1, (D1, B1)))
      (doOpt p₂Val fun a₂ => dcAux (.cut a₂)) (fun _ e => dynCopySubforestInv F' U e)
      (fun _ => logBound (F.totalLabels + 1)) := by
    cases hp2 : p₂Val with
    | none =>
      rw [doOpt_none]
      refine (StateTransitionSpec.CostHoare.pure () fun e he => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      subst e; simpa [W2, dcCutOpt, hp2] using hsubf
    | some a₂ =>
      rw [doOpt_some]
      exact dcAux_costHoare _ _ _ _ fun e he => by
        subst e
        have hm : a₂ ∈ W1.forest.verts := by
          rw [hW1_v, hupd.1]; exact Finset.mem_insert_of_mem (hp₂_mem a₂ hp2)
        refine ⟨hm, ?_, by rw [dwfCharge_eq_logBound, hcard_W1]⟩
        simpa [W2, dcCutOpt, hp2] using hsubf
  refine costHoare_bind_val hs1 (next := fun _ => 25 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs2 (next := fun _ => 23 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs3 (next := fun _ => 21 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs4 (next := fun _ => 19 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs5 (next := fun _ => 18 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs6 (next := fun _ => 17 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs7 (next := fun _ => 15 * logBound (F.totalLabels + 1)) ?_
    (fun _ _ _ _ => by omega)
  exact hphase3

theorem dynCopyRemoveNode_spec (F F' : TemporalForest V) {u v : V} {gp_u gv : Option V} {ℓ : ℤ}
    (huv_ne : u ≠ v)
    (hmem : (⟨ℓ, u⟩ : AuxNode V) ∈ auxNodes F)
    (hpu : F.forest.parent u = some v)
    (hpu' : F'.forest.parent u = gp_u) (hgv' : F'.forest.parent v = gv)
    (hD' : ∀ x, F'.labels x = if x = u then (F.labels u).erase ℓ else F.labels x)
    (hB' : ∀ x, auxBlock F' x = if x = v then (auxBlock F v).erase ⟨ℓ, u⟩ else auxBlock F x)
    (hpar_old : ∀ x, x ≠ u → F'.forest.parent x = F.forest.parent x)
    (hM' : F'.totalLabels + 1 = F.totalLabels)
    (hupd : auxNodes F' = (auxNodes F).erase ⟨ℓ, u⟩ ∧
      ∀ a ∈ auxNodes F', a ∉ updateAffectedSet F' u v ℓ → auxSigma F' a = auxSigma F a) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv F)
      (dynCopyRemoveNode u v gp_u gv ℓ)
      (fun _ e' => dynCopyInv F' e')
      (fun _ => 23 * logBound F.totalLabels) := by
  unfold dynCopyRemoveNode
  let p₁Val := blockPredAtTime F' u ℓ
  let p₂Val := finsetStrictPred (auxBlock F' v) ⟨ℓ, u⟩
  let U := p₁Val.toFinset ∪ p₂Val.toFinset
  have hBu_eq : auxBlock F' u = auxBlock F u := by simp [hB' u, huv_ne]
  have hp₁_same : blockPredAtTime F u ℓ = p₁Val := by
    dsimp only [p₁Val]
    rw [← max_filter_le_eq_blockPredAtTime F u ℓ,
      ← max_filter_le_eq_blockPredAtTime F' u ℓ, hBu_eq]
  have hp₂_same : finsetStrictPred (auxBlock F v) ⟨ℓ, u⟩ = p₂Val := by
    dsimp only [p₂Val]
    rw [← max_filter_lt_eq_finsetStrictPred, ← max_filter_lt_eq_finsetStrictPred]
    congr 2; simp only [hB' v, ↓reduceIte]
    ext a; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨ha, hlt⟩ => ⟨⟨ne_of_lt hlt, ha⟩, hlt⟩, fun ⟨⟨_, ha⟩, hlt⟩ => ⟨ha, hlt⟩⟩
  have hU_full : updateAffectedSet F' u v ℓ = insert ⟨ℓ, u⟩ U := updateAffectedSet_eq F' u v ℓ
  have hp₁_mem' : ∀ a₁, p₁Val = some a₁ → a₁ ∈ auxNodes F' := fun a₁ h => by
    have hb := (blockPredAtTime_eq_some_iff F').mp h
    exact (mem_auxNodes_iff F').mpr ⟨F'.forest.mem_of_parent_some ((mem_auxBlock_iff F').mp hb.1).1,
      ((mem_auxBlock_iff F').mp hb.1).2⟩
  have hp₂_mem' : ∀ a₂, p₂Val = some a₂ → a₂ ∈ auxNodes F' := fun a₂ h => by
    have hb := (finsetStrictPred_eq_some_iff.mp h).1
    exact (mem_auxNodes_iff F').mpr ⟨F'.forest.mem_of_parent_some ((mem_auxBlock_iff F').mp hb).1,
      ((mem_auxBlock_iff F').mp hb).2⟩
  have hp₁_par' : ∀ a₁, p₁Val = some a₁ → F'.forest.parent a₁.vertex = some u := fun a₁ h =>
    ((mem_auxBlock_iff F').mp ((blockPredAtTime_eq_some_iff F').mp h).1).1
  have hp₂_par' : ∀ a₂, p₂Val = some a₂ → F'.forest.parent a₂.vertex = some v := fun a₂ h =>
    ((mem_auxBlock_iff F').mp (finsetStrictPred_eq_some_iff.mp h).1).1
  -- Phase 3: link `p₁Val` and `p₂Val` from `dynCopySubforestInv F' U`.
  have hphase3 : StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopySubforestInv F' U)
      (do
        doOpt p₁Val (fun a₁ => dynCopyLinkFromDict a₁ u gp_u)
        doOpt p₂Val (fun a₂ => dynCopyLinkFromDict a₂ v gv))
      (fun _ e' => dynCopyInv F' e')
      (fun _ => 10 * logBound F.totalLabels) := by
    have h1 : StateTransitionSpec.CostHoare (dynCopyCharge V)
        (dynCopySubforestInv F' U)
        (doOpt p₁Val fun a₁ => dynCopyLinkFromDict a₁ u gp_u)
        (fun _ e' => dynCopySubforestInv F' p₂Val.toFinset e')
        (fun _ => 5 * logBound F'.totalLabels) := by
      cases hp1 : p₁Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        simpa [U, hp1] using h
      | some a₁ =>
        rw [doOpt_some]
        have ha₁_in : a₁ ∈ U := by rw [Finset.mem_union, hp1]; left; simp
        refine (dynCopyLinkFromDict_spec F' U a₁ u gp_u (hp₁_mem' a₁ hp1) ha₁_in
          (hp₁_par' a₁ hp1) hpu').consequence
          (fun _ h => h) (fun _ e' h => ?_) (fun _ _ => le_rfl)
        have herase : U.erase a₁ = p₂Val.toFinset := by
          ext x; simp only [U, Finset.mem_erase, Finset.mem_union, hp1, Option.mem_toFinset,
            Option.mem_def, Option.some.injEq]
          constructor
          · rintro ⟨hxne, rfl | h2⟩
            · exact (hxne rfl).elim
            · exact h2
          · intro h2
            refine ⟨fun heq => ?_, Or.inr h2⟩
            subst heq
            have h1p := hp₁_par' x hp1
            cases hp2 : p₂Val with
            | none => simp [hp2] at h2
            | some a₂ =>
              rw [hp2, Option.some.injEq] at h2; subst h2
              have h2p := hp₂_par' a₂ hp2
              rw [h1p] at h2p; exact huv_ne (Option.some.inj h2p)
        rwa [herase] at h
    have h2 : StateTransitionSpec.CostHoare (dynCopyCharge V)
        (dynCopySubforestInv F' p₂Val.toFinset)
        (doOpt p₂Val fun a₂ => dynCopyLinkFromDict a₂ v gv)
        (fun _ e' => dynCopyInv F' e')
        (fun _ => 5 * logBound F'.totalLabels) := by
      cases hp2 : p₂Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h =>
          dynCopySubforestInv_empty (by simpa [hp2] using h)).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      | some a₂ =>
        rw [doOpt_some]
        refine (dynCopyLinkFromDict_spec F' (some a₂).toFinset a₂ v gv (hp₂_mem' a₂ hp2)
          (by simp) (hp₂_par' a₂ hp2) hgv').consequence
          (fun _ h => h) (fun _ e' h => dynCopySubforestInv_empty (by simpa using h))
          (fun _ _ => le_rfl)
    refine (h1.bind (fun _ => h2) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by
        have := logBound_mono (show F'.totalLabels ≤ F.totalLabels by omega); omega)
  -- Pointwise compositional verification of all 10 steps.
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  have hcard_F : e₀.1.forest.verts.card = F.totalLabels := by
    rw [hi_e.1]; change (auxForest F).verts.card = _; rw [auxForest_verts, auxNodes_card]
  have hp1_eq : avlMaxPrefix (fun a => decide (a.time ≤ ℓ)) (e₀.2.2.trees u) = p₁Val := by
    rw [← hp₁_same]
    have hanti : ∀ x y : AuxNode V, x ≤ y → decide (y.time ≤ ℓ) = true →
        decide (x.time ≤ ℓ) = true := by
      intro x y hxy hy
      simp only [decide_eq_true_eq] at hy ⊢
      rcases AuxNode.le_iff.mp hxy with hlt | ⟨heq, _⟩ <;> omega
    rw [avlMaxPrefix_eq_max _ hanti (e₀.2.2.valid u).ordered]
    have hfilt : (e₀.2.2.trees u).elements.filter (fun a => decide (a.time ≤ ℓ) = true) =
        (auxBlock F u).filter (fun a => a.time ≤ ℓ) := by
      have := hi_e.2.2 u; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext a; simp [← this]
    rw [hfilt]
    exact max_filter_le_eq_blockPredAtTime F u ℓ
  have hp2_eq : avlMaxPrefix (fun a => decide (a < ⟨ℓ, u⟩)) (e₀.2.2.trees v) = p₂Val := by
    rw [← hp₂_same]
    have hanti : ∀ x y : AuxNode V, x ≤ y → decide (y < ⟨ℓ, u⟩) = true →
        decide (x < ⟨ℓ, u⟩) = true := by
      intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy
    rw [avlMaxPrefix_eq_max _ hanti (e₀.2.2.valid v).ordered]
    have hfilt : (e₀.2.2.trees v).elements.filter (fun a => decide (a < ⟨ℓ, u⟩) = true) =
        (auxBlock F v).filter (fun a => a < ⟨ℓ, u⟩) := by
      have := hi_e.2.2 v; rw [AVLDictFamilyState.setAt_eq_elements] at this; ext a; simp [← this]
    rw [hfilt]
    exact max_filter_lt_eq_finsetStrictPred (auxBlock F v) ⟨ℓ, u⟩
  let D1 := e₀.2.1.deleteKey u ℓ
  let B1 := e₀.2.2.deleteKey v ⟨ℓ, u⟩
  let W0 := e₀.1.cut ⟨ℓ, u⟩
  let W1 := dcCutOpt W0 p₁Val
  let W2 := dcCutOpt W1 p₂Val
  have hW0_v : W0.forest.verts = auxNodes F := by
    dsimp only [W0]; rw [e₀.1.cut_verts, hi_e.1]; change (auxForest F).verts = _
    exact auxForest_verts F
  have hW1_v : W1.forest.verts = auxNodes F := by
    dsimp only [W1, dcCutOpt]; cases p₁Val <;> simp [hW0_v]
  have hW2_v : W2.forest.verts = auxNodes F := by
    dsimp only [W2, dcCutOpt]; cases p₂Val <;> simp [hW1_v]
  have hW2_root : W2.forest.parent ⟨ℓ, u⟩ = none := by
    dsimp only [W2, W1, W0, dcCutOpt]; cases p₂Val <;> cases p₁Val <;> simp
  have hW2_leaf : ∀ y, W2.forest.parent y ≠ some ⟨ℓ, u⟩ := by
    intro y hy
    by_cases hy_eq : y = ⟨ℓ, u⟩
    · subst hy_eq; rw [hW2_root] at hy; cases hy
    · by_cases hyU : y ∈ U
      · rw [Finset.mem_union] at hyU
        rcases hyU with h1 | h2
        · cases hp1 : p₁Val with
          | none => simp [hp1] at h1
          | some a₁ =>
            rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
            dsimp only [W2, W1, dcCutOpt] at hy; rw [hp1] at hy
            cases hp2 : p₂Val <;> simp [hp2] at hy
        · cases hp2 : p₂Val with
          | none => simp [hp2] at h2
          | some a₂ =>
            rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
            dsimp only [W2, dcCutOpt] at hy; rw [hp2] at hy; simp at hy
      · have hpar_e : e₀.1.forest.parent y = auxSigma F y := by
          rw [hi_e.1]; change (auxForest F).parent y = _; exact auxForest_parent F y
        have hy1 : ∀ a₁, p₁Val = some a₁ → y ≠ a₁ := fun a₁ hp1 h => hyU (by simp [U, hp1, h])
        have hy2 : ∀ a₂, p₂Val = some a₂ → y ≠ a₂ := fun a₂ hp2 h => hyU (by simp [U, hp2, h])
        have hy_orig : W2.forest.parent y = auxSigma F y := by
          dsimp only [W2, W1, W0, dcCutOpt]
          cases hp2 : p₂Val with
          | none =>
            cases hp1 : p₁Val with
            | none => simp [hy_eq, hpar_e]
            | some a₁ => simp [hy1 a₁ hp1, hy_eq, hpar_e]
          | some a₂ =>
            simp only [WeightedRootedForest.cut_parent, hy2 a₂ hp2, ↓reduceIte]
            cases hp1 : p₁Val with
            | none => simp [hy_eq, hpar_e]
            | some a₁ => simp [hy1 a₁ hp1, hy_eq, hpar_e]
        rw [hy_orig] at hy
        have hy_in_F : y ∈ auxNodes F := by
          by_contra hnot; rw [auxSigma_of_notMem F hnot] at hy; cases hy
        have hy_in_F' : y ∈ auxNodes F' := by rw [hupd.1, Finset.mem_erase]; exact ⟨hy_eq, hy_in_F⟩
        have hnot_full : y ∉ updateAffectedSet F' u v ℓ := by
          rw [hU_full, Finset.mem_insert]; tauto
        have hsig' : auxSigma F' y = some ⟨ℓ, u⟩ := (hupd.2 y hy_in_F' hnot_full).trans hy
        have hmem' := auxSigma_mem F' hsig'
        rw [hupd.1, Finset.mem_erase] at hmem'
        exact hmem'.1 rfl
  have hsubf : dynCopySubforestInv F' U (W2.delSingleton ⟨ℓ, u⟩, (D1, B1)) := by
    obtain ⟨hdv, hdp, hdw⟩ := W2.delSingleton_of_leaf hW2_leaf
    have hpar_e : ∀ x, e₀.1.forest.parent x = auxSigma F x := fun x => by
      rw [hi_e.1]; change (auxForest F).parent x = _; exact auxForest_parent F x
    have hwt_e : ∀ x, e₀.1.weight x = (WeightedRootedForest.ofAuxForest F).weight x := fun x => by
      rw [hi_e.1]
    refine ⟨by rw [hdv, hW2_v, hupd.1], fun x => ?_, fun x => ?_, fun y => ?_, fun y => ?_⟩
    · rw [hdp x]
      by_cases hx_eq : x = ⟨ℓ, u⟩
      · subst hx_eq
        have hnot' : (⟨ℓ, u⟩ : AuxNode V) ∉ auxNodes F' := by rw [hupd.1]; simp
        simp [auxSigma_of_notMem F' hnot']
      · simp only [hx_eq, ↓reduceIte]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          rw [Finset.mem_union] at hxU
          rcases hxU with h1 | h2
          · cases hp1 : p₁Val with
            | none => simp [hp1] at h1
            | some a₁ =>
              rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
              dsimp only [W2, W1, dcCutOpt]; rw [hp1]; cases p₂Val <;> simp
          · cases hp2 : p₂Val with
            | none => simp [hp2] at h2
            | some a₂ =>
              rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
              dsimp only [W2, dcCutOpt]; rw [hp2]; simp
        · simp only [hxU, ↓reduceIte]
          have hx1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 h => hxU (by simp [U, hp1, h])
          have hx2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 h => hxU (by simp [U, hp2, h])
          have hW2_x : W2.forest.parent x = auxSigma F x := by
            dsimp only [W2, W1, W0, dcCutOpt]
            cases hp2 : p₂Val with
            | none =>
              cases hp1 : p₁Val with
              | none => simp [hx_eq, hpar_e]
              | some a₁ => simp [hx1 a₁ hp1, hx_eq, hpar_e]
            | some a₂ =>
              simp only [WeightedRootedForest.cut_parent, hx2 a₂ hp2, ↓reduceIte]
              cases hp1 : p₁Val with
              | none => simp [hx_eq, hpar_e]
              | some a₁ => simp [hx1 a₁ hp1, hx_eq, hpar_e]
          rw [hW2_x]
          by_cases hxF' : x ∈ auxNodes F'
          · exact (hupd.2 x hxF' (by rw [hU_full, Finset.mem_insert]; tauto)).symm
          · have hxF : x ∉ auxNodes F := fun h =>
              hxF' (by rw [hupd.1, Finset.mem_erase]; exact ⟨hx_eq, h⟩)
            rw [auxSigma_of_notMem F hxF, auxSigma_of_notMem F' hxF']
    · rw [hdw x]
      by_cases hx_eq : x = ⟨ℓ, u⟩
      · subst hx_eq
        have hnot' : (⟨ℓ, u⟩ : AuxNode V) ∉ auxNodes F' := by rw [hupd.1]; simp
        simp [auxSigma_of_notMem F' hnot']
      · simp only [hx_eq, ↓reduceIte]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          rw [Finset.mem_union] at hxU
          rcases hxU with h1 | h2
          · cases hp1 : p₁Val with
            | none => simp [hp1] at h1
            | some a₁ =>
              rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
              dsimp only [W2, W1, dcCutOpt]; rw [hp1]; cases p₂Val <;> simp
          · cases hp2 : p₂Val with
            | none => simp [hp2] at h2
            | some a₂ =>
              rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
              dsimp only [W2, dcCutOpt]; rw [hp2]; simp
        · simp only [hxU, ↓reduceIte]
          have hx1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 h => hxU (by simp [U, hp1, h])
          have hx2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 h => hxU (by simp [U, hp2, h])
          have hW2_w : W2.weight x = (WeightedRootedForest.ofAuxForest F).weight x := by
            dsimp only [W2, W1, W0, dcCutOpt]
            cases hp2 : p₂Val with
            | none =>
              cases hp1 : p₁Val with
              | none => simp [hx_eq, hwt_e]
              | some a₁ => simp [hx1 a₁ hp1, hx_eq, hwt_e]
            | some a₂ =>
              simp only [WeightedRootedForest.cut_weight, hx2 a₂ hp2, ↓reduceIte]
              cases hp1 : p₁Val with
              | none => simp [hx_eq, hwt_e]
              | some a₁ => simp [hx1 a₁ hp1, hx_eq, hwt_e]
          rw [hW2_w]
          by_cases hxF' : x ∈ auxNodes F'
          · have hsig := (hupd.2 x hxF' (by rw [hU_full, Finset.mem_insert]; tauto)).symm
            cases hs : auxSigma F x with
            | none =>
              rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
                ← hsig, hs]
            | some p =>
              have hpF' : p ∈ auxNodes F' := auxSigma_mem F' (hsig.symm.trans hs)
              have hpar_eq_of_mem : ∀ z ∈ auxNodes F',
                  F.forest.parent z.vertex = F'.forest.parent z.vertex := by
                intro z hz
                by_cases hzu : z.vertex = u
                · have hz_lab := ((mem_auxNodes_iff F').mp hz).2
                  rw [hzu] at hz_lab
                  have hpu'_ne : F'.forest.parent u ≠ none := fun h => by
                    rw [F'.labels_empty_of_root u h] at hz_lab; exact Finset.notMem_empty _ hz_lab
                  cases hq : F'.forest.parent u with
                  | none => exact (hpu'_ne hq).elim
                  | some q =>
                    have hzb' : z ∈ auxBlock F' q := (mem_auxBlock_iff F').mpr
                      ⟨hzu ▸ hq, ((mem_auxNodes_iff F').mp hz).2⟩
                    have hzb : z ∈ auxBlock F q := by
                      rw [hB' q] at hzb'
                      by_cases hqv : q = v
                      · simp only [hqv, ↓reduceIte] at hzb'
                        exact hqv ▸ (Finset.mem_erase.mp hzb').2
                      · simp only [hqv, ↓reduceIte] at hzb'; exact hzb'
                    have := ((mem_auxBlock_iff F).mp hzb).1
                    rw [hzu, hpu] at this
                    rw [hzu, hpu, hq]; exact Option.some_inj.mpr (Option.some.inj this)
                · exact (hpar_old z.vertex hzu).symm
              exact ofAuxForest_weight_eq_of_sigma_eq F F' hsig hs
                (hpar_eq_of_mem x hxF') (hpar_eq_of_mem p hpF')
          · have hxF : x ∉ auxNodes F := fun h =>
              hxF' (by rw [hupd.1, Finset.mem_erase]; exact ⟨hx_eq, h⟩)
            rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
              auxSigma_of_notMem F hxF, auxSigma_of_notMem F' hxF']
    · dsimp only [D1]; rw [AVLDictFamilyState.deleteKey_setAt, hi_e.2.1 u, hi_e.2.1 y, hD' y]
    · dsimp only [B1]; rw [AVLDictFamilyState.deleteKey_setAt, hi_e.2.2 v, hi_e.2.2 y, hB' y]
  have hs1 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcQueryP1 u ℓ) (fun a e => a = p₁Val ∧ e = e₀) (fun _ => 2 * logBound F.totalLabels) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨⟨hp1_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_maxPrefix, hi_e.2.2 u]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F u))
  have hs2 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcQueryP2 u v ℓ) (fun a e => a = p₂Val ∧ e = e₀) (fun _ => 2 * logBound F.totalLabels) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨⟨hp2_eq, rfl⟩, ?_⟩
      rw [avlDictCharge_maxPrefix, hi_e.2.2 v]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F v))
  have hs3 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = e₀)
      (dcDictD (.delete u ℓ)) (fun _ e => e = (e₀.1, (D1, e₀.2.2)))
      (fun _ => 2 * logBound F.totalLabels) :=
    dcDictD_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨rfl, ?_⟩
      rw [avlDictCharge_delete, hi_e.2.1 u]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_labels_le F u))
  have hs4 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (e₀.1, (D1, e₀.2.2)))
      (dcDictB (.delete v ⟨ℓ, u⟩)) (fun _ e => e = (e₀.1, (D1, B1)))
      (fun _ => 2 * logBound F.totalLabels) :=
    dcDictB_costHoare _ _ _ _ fun e he => by
      subst e; refine ⟨rfl, ?_⟩
      rw [avlDictCharge_delete, hi_e.2.2 v]
      exact Nat.mul_le_mul_left 2 (logBound_mono (card_auxBlock_le F v))
  have hs5 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (e₀.1, (D1, B1)))
      (dcAux (.cut ⟨ℓ, u⟩)) (fun _ e => e = (W0, (D1, B1)))
      (fun _ => logBound F.totalLabels) :=
    dcAux_costHoare _ _ _ _ fun e he => by
      subst e
      have hm : (⟨ℓ, u⟩ : AuxNode V) ∈ e₀.1.forest.verts := by
        rw [hi_e.1]; change _ ∈ (auxForest F).verts; rw [auxForest_verts]; exact hmem
      exact ⟨hm, rfl, by rw [dwfCharge_eq_logBound, hcard_F]⟩
  have hs6 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (W0, (D1, B1)))
      (doOpt p₁Val fun a₁ => dcAux (.cut a₁)) (fun _ e => e = (W1, (D1, B1)))
      (fun _ => logBound F.totalLabels) := by
    dsimp only [W1, dcCutOpt]
    cases hp1 : p₁Val with
    | none =>
      rw [doOpt_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some a₁ =>
      rw [doOpt_some]
      exact dcAux_costHoare _ _ _ _ fun e he => by
        subst e
        have hm : a₁ ∈ W0.forest.verts := by
          rw [hW0_v]
          have h1 := hp₁_mem' a₁ hp1; rw [hupd.1, Finset.mem_erase] at h1; exact h1.2
        exact ⟨hm, rfl, by rw [dwfCharge_eq_logBound, hW0_v, auxNodes_card]⟩
  have hs7 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (W1, (D1, B1)))
      (doOpt p₂Val fun a₂ => dcAux (.cut a₂)) (fun _ e => e = (W2, (D1, B1)))
      (fun _ => logBound F.totalLabels) := by
    dsimp only [W2, dcCutOpt]
    cases hp2 : p₂Val with
    | none =>
      rw [doOpt_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some a₂ =>
      rw [doOpt_some]
      exact dcAux_costHoare _ _ _ _ fun e he => by
        subst e
        have hm : a₂ ∈ W1.forest.verts := by
          rw [hW1_v]
          have h2 := hp₂_mem' a₂ hp2; rw [hupd.1, Finset.mem_erase] at h2; exact h2.2
        exact ⟨hm, rfl, by rw [dwfCharge_eq_logBound, hW1_v, auxNodes_card]⟩
  have hs8 : StateTransitionSpec.CostHoare (dynCopyCharge V) (fun e => e = (W2, (D1, B1)))
      (dcAux (.delSingleton ⟨ℓ, u⟩)) (fun _ e => dynCopySubforestInv F' U e)
      (fun _ => logBound F.totalLabels) :=
    dcAux_costHoare _ _ _ _ fun e he => by
      subst e
      refine ⟨⟨hW2_v ▸ hmem, hW2_root, hW2_leaf⟩, hsubf,
        by rw [dwfCharge_eq_logBound, hW2_v, auxNodes_card]⟩
  refine costHoare_bind_val hs1 (next := fun _ => 21 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs2 (next := fun _ => 19 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs3 (next := fun _ => 17 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs4 (next := fun _ => 15 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs5 (next := fun _ => 14 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs6 (next := fun _ => 13 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs7 (next := fun _ => 12 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hs8 (next := fun _ => 10 * logBound F.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  exact hphase3

/-! #### Instantiations for `addLabel`, `delLabel`, `link`, and `cut` -/

theorem dynCopyAddLabel_spec (S : DynamicTemporalForestState V) {u v : V} {gv : Option V} {ℓ : ℤ}
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hnot : ℓ ∉ S.F.labels u) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv S.F)
      (dynCopyInsertNode u v gv ℓ)
      (fun _ e' => dynCopyInv (S.addLabel u ℓ).F e')
      (fun _ => 27 * logBound (S.totalLabels + 1)) := by
  have hne_none : S.F.forest.parent u ≠ none := by simp [hpu]
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor : (S.addLabel u ℓ).F.forest = S.F.forest :=
    S.addLabel_F_forest_of_ne ℓ hne_none
  have hD' : ∀ x, (S.addLabel u ℓ).F.labels x =
      if x = u then insert ℓ (S.F.labels u) else S.F.labels x :=
    S.addLabel_F_labels_of_ne ℓ hne_none
  have hB' : ∀ x, auxBlock (S.addLabel u ℓ).F x =
      if x = v then insert ⟨ℓ, u⟩ (auxBlock S.F v) else auxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_insert, mem_auxBlock_iff, hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, AuxNode.ext_iff]
      · simp [hau, show a ≠ ⟨ℓ, u⟩ from fun h => hau (congrArg AuxNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_auxBlock_iff, hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hM' : (S.addLabel u ℓ).F.totalLabels = S.F.totalLabels + 1 := by
    rw [TemporalForest.totalLabels_eq, TemporalForest.totalLabels_eq, hfor]
    rw [← Finset.add_sum_erase _ _ hu_v,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu_v]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.addLabel u ℓ).F.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    rw [hsum, hD' u]; simp [Finset.card_insert_of_notMem hnot]; omega
  have hupd_raw := lm_correct_updates (ℓ := ℓ) S.F (S.addLabel u ℓ).F hfor.symm hpu
    (by simp [hD' u])
    (by simp [hD' u, Finset.erase_insert hnot])
    (fun x hx => by simp [hD' x, hx])
  have hnew_mem : (⟨ℓ, u⟩ : AuxNode V) ∈ auxNodes (S.addLabel u ℓ).F :=
    (mem_auxNodes_iff _).mpr ⟨hfor ▸ hu_v, by simp [hD' u]⟩
  exact dynCopyInsertNode_spec S.F (S.addLabel u ℓ).F huv
    (fun h => hnot ((mem_auxNodes_iff S.F).mp h).2)
    (hfor ▸ hpu) (hfor ▸ hgv) hD' hB' (fun x _ => by rw [hfor]) hM'
    ⟨by rw [hupd_raw.1, Finset.insert_erase hnew_mem], hupd_raw.2⟩

theorem dynCopyLink_spec (S : DynamicTemporalForestState V) {u v : V} {gv : Option V} {ℓ : ℤ}
    (hu : u ∈ S.F.forest.verts) (hv : v ∈ S.F.forest.verts)
    (hroot : S.F.forest.parent u = none) (hdiff : S.F.forest.rootOf u ≠ S.F.forest.rootOf v)
    (hgv : S.F.forest.parent v = gv) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv S.F)
      (dynCopyInsertNode u v gv ℓ)
      (fun _ e' => dynCopyInv (S.link u v ℓ).F e')
      (fun _ => 27 * logBound (S.totalLabels + 1)) := by
  have hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v := ⟨hu, hv, hroot, hdiff⟩
  have huv : u ≠ v := fun h => hdiff (by rw [h])
  have hlab0 : S.F.labels u = ∅ := S.F.labels_empty_of_root u hroot
  have hfor : (S.link u v ℓ).F.forest = S.F.forest.link u v hu hv hroot hdiff :=
    S.link_F_forest_of_valid ℓ hcond
  have hD' : ∀ x, (S.link u v ℓ).F.labels x =
      if x = u then insert ℓ (S.F.labels u) else S.F.labels x := fun x => by
    rw [S.link_F_labels_of_valid ℓ hcond x, hlab0]
    by_cases hxu : x = u <;> simp [hxu]
  have hB' : ∀ x, auxBlock (S.link u v ℓ).F x =
      if x = v then insert ⟨ℓ, u⟩ (auxBlock S.F v) else auxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_insert, mem_auxBlock_iff, hfor, RootedForest.parent_link,
        hD', hlab0]
      by_cases hau : a.vertex = u
      · subst hau; simp [hroot, AuxNode.ext_iff]
      · simp [hau, show a ≠ ⟨ℓ, u⟩ from fun h => hau (congrArg AuxNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_auxBlock_iff, hfor, RootedForest.parent_link, hD', hlab0]
      by_cases hau : a.vertex = u
      · subst hau; simp [hroot, Ne.symm hxv]
      · simp [hau]
  have hM' : (S.link u v ℓ).F.totalLabels = S.F.totalLabels + 1 := by
    rw [TemporalForest.totalLabels_eq, TemporalForest.totalLabels_eq, hfor,
      RootedForest.verts_link]
    rw [← Finset.add_sum_erase _ _ hu,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.link u v ℓ).F.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    rw [hsum, hD' u]; simp [hlab0]; omega
  have hupd := auxSigma_link_eq (ℓ := ℓ) S.F (S.link u v ℓ).F hu hv hroot hdiff hfor
    (by simp [hD' u, hlab0]) (fun x hx => by simp [hD' x, hx])
  exact dynCopyInsertNode_spec S.F (S.link u v ℓ).F huv
    (fun h => by have := ((mem_auxNodes_iff S.F).mp h).2; rw [hlab0] at this; simp at this)
    (by rw [hfor, RootedForest.parent_link]; simp)
    (by rw [hfor, RootedForest.parent_link]; simp [huv.symm, hgv])
    hD' hB' (fun x hx => by rw [hfor, RootedForest.parent_link]; simp [hx]) hM' hupd

theorem dynCopyDelLabel_spec (S : DynamicTemporalForestState V) {u v : V} {gv : Option V} {ℓ : ℤ}
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hmem : ℓ ∈ S.F.labels u) (hne : ((S.F.labels u).erase ℓ).Nonempty) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv S.F)
      (dynCopyRemoveNode u v (some v) gv ℓ)
      (fun _ e' => dynCopyInv (S.delLabel u ℓ).F e')
      (fun _ => 23 * logBound S.totalLabels) := by
  have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase ℓ).Nonempty :=
    ⟨by simp [hpu], hne⟩
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor : (S.delLabel u ℓ).F.forest = S.F.forest :=
    S.delLabel_F_forest_of_valid hcond
  have hD' : ∀ x, (S.delLabel u ℓ).F.labels x =
      if x = u then (S.F.labels u).erase ℓ else S.F.labels x :=
    S.delLabel_F_labels_of_valid hcond
  have hB' : ∀ x, auxBlock (S.delLabel u ℓ).F x =
      if x = v then (auxBlock S.F v).erase ⟨ℓ, u⟩ else auxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_erase, mem_auxBlock_iff, hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, AuxNode.ext_iff]
      · simp [hau, show a ≠ ⟨ℓ, u⟩ from fun h => hau (congrArg AuxNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_auxBlock_iff, hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hM' : (S.delLabel u ℓ).F.totalLabels + 1 = S.F.totalLabels := by
    rw [TemporalForest.totalLabels_eq, TemporalForest.totalLabels_eq, hfor]
    rw [← Finset.add_sum_erase _ _ hu_v,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu_v]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.delLabel u ℓ).F.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    have hcard := Finset.card_erase_add_one hmem
    rw [hsum, hD' u]; simp; omega
  have hupd := lm_correct_updates (ℓ := ℓ) (S.delLabel u ℓ).F S.F hfor (hfor ▸ hpu) hmem
    (by simp [hD' u]) (fun x hx => by simp [hD' x, hx])
  exact dynCopyRemoveNode_spec S.F (S.delLabel u ℓ).F huv
    ((mem_auxNodes_iff S.F).mpr ⟨hu_v, hmem⟩) hpu (hfor ▸ hpu) (hfor ▸ hgv)
    hD' hB' (fun x _ => by rw [hfor]) hM' hupd

theorem dynCopyCut_spec (S : DynamicTemporalForestState V) {u v : V} {gv : Option V} {ℓ : ℤ}
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hlab : S.F.labels u = {ℓ}) :
    StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv S.F)
      (dynCopyCut u v gv)
      (fun _ e' => dynCopyInv (S.cut u).F e')
      (fun _ => 25 * logBound S.totalLabels) := by
  unfold dynCopyCut
  have hne : S.F.forest.parent u ≠ none := by simp [hpu]
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor : (S.cut u).F.forest = S.F.forest.cut u :=
    S.cut_F_forest_of_ne hne
  have hD' : ∀ x, (S.cut u).F.labels x =
      if x = u then (S.F.labels u).erase ℓ else S.F.labels x := fun x => by
    rw [S.cut_F_labels_of_ne hne x, hlab]
    by_cases hxu : x = u <;> simp [hxu]
  have hB' : ∀ x, auxBlock (S.cut u).F x =
      if x = v then (auxBlock S.F v).erase ⟨ℓ, u⟩ else auxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_erase, mem_auxBlock_iff, hfor, RootedForest.parent_cut,
        hD', hlab]
      by_cases hau : a.vertex = u
      · subst hau
        simp only [↓reduceIte, reduceCtorEq, Finset.erase_singleton, Finset.notMem_empty,
          and_self, ne_eq, false_iff, not_and, hlab, Finset.mem_singleton, AuxNode.ext_iff,
          and_true]
        intro h _; exact h
      · simp [hau, show a ≠ ⟨ℓ, u⟩ from fun h => hau (congrArg AuxNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_auxBlock_iff, hfor, RootedForest.parent_cut, hD', hlab]
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hM' : (S.cut u).F.totalLabels + 1 = S.F.totalLabels := by
    rw [TemporalForest.totalLabels_eq, TemporalForest.totalLabels_eq, hfor,
      RootedForest.verts_cut]
    rw [← Finset.add_sum_erase _ _ hu_v,
      ← Finset.add_sum_erase _ (fun y => (S.F.labels y).card) hu_v]
    have hsum : (S.F.forest.verts.erase u).sum (fun y => ((S.cut u).F.labels y).card) =
        (S.F.forest.verts.erase u).sum (fun y => (S.F.labels y).card) :=
      Finset.sum_congr rfl fun y hy => by simp [hD' y, (Finset.mem_erase.mp hy).1]
    rw [hsum, hD' u]; simp [hlab]; omega
  have hupd := auxSigma_cut_eq S.F (S.cut u).F hpu hlab hfor
    (by simp [hD' u, hlab]) (fun x hx => by simp [hD' x, hx])
  have hrem := dynCopyRemoveNode_spec S.F (S.cut u).F (gp_u := none) (gv := gv) huv
    ((mem_auxNodes_iff S.F).mpr ⟨hu_v, by rw [hlab]; simp⟩) hpu
    (by rw [hfor, RootedForest.parent_cut]; simp)
    (by rw [hfor, RootedForest.parent_cut]; simp [huv.symm, hgv])
    hD' hB' (fun x hx => by rw [hfor, RootedForest.parent_cut]; simp [hx]) hM' hupd
  have hmin : StateTransitionSpec.CostHoare (dynCopyCharge V)
      (dynCopyInv S.F)
      (dcDictD (.minSuffix u (fun _ => true)))
      (fun r e => r = some ℓ ∧ dynCopyInv S.F e)
      (fun _ => 2 * logBound S.totalLabels) :=
    dcDictD_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_minSuffix]
        rw [avlMinSuffix_eq_min _ (fun _ _ _ _ => rfl) (e.2.1.valid u).ordered]
        have hfilt : (e.2.1.trees u).elements.filter (fun _ => true = true) = {ℓ} := by
          have := hi_e.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
          simpa [hlab] using this
        rw [hfilt]; simp
      · rw [avlDictCharge_minSuffix, hi_e.2.1 u]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_labels_le S.F u))
  refine costHoare_bind_val hmin (next := fun _ => 23 * logBound S.totalLabels) ?_
    (fun _ _ _ _ => by omega)
  rw [doOpt_some]
  exact hrem

end DynamicUpdates

end Papers.arxiv_2409_18750
