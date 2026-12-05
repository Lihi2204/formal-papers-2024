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

public import Papers.arxiv_2409_18750.StaticPathState

/-!
# Single-Copy Static Temporal Path Label Updates

This module implements and verifies single-copy label insertion (`pathCopyAddLabel`) and label
deletion (`pathCopyDelLabel`) for Theorem 1 (`\label{thm:static_path}`, `main.tex:276-286`) using
the 3-phase cycle-free auxiliary-forest update protocol.

## Main definitions

* `pathCopyAddLabel`, `pathCopyDelLabel`: 3-phase single-copy label update clients.

## Main results

* `pathCopyAddLabel_spec`: `O(log M)` correctness and charge bound for single-copy label insertion.
* `pathCopyDelLabel_spec`: `O(log M)` correctness and charge bound for single-copy label deletion.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-- Compute the predecessor node `p₁ = pred(ℓ, ℬ_i)` on edge `i - 1` (if `0 < i`). -/
private noncomputable def pcQueryP1 {n : ℕ} (i : Fin n) (ℓ : ℤ) :
    (pathCopyLowerSpec n).Client (Option (AuxNode (Fin n))) :=
  if h0 : 0 < i.val then do
    let prev : Fin n := ⟨i.val - 1, by omega⟩
    let m ← pcDict (.maxPrefix prev (fun z => decide (z ≤ ℓ)))
    pure (m.map (fun z => (⟨z, prev⟩ : AuxNode (Fin n))))
  else pure none

/-- Compute the strict predecessor node `p₂ = prev(⟨ℓ, i⟩, ℬ_{i+1})` on edge `i`. -/
private noncomputable def pcQueryP2 {n : ℕ} (i : Fin n) (ℓ : ℤ) :
    (pathCopyLowerSpec n).Client (Option (AuxNode (Fin n))) := do
  let m ← pcDict (.maxPrefix i (fun z => decide (z < ℓ)))
  pure (m.map (fun z => (⟨z, i⟩ : AuxNode (Fin n))))

/-- Single-copy label addition `addLabel i ℓ` (`i + 1 < n`, `ℓ ∉ labels i`, `main.tex:276-280`)
using the 3-phase cycle-free protocol (cut affected → update dict & add node → link affected). -/
noncomputable def pathCopyAddLabel {n : ℕ} (i : Fin n) (ℓ : ℤ) :
    (pathCopyLowerSpec n).Client Unit := do
  let p₁ ← pcQueryP1 i ℓ
  let p₂ ← pcQueryP2 i ℓ
  doOpt p₁ (fun a₁ => pcAux (.cut a₁))
  doOpt p₂ (fun a₂ => pcAux (.cut a₂))
  pcDict (.insert i ℓ)
  pcAux (.addSingleton ⟨ℓ, i⟩)
  pathCopyLinkFromDict ⟨ℓ, i⟩
  doOpt p₁ pathCopyLinkFromDict
  doOpt p₂ pathCopyLinkFromDict

/-- Single-copy label deletion `delLabel i ℓ` (`ℓ ∈ labels i`, `main.tex:282-285`)
using the 3-phase cycle-free protocol. -/
noncomputable def pathCopyDelLabel {n : ℕ} (i : Fin n) (ℓ : ℤ) :
    (pathCopyLowerSpec n).Client Unit := do
  let p₁ ← pcQueryP1 i ℓ
  let p₂ ← pcQueryP2 i ℓ
  pcAux (.cut ⟨ℓ, i⟩)
  doOpt p₁ (fun a₁ => pcAux (.cut a₁))
  doOpt p₂ (fun a₂ => pcAux (.cut a₂))
  pcAux (.delSingleton ⟨ℓ, i⟩)
  pcDict (.delete i ℓ)
  doOpt p₁ pathCopyLinkFromDict
  doOpt p₂ pathCopyLinkFromDict

/-! ### Compositional `CostHoare` Helpers for Single-Copy Clients -/

private def cutOpt {K : Type} [DecidableEq K] (W : WeightedRootedForest K) :
    Option K → WeightedRootedForest K
  | none => W
  | some a => W.cut a

private theorem pcCutOpt_costHoare {n : ℕ} (W : WeightedRootedForest (AuxNode (Fin n)))
    (D : AVLDictFamilyState (Fin n) ℤ) (opt : Option (AuxNode (Fin n)))
    (hmem : ∀ a, opt = some a → a ∈ W.forest.verts) :
    (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W, D))
      (doOpt opt (fun a => pcAux (.cut a)))
      (fun _ e => e = (cutOpt W opt, D))
      (fun _ => logBound W.forest.verts.card) := by
  unfold cutOpt
  cases opt with
  | none =>
    rw [doOpt_none]
    exact (StateTransitionSpec.CostHoare.pure () (fun _ h => h)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
  | some a =>
    rw [doOpt_some]
    refine (pcAux_costHoare (.cut a) (pre := (· = (W, D)))
      (post := fun _ e => e = (W.cut a, D)) fun e he => by
        subst e; exact ⟨hmem a rfl, rfl⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by subst e; exact le_rfl

private theorem avlMaxPrefix_le_eq {n : ℕ} (P : TemporalPathState n)
    (e : (pathCopyLowerSpec n).State) (k : Fin n) (z : ℤ) (hk : e.2.setAt k = P.labels k) :
    avlMaxPrefix (fun x => decide (x ≤ z)) (e.2.trees k) = finsetPred (P.labels k) z := by
  rw [avlMaxPrefix_eq_max _ (fun x y hxy hy => by simp at hy ⊢; omega) (e.2.valid k).ordered]
  have hfilt : (e.2.trees k).elements.filter (fun x => decide (x ≤ z) = true) =
      (P.labels k).filter (fun x => x ≤ z) := by
    rw [AVLDictFamilyState.setAt_eq_elements] at hk; rw [hk]; ext x; simp
  rw [hfilt]
  cases hm : ((P.labels k).filter (fun x => x ≤ z)).max with
  | bot =>
    rw [WithBot.recBotCoe_bot]; symm; rw [finsetPred_eq_none_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
    intro x hx; exact lt_of_not_ge (hm hx)
  | coe m =>
    rw [WithBot.recBotCoe_coe]; symm
    have hmem := Finset.mem_of_max hm; rw [Finset.mem_filter] at hmem
    exact finsetPred_eq_some_iff.mpr
      ⟨hmem.1, hmem.2, fun x hx hxz => Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hx, hxz⟩) hm⟩

private theorem avlMaxPrefix_lt_eq {n : ℕ} (P : TemporalPathState n)
    (e : (pathCopyLowerSpec n).State) (k : Fin n) (z : ℤ) (hk : e.2.setAt k = P.labels k) :
    avlMaxPrefix (fun x => decide (x < z)) (e.2.trees k) = finsetStrictPred (P.labels k) z := by
  rw [avlMaxPrefix_eq_max _ (fun x y hxy hy => by simp at hy ⊢; omega) (e.2.valid k).ordered]
  have hfilt : (e.2.trees k).elements.filter (fun x => decide (x < z) = true) =
      (P.labels k).filter (fun x => x < z) := by
    rw [AVLDictFamilyState.setAt_eq_elements] at hk; rw [hk]; ext x; simp
  rw [hfilt]
  cases hm : ((P.labels k).filter (fun x => x < z)).max with
  | bot =>
    rw [WithBot.recBotCoe_bot]; symm; rw [finsetStrictPred_eq_none_iff]
    rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
    intro x hx; exact not_lt.mp (hm hx)
  | coe m =>
    rw [WithBot.recBotCoe_coe]; symm
    have hmem := Finset.mem_of_max hm; rw [Finset.mem_filter] at hmem
    exact finsetStrictPred_eq_some_iff.mpr
      ⟨hmem.1, hmem.2, fun x hx hxz => Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hx, hxz⟩) hm⟩

private theorem computeP1_costHoare {n : ℕ} (P : TemporalPathState n) (i : Fin n) (ℓ : ℤ)
    (e₀ : (pathCopyLowerSpec n).State) (hi_e : pathCopyInv n P e₀) :
    (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = e₀) (pcQueryP1 i ℓ)
      (fun p₁ e => p₁ = blockPredAtTime P.toForwardForest i ℓ ∧ e = e₀)
      (fun _ => 2 * logBound P.totalLabels) := by
  unfold pcQueryP1
  rw [blockPredAtTime_path P i ℓ]
  by_cases h0 : 0 < i.val
  · simp only [h0, ↓reduceDIte]
    let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hcall := pcDict_costHoare (.maxPrefix prev (fun z => decide (z ≤ ℓ)))
      (pre := (· = e₀))
      (post := fun m e => m = finsetPred (P.labels prev) ℓ ∧ e = e₀)
      fun e he => by
        subst e
        refine ⟨?_, rfl⟩
        change avlMaxPrefix (fun z => decide (z ≤ ℓ)) (e₀.2.trees prev) = _
        exact avlMaxPrefix_le_eq P e₀ prev ℓ (hi_e.2 prev)
    refine (StateTransitionSpec.CostHoare.bind
      (budget := fun (e : (pathCopyLowerSpec n).State) =>
        avlDictCharge e.2 (.maxPrefix prev (fun z => decide (z ≤ ℓ)))) hcall
      (fun m => StateTransitionSpec.CostHoare.pure _ fun e ⟨hm, he⟩ => ⟨by rw [hm], he⟩)
      (fun _ _ _ _ _ => by simp)).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e
        change 2 * logBound (e₀.2.setAt prev).card ≤ 2 * logBound P.totalLabels
        have hle := logBound_mono (hi_e.2 prev ▸ P.card_le_totalLabels prev)
        omega
  · simp only [h0, ↓reduceDIte]
    exact (StateTransitionSpec.CostHoare.pure none fun _ he => ⟨rfl, he⟩).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)

private theorem computeP2_costHoare {n : ℕ} (P : TemporalPathState n) {i : Fin n}
    (hi : i.val + 1 < n) (ℓ : ℤ) (e₀ : (pathCopyLowerSpec n).State) (hi_e : pathCopyInv n P e₀) :
    (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = e₀) (pcQueryP2 i ℓ)
      (fun p₂ e =>
        p₂ = finsetStrictPred (auxBlock P.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩ ∧ e = e₀)
      (fun _ => 2 * logBound P.totalLabels) := by
  unfold pcQueryP2
  rw [finsetStrictPred_path_block P hi ℓ]
  have hcall := pcDict_costHoare (.maxPrefix i (fun z => decide (z < ℓ)))
    (pre := (· = e₀))
    (post := fun m e => m = finsetStrictPred (P.labels i) ℓ ∧ e = e₀)
    fun e he => by
      subst e
      refine ⟨?_, rfl⟩
      change avlMaxPrefix (fun z => decide (z < ℓ)) (e₀.2.trees i) = _
      exact avlMaxPrefix_lt_eq P e₀ i ℓ (hi_e.2 i)
  refine (StateTransitionSpec.CostHoare.bind
    (budget := fun (e : (pathCopyLowerSpec n).State) =>
      avlDictCharge e.2 (.maxPrefix i (fun z => decide (z < ℓ)))) hcall
    (fun m => StateTransitionSpec.CostHoare.pure _ fun e ⟨hm, he⟩ => ⟨by rw [hm], he⟩)
    (fun _ _ _ _ _ => by simp)).consequence
    (fun _ h => h) (fun _ _ h => h) fun e he => by
      subst e
      change 2 * logBound (e₀.2.setAt i).card ≤ 2 * logBound P.totalLabels
      have hle := logBound_mono (hi_e.2 i ▸ P.card_le_totalLabels i)
      omega

/-! ### Verification of `pathCopyAddLabel` and `pathCopyDelLabel` -/

/-- Correctness and `O(log M)` charge bound for single-copy `pathCopyAddLabel`
(`main.tex:276-280`). -/
theorem pathCopyAddLabel_spec {n : ℕ} (P : TemporalPathState n) {i : Fin n} (hi : i.val + 1 < n)
    (ℓ : ℤ) (hnot : ℓ ∉ P.labels i) :
    StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathCopyInv n P) (pathCopyAddLabel i ℓ)
      (fun _ e' => pathCopyInv n (P.addLabel i ℓ) e')
      (fun _ => 26 * logBound (P.totalLabels + 1)) := by
  let P' := P.addLabel i ℓ
  have hM' : P'.totalLabels = P.totalLabels + 1 := by
    dsimp only [P']
    rw [TemporalPathState.totalLabels_eq, TemporalPathState.totalLabels_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (Finset.univ.erase i).sum (fun j => ((P.addLabel i ℓ).labels j).card) =
        (Finset.univ.erase i).sum (fun j => (P.labels j).card) :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]; simp [hi, Finset.card_insert_of_notMem hnot]; omega
  have hpi : P.toForwardForest.forest.parent i = some ⟨i.val + 1, hi⟩ := by
    change (TemporalPathState.forwardRootedForest n).parent i = some ⟨i.val + 1, hi⟩
    rw [TemporalPathState.forwardRootedForest_parent]; simp [hi]
  have hupd := lm_correct_updates (ℓ := ℓ) P.toForwardForest P'.toForwardForest rfl hpi
    (by simp [P', hi])
    (by simp [P', hi, Finset.erase_insert hnot])
    (fun w hw => by simp [P', hw])
  let p₁Val : Option (AuxNode (Fin n)) := blockPredAtTime P.toForwardForest i ℓ
  let p₂Val : Option (AuxNode (Fin n)) :=
    finsetStrictPred (auxBlock P.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩
  let U : Finset (AuxNode (Fin n)) := updateAffectedSet P.toForwardForest i ⟨i.val + 1, hi⟩ ℓ
  have hnew_mem : (⟨ℓ, i⟩ : AuxNode (Fin n)) ∈ auxNodes P'.toForwardForest :=
    (mem_auxNodes_iff P'.toForwardForest).mpr ⟨Finset.mem_univ _, by simp [P', hi]⟩
  have hnodes' : auxNodes P'.toForwardForest = insert ⟨ℓ, i⟩ (auxNodes P.toForwardForest) := by
    rw [hupd.1, Finset.insert_erase hnew_mem]
  have hp₁_mem : ∀ a₁, p₁Val = some a₁ → a₁ ∈ auxNodes P.toForwardForest := fun a₁ h => by
    have hb := (blockPredAtTime_eq_some_iff P.toForwardForest).mp h
    exact (mem_auxNodes_iff _).mpr ⟨Finset.mem_univ _, ((mem_auxBlock_iff _).mp hb.1).2⟩
  have hp₂_mem : ∀ a₂, p₂Val = some a₂ → a₂ ∈ auxNodes P.toForwardForest := fun a₂ h => by
    have hb := (finsetStrictPred_eq_some_iff.mp h).1
    exact (mem_auxNodes_iff _).mpr
      ⟨Finset.mem_univ _, ((mem_auxBlock_iff P.toForwardForest).mp hb).2⟩
  have hU_eq : U = insert ⟨ℓ, i⟩ (p₁Val.toFinset ∪ p₂Val.toFinset) :=
    updateAffectedSet_eq P.toForwardForest i ⟨i.val + 1, hi⟩ ℓ
  -- Phase 3: link `⟨ℓ, i⟩`, `p₁Val`, `p₂Val` from `pathSubforestInv n P' U`.
  have hphase3 : StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathSubforestInv n P' U)
      (do
        pathCopyLinkFromDict ⟨ℓ, i⟩
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂Val pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 15 * logBound (P.totalLabels + 1)) := by
    have h1 := pathCopyLinkFromDict_spec P' U ⟨ℓ, i⟩ hnew_mem
      (by rw [hU_eq]; exact Finset.mem_insert_self _ _)
    have h2 : StateTransitionSpec.CostHoare (pathCopyCharge n)
        (pathSubforestInv n P' (U.erase ⟨ℓ, i⟩))
        (doOpt p₁Val pathCopyLinkFromDict)
        (fun _ e' => pathSubforestInv n P' ((U.erase ⟨ℓ, i⟩).erase (p₁Val.getD ⟨ℓ, i⟩)) e')
        (fun _ => 5 * logBound P'.totalLabels) := by
      cases hp1 : p₁Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        simp [h]
      | some a₁ =>
        rw [doOpt_some]
        have ha₁_ne : a₁ ≠ ⟨ℓ, i⟩ := fun heq => by
          have hmem := hp₁_mem a₁ hp1
          rw [heq, mem_auxNodes_iff] at hmem; exact hnot hmem.2
        have ha₁_in : a₁ ∈ U.erase ⟨ℓ, i⟩ := by
          rw [Finset.mem_erase, hU_eq, hp1]; simp [ha₁_ne]
        simpa using pathCopyLinkFromDict_spec P' (U.erase ⟨ℓ, i⟩) a₁
          (hnodes' ▸ Finset.mem_insert_of_mem (hp₁_mem a₁ hp1)) ha₁_in
    let U₂ := (U.erase ⟨ℓ, i⟩).erase (p₁Val.getD ⟨ℓ, i⟩)
    have h3 : StateTransitionSpec.CostHoare (pathCopyCharge n)
        (pathSubforestInv n P' U₂)
        (doOpt p₂Val pathCopyLinkFromDict)
        (fun _ e' => pathCopyInv n P' e')
        (fun _ => 5 * logBound P'.totalLabels) := by
      cases hp2 : p₂Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        apply pathSubforestInv_empty
        have hU2_empty : U₂ = ∅ := by
          ext x
          dsimp only [U₂]; rw [hU_eq, hp2]
          cases hp1 : p₁Val <;> simp; tauto
        rwa [← hU2_empty]
      | some a₂ =>
        rw [doOpt_some]
        have ha₂_ne : a₂ ≠ ⟨ℓ, i⟩ := fun heq => by
          have hmem := hp₂_mem a₂ hp2
          rw [heq, mem_auxNodes_iff] at hmem; exact hnot hmem.2
        have ha₂_in : a₂ ∈ U₂ := by
          simp only [U₂, Finset.mem_erase, hU_eq, hp2, Finset.mem_insert, Finset.mem_union,
            Option.mem_toFinset, Option.mem_def, or_true, and_true]
          refine ⟨?_, ha₂_ne⟩
          cases hp1 : p₁Val with
          | none => exact ha₂_ne
          | some a₁ =>
            intro heq; subst heq
            have h1 := ((mem_auxBlock_iff P.toForwardForest).mp
              ((blockPredAtTime_eq_some_iff P.toForwardForest).mp hp1).1).1
            have h2 := ((mem_auxBlock_iff P.toForwardForest).mp
              (finsetStrictPred_eq_some_iff.mp hp2).1).1
            rw [h1] at h2
            have := congrArg Fin.val (Option.some.inj h2)
            dsimp only at this; omega
        refine (pathCopyLinkFromDict_spec P' U₂ a₂
            (hnodes' ▸ Finset.mem_insert_of_mem (hp₂_mem a₂ hp2)) ha₂_in).consequence
            (fun _ h => h) (fun _ e' h => ?_) (fun _ _ => le_rfl)
        apply pathSubforestInv_empty
        have hemp : U₂.erase a₂ = ∅ := by
          ext x; simp only [U₂, Finset.mem_erase, hU_eq, hp2, Finset.notMem_empty, iff_false]
          cases hp1 : p₁Val <;> simp <;> tauto
        rwa [← hemp]
    have h23 := h2.bind (fun _ => h3) (fun _ _ _ _ _ => le_rfl)
    refine (h1.bind (fun _ => h23) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hM']; omega)
  -- Pointwise compositional verification of all 9 steps via `CostHoare.bind`.
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  have hcard_F : e₀.1.forest.verts.card = P.totalLabels := by
    rw [hi_e.1]; change (auxForest P.toForwardForest).verts.card = P.totalLabels
    rw [auxForest_verts, auxNodes_card, P.toForwardForest_totalLabels]
  let W1 := cutOpt e₀.1 p₁Val
  let W2 := cutOpt W1 p₂Val
  let W3 := W2.addSingleton ⟨ℓ, i⟩
  have hW1_v : W1.forest.verts = auxNodes P.toForwardForest := by
    dsimp only [W1, cutOpt]
    cases p₁Val with
    | none => rw [hi_e.1]; change (auxForest _).verts = _; exact auxForest_verts _
    | some a₁ =>
      rw [e₀.1.cut_verts, hi_e.1]; change (auxForest _).verts = _; exact auxForest_verts _
  have hW2_v : W2.forest.verts = auxNodes P.toForwardForest := by
    dsimp only [W2, cutOpt]; cases p₂Val <;> simp [hW1_v]
  have hnot_in_W2 : (⟨ℓ, i⟩ : AuxNode (Fin n)) ∉ W2.forest.verts := by
    rw [hW2_v, mem_auxNodes_iff]; rintro ⟨_, h⟩; exact hnot h
  have hW3_sub : pathSubforestInv n P' U (W3, e₀.2.insertKey i ℓ) := by
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun k => ?_⟩
    · dsimp only [W3]; rw [W2.addSingleton_verts, hW2_v, hnodes']
    · rw [hU_eq, Finset.mem_insert, Finset.mem_union] at hx
      dsimp only [W3]; rw [W2.addSingleton_parent]
      rcases hx with rfl | hx1 | hx2
      · exact W2.forest.parent_of_notMem _ hnot_in_W2
      · cases hp1 : p₁Val with
        | none => simp [hp1] at hx1
        | some a₁ =>
          rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hx1; subst hx1
          dsimp only [W2, W1, cutOpt]; rw [hp1]; cases p₂Val <;> simp
      · cases hp2 : p₂Val with
        | none => simp [hp2] at hx2
        | some a₂ =>
          rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hx2; subst hx2
          dsimp only [W2, cutOpt]; rw [hp2]; simp
    · have hx_ne : x ≠ ⟨ℓ, i⟩ := fun h => hx (by rw [hU_eq]; exact h ▸ Finset.mem_insert_self _ _)
      have hx_ne1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 heq =>
        hx (by rw [hU_eq, hp1]; simp [heq])
      have hx_ne2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 heq =>
        hx (by rw [hU_eq, hp2]; simp [heq])
      have hpar_eq : W3.forest.parent x = e₀.1.forest.parent x := by
        dsimp only [W3]; rw [W2.addSingleton_parent]; dsimp only [W2, W1, cutOpt]
        cases hp2 : p₂Val with
        | none =>
          cases hp1 : p₁Val with
          | none => rfl
          | some a₁ => simp [hx_ne1 a₁ hp1]
        | some a₂ =>
          simp only [WeightedRootedForest.cut_parent, hx_ne2 a₂ hp2, ↓reduceIte]
          cases hp1 : p₁Val with
          | none => rfl
          | some a₁ => simp [hx_ne1 a₁ hp1]
      have hwt_eq : W3.weight x = e₀.1.weight x := by
        dsimp only [W3]; rw [W2.addSingleton_weight]; dsimp only [W2, W1, cutOpt]
        cases hp2 : p₂Val with
        | none =>
          cases hp1 : p₁Val with
          | none => rfl
          | some a₁ => simp [hx_ne1 a₁ hp1]
        | some a₂ =>
          simp only [WeightedRootedForest.cut_weight, hx_ne2 a₂ hp2, ↓reduceIte]
          cases hp1 : p₁Val with
          | none => rfl
          | some a₁ => simp [hx_ne1 a₁ hp1]
      have hsig_same : auxSigma P.toForwardForest x = auxSigma P'.toForwardForest x := by
        by_cases hxF : x ∈ auxNodes P.toForwardForest
        · exact hupd.2 x hxF hx
        · have hxF' : x ∉ auxNodes P'.toForwardForest := by
            rw [hnodes', Finset.mem_insert]; exact not_or.mpr ⟨hx_ne, hxF⟩
          rw [auxSigma_of_notMem _ hxF, auxSigma_of_notMem _ hxF']
      rw [hpar_eq, hwt_eq, hi_e.1]
      refine ⟨by change (auxForest _).parent x = _; rw [auxForest_parent, hsig_same], ?_⟩
      rw [WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
        hsig_same]
      cases auxSigma P'.toForwardForest x with
      | none => rfl
      | some y => dsimp only; rw [auxEdgeWeight_eq, auxEdgeWeight_eq]; rfl
    · rw [e₀.2.insertKey_setAt, hi_e.2 k]
      by_cases hki : k = i <;> simp [P', hki, hi, hi_e.2 i]
  have hlog_mono : logBound P.totalLabels ≤ logBound (P.totalLabels + 1) :=
    logBound_mono (Nat.le_succ P.totalLabels)
  have hW1_card : W1.forest.verts.card = P.totalLabels := by
    rw [hW1_v, auxNodes_card, P.toForwardForest_totalLabels]
  have hW2_card : W2.forest.verts.card = P.totalLabels := by
    rw [hW2_v, auxNodes_card, P.toForwardForest_totalLabels]
  have hstep_add : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W2, e₀.2.insertKey i ℓ)) (pcAux (.addSingleton ⟨ℓ, i⟩))
      (fun _ e => pathSubforestInv n P' U e) (fun _ => logBound P.totalLabels) :=
    (pcAux_costHoare (.addSingleton ⟨ℓ, i⟩) fun e he => by
      subst e; exact ⟨hnot_in_W2, hW3_sub⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e; change logBound W2.forest.verts.card ≤ _; rw [hW2_card]
  have hstep_ins : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W2, e₀.2)) (pcDict (.insert i ℓ))
      (fun _ e => e = (W2, e₀.2.insertKey i ℓ)) (fun _ => 2 * logBound P.totalLabels) :=
    (pcDict_costHoare (.insert i ℓ) fun e he => by subst e; rfl).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e
        change 2 * logBound (e₀.2.setAt i).card ≤ 2 * logBound P.totalLabels
        have := logBound_mono (hi_e.2 i ▸ P.card_le_totalLabels i); omega
  have hstep_c2 : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W1, e₀.2)) (doOpt p₂Val (fun a₂ => pcAux (.cut a₂)))
      (fun _ e => e = (W2, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcCutOpt_costHoare W1 e₀.2 p₂Val (fun a₂ h => hW1_v ▸ hp₂_mem a₂ h)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hW1_card])
  have hstep_c1 : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = e₀) (doOpt p₁Val (fun a₁ => pcAux (.cut a₁)))
      (fun _ e => e = (W1, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcCutOpt_costHoare e₀.1 e₀.2 p₁Val (fun a₁ h => by
      rw [hi_e.1]; change a₁ ∈ (auxForest _).verts
      rw [auxForest_verts]; exact hp₁_mem a₁ h)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hcard_F])
  have htail : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (do
        doOpt p₁Val (fun a₁ => pcAux (.cut a₁))
        doOpt p₂Val (fun a₂ => pcAux (.cut a₂))
        pcDict (.insert i ℓ)
        pcAux (.addSingleton ⟨ℓ, i⟩)
        pathCopyLinkFromDict ⟨ℓ, i⟩
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂Val pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 20 * logBound (P.totalLabels + 1)) := by
    have h67 := hstep_add.bind (fun _ => hphase3) (fun _ _ _ _ _ => le_rfl)
    have h57 := hstep_ins.bind (fun _ => h67) (fun _ _ _ _ _ => le_rfl)
    have h47 := hstep_c2.bind (fun _ => h57) (fun _ _ _ _ _ => le_rfl)
    exact (hstep_c1.bind (fun _ => h47) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  unfold pathCopyAddLabel
  have h2tail : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (do
        let p₂ ← pcQueryP2 i ℓ
        doOpt p₁Val (fun a₁ => pcAux (.cut a₁))
        doOpt p₂ (fun a₂ => pcAux (.cut a₂))
        pcDict (.insert i ℓ)
        pcAux (.addSingleton ⟨ℓ, i⟩)
        pathCopyLinkFromDict ⟨ℓ, i⟩
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂ pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 22 * logBound (P.totalLabels + 1)) :=
    costHoare_bind_val (computeP2_costHoare P hi ℓ e₀ hi_e) htail
      (fun _ _ _ _ => by omega)
  exact costHoare_bind_val (computeP1_costHoare P i ℓ e₀ hi_e) h2tail
    (fun _ _ _ _ => by omega)

/-- Correctness and `O(log M)` charge bound for single-copy `pathCopyDelLabel`
(`main.tex:282-285`). -/
theorem pathCopyDelLabel_spec {n : ℕ} (P : TemporalPathState n) {i : Fin n} (hi : i.val + 1 < n)
    (ℓ : ℤ) (hmem : ℓ ∈ P.labels i) :
    StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathCopyInv n P) (pathCopyDelLabel i ℓ)
      (fun _ e' => pathCopyInv n (P.delLabel i ℓ) e')
      (fun _ => 22 * logBound P.totalLabels) := by
  let P' := P.delLabel i ℓ
  have hM' : P'.totalLabels + 1 = P.totalLabels := by
    dsimp only [P']
    rw [TemporalPathState.totalLabels_eq, TemporalPathState.totalLabels_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (Finset.univ.erase i).sum (fun j => ((P.delLabel i ℓ).labels j).card) =
        (Finset.univ.erase i).sum (fun j => (P.labels j).card) :=
      Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]; simp [Finset.card_erase_of_mem hmem]
    have hpos : 0 < (P.labels i).card := Finset.card_pos.mpr ⟨ℓ, hmem⟩
    omega
  have hpi : P'.toForwardForest.forest.parent i = some ⟨i.val + 1, hi⟩ := by
    change (TemporalPathState.forwardRootedForest n).parent i = some ⟨i.val + 1, hi⟩
    rw [TemporalPathState.forwardRootedForest_parent]; simp [hi]
  have hupd := lm_correct_updates P'.toForwardForest P.toForwardForest rfl hpi
    (by change ℓ ∈ P.labels i; exact hmem)
    (by simp [P'])
    (fun w hw => by simp [P', hw])
  let p₁Val : Option (AuxNode (Fin n)) := blockPredAtTime P'.toForwardForest i ℓ
  let p₂Val : Option (AuxNode (Fin n)) :=
    finsetStrictPred (auxBlock P'.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩
  have hp₁_same : blockPredAtTime P.toForwardForest i ℓ = p₁Val := by
    unfold p₁Val
    rw [blockPredAtTime_path P i ℓ, blockPredAtTime_path P' i ℓ]
    by_cases h0 : 0 < i.val
    · simp only [h0, ↓reduceDIte]
      have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have heq : P'.labels ⟨i.val - 1, by omega⟩ = P.labels ⟨i.val - 1, by omega⟩ := by
        simp [P', hne]
      rw [heq]
    · simp [h0]
  have hp₂_same : finsetStrictPred (auxBlock P.toForwardForest ⟨i.val + 1, hi⟩) ⟨ℓ, i⟩ = p₂Val := by
    unfold p₂Val
    rw [finsetStrictPred_path_block P hi ℓ, finsetStrictPred_path_block P' hi ℓ]
    congr 1
    have hlab' : P'.labels i = (P.labels i).erase ℓ := by simp [P']
    rw [hlab']
    cases h : finsetStrictPred (P.labels i) ℓ with
    | none =>
      symm; rw [finsetStrictPred_eq_none_iff]
      intro z hz; exact finsetStrictPred_eq_none_iff.mp h z (Finset.mem_erase.mp hz).2
    | some m =>
      obtain ⟨hm, hmℓ, hmax⟩ := finsetStrictPred_eq_some_iff.mp h
      symm
      exact finsetStrictPred_eq_some_iff.mpr
        ⟨Finset.mem_erase.mpr ⟨ne_of_lt hmℓ, hm⟩, hmℓ, fun z hz hzℓ =>
          hmax z (Finset.mem_erase.mp hz).2 hzℓ⟩
  let U : Finset (AuxNode (Fin n)) := p₁Val.toFinset ∪ p₂Val.toFinset
  have hU_full : updateAffectedSet P'.toForwardForest i ⟨i.val + 1, hi⟩ ℓ = insert ⟨ℓ, i⟩ U :=
    updateAffectedSet_eq P'.toForwardForest i ⟨i.val + 1, hi⟩ ℓ
  have hp₁_mem' : ∀ a₁, p₁Val = some a₁ → a₁ ∈ auxNodes P'.toForwardForest := fun a₁ h => by
    have hb := (blockPredAtTime_eq_some_iff P'.toForwardForest).mp h
    exact (mem_auxNodes_iff _).mpr ⟨Finset.mem_univ _, ((mem_auxBlock_iff _).mp hb.1).2⟩
  have hp₂_mem' : ∀ a₂, p₂Val = some a₂ → a₂ ∈ auxNodes P'.toForwardForest := fun a₂ h => by
    have hb := (finsetStrictPred_eq_some_iff.mp h).1
    exact (mem_auxNodes_iff _).mpr
      ⟨Finset.mem_univ _, ((mem_auxBlock_iff P'.toForwardForest).mp hb).2⟩
  have hold_mem : (⟨ℓ, i⟩ : AuxNode (Fin n)) ∈ auxNodes P.toForwardForest :=
    (mem_auxNodes_iff _).mpr ⟨Finset.mem_univ _, hmem⟩
  have hphase3 : StateTransitionSpec.CostHoare (pathCopyCharge n)
      (pathSubforestInv n P' U)
      (do
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂Val pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 10 * logBound P.totalLabels) := by
    have h1 : StateTransitionSpec.CostHoare (pathCopyCharge n)
        (pathSubforestInv n P' U)
        (doOpt p₁Val pathCopyLinkFromDict)
        (fun _ e' => pathSubforestInv n P' (p₂Val.toFinset) e')
        (fun _ => 5 * logBound P'.totalLabels) := by
      cases hp1 : p₁Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        have : U = p₂Val.toFinset := by simp [U, hp1]
        rwa [← this]
      | some a₁ =>
        rw [doOpt_some]
        have ha₁_in : a₁ ∈ U := by simp [U, hp1]
        have herase : U.erase a₁ = p₂Val.toFinset := by
          ext x; simp only [U, hp1, Finset.mem_erase, Finset.mem_union, Option.mem_toFinset,
            Option.mem_def, Option.some.injEq]
          constructor
          · rintro ⟨hne, rfl | h2⟩
            · exact (hne rfl).elim
            · exact h2
          · intro h2
            refine ⟨?_, Or.inr h2⟩
            cases hp2 : p₂Val with
            | none => simp [hp2] at h2
            | some a₂ =>
              rw [hp2, Option.some.injEq] at h2; subst h2
              intro heq; subst heq
              have h1 := ((mem_auxBlock_iff P'.toForwardForest).mp
                ((blockPredAtTime_eq_some_iff P'.toForwardForest).mp hp1).1).1
              have h2' := ((mem_auxBlock_iff P'.toForwardForest).mp
                (finsetStrictPred_eq_some_iff.mp hp2).1).1
              rw [h1] at h2'
              have := congrArg Fin.val (Option.some.inj h2'); dsimp only at this; omega
        refine (pathCopyLinkFromDict_spec P' U a₁ (hp₁_mem' a₁ hp1) ha₁_in).consequence
          (fun _ h => h) (fun _ e' h => herase ▸ h) (fun _ _ => le_rfl)
    have h2 : StateTransitionSpec.CostHoare (pathCopyCharge n)
        (pathSubforestInv n P' (p₂Val.toFinset))
        (doOpt p₂Val pathCopyLinkFromDict)
        (fun _ e' => pathCopyInv n P' e')
        (fun _ => 5 * logBound P'.totalLabels) := by
      cases hp2 : p₂Val with
      | none =>
        rw [doOpt_none]
        refine (StateTransitionSpec.CostHoare.pure () fun e h =>
          pathSubforestInv_empty (by simpa [hp2] using h)).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      | some a₂ =>
        rw [doOpt_some]
        refine (pathCopyLinkFromDict_spec P' (some a₂).toFinset a₂ (hp₂_mem' a₂ hp2)
          (by simp)).consequence (fun _ h => h)
          (fun _ e' h => pathSubforestInv_empty (by simpa using h)) (fun _ _ => le_rfl)
    refine (h1.bind (fun _ => h2) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by
        have := logBound_mono (show P'.totalLabels ≤ P.totalLabels by omega); omega)
  refine costHoare_of_pointwise fun e₀ hi_e => ?_
  have hcard_F : e₀.1.forest.verts.card = P.totalLabels := by
    rw [hi_e.1]; change (auxForest P.toForwardForest).verts.card = P.totalLabels
    rw [auxForest_verts, auxNodes_card, P.toForwardForest_totalLabels]
  let W0 := e₀.1.cut ⟨ℓ, i⟩
  let W1 := cutOpt W0 p₁Val
  let W2 := cutOpt W1 p₂Val
  have hW0_v : W0.forest.verts = auxNodes P.toForwardForest := by
    dsimp only [W0]; rw [e₀.1.cut_verts, hi_e.1]
    change (auxForest _).verts = _; exact auxForest_verts _
  have hW1_v : W1.forest.verts = auxNodes P.toForwardForest := by
    dsimp only [W1, cutOpt]; cases p₁Val <;> simp [hW0_v]
  have hW2_v : W2.forest.verts = auxNodes P.toForwardForest := by
    dsimp only [W2, cutOpt]; cases p₂Val <;> simp [hW1_v]
  have hW2_root : W2.forest.parent ⟨ℓ, i⟩ = none := by
    dsimp only [W2, W1, W0, cutOpt]; cases p₂Val <;> cases p₁Val <;> simp
  have hW2_leaf : ∀ y, W2.forest.parent y ≠ some ⟨ℓ, i⟩ := by
    intro y hy
    by_cases hy_eq : y = ⟨ℓ, i⟩
    · subst hy_eq; rw [hW2_root] at hy; cases hy
    · by_cases hyU : y ∈ U
      · rw [Finset.mem_union] at hyU
        rcases hyU with h1 | h2
        · cases hp1 : p₁Val with
          | none => simp [hp1] at h1
          | some a₁ =>
            rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
            dsimp only [W2, W1, cutOpt] at hy; rw [hp1] at hy
            cases hp2 : p₂Val <;> simp [hp2] at hy
        · cases hp2 : p₂Val with
          | none => simp [hp2] at h2
          | some a₂ =>
            rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
            dsimp only [W2, cutOpt] at hy; rw [hp2] at hy; simp at hy
      · have hy_orig : W2.forest.parent y = auxSigma P.toForwardForest y := by
          have hy1 : ∀ a₁, p₁Val = some a₁ → y ≠ a₁ := fun a₁ hp1 heq =>
            hyU (by simp [U, hp1, heq])
          have hy2 : ∀ a₂, p₂Val = some a₂ → y ≠ a₂ := fun a₂ hp2 heq =>
            hyU (by simp [U, hp2, heq])
          dsimp only [W2, W1, W0, cutOpt]
          have hpar_e : e₀.1.forest.parent y = auxSigma P.toForwardForest y := by
            rw [hi_e.1]; change (auxForest _).parent y = _; exact auxForest_parent _ _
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
        have hy_in_P : y ∈ auxNodes P.toForwardForest := by
          by_contra hnot; rw [auxSigma_of_notMem _ hnot] at hy; cases hy
        have hy_in_P' : y ∈ auxNodes P'.toForwardForest := by
          rw [hupd.1, Finset.mem_erase]; exact ⟨hy_eq, hy_in_P⟩
        have hnot_full : y ∉ updateAffectedSet P'.toForwardForest i ⟨i.val + 1, hi⟩ ℓ := by
          rw [hU_full, Finset.mem_insert]; exact not_or.mpr ⟨hy_eq, hyU⟩
        have hsig' : auxSigma P'.toForwardForest y = some ⟨ℓ, i⟩ :=
          (hupd.2 y hy_in_P' hnot_full).trans hy
        have hmem' := auxSigma_mem P'.toForwardForest hsig'
        rw [hupd.1, Finset.mem_erase] at hmem'
        exact hmem'.1 rfl
  have hdel_ok := W2.delSingleton_of_leaf hW2_leaf
  have hW3_sub : pathSubforestInv n P' U (W2.delSingleton ⟨ℓ, i⟩, e₀.2.deleteKey i ℓ) := by
    refine ⟨by rw [hdel_ok.1, hW2_v, hupd.1], fun x hx => ?_, fun x hx => ?_, fun k => ?_⟩
    · rw [hdel_ok.2.1 x]
      split_ifs with hxe
      · rfl
      · rw [Finset.mem_union] at hx
        rcases hx with h1 | h2
        · cases hp1 : p₁Val with
          | none => simp [hp1] at h1
          | some a₁ =>
            rw [hp1, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h1; subst h1
            dsimp only [W2, W1, cutOpt]; rw [hp1]; cases p₂Val <;> simp
        · cases hp2 : p₂Val with
          | none => simp [hp2] at h2
          | some a₂ =>
            rw [hp2, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at h2; subst h2
            dsimp only [W2, cutOpt]; rw [hp2]; simp
    · by_cases hxe : x = ⟨ℓ, i⟩
      · subst hxe
        have hnot' : (⟨ℓ, i⟩ : AuxNode (Fin n)) ∉ auxNodes P'.toForwardForest := by
          rw [hupd.1]; exact Finset.notMem_erase _ _
        have hsig' : auxSigma P'.toForwardForest ⟨ℓ, i⟩ = none := auxSigma_of_notMem _ hnot'
        rw [hdel_ok.2.1, hdel_ok.2.2]
        simp only [↓reduceIte, hsig', true_and]
        simp [hsig']
      · have hx1 : ∀ a₁, p₁Val = some a₁ → x ≠ a₁ := fun a₁ hp1 heq => hx (by simp [U, hp1, heq])
        have hx2 : ∀ a₂, p₂Val = some a₂ → x ≠ a₂ := fun a₂ hp2 heq => hx (by simp [U, hp2, heq])
        have hpar_e : e₀.1.forest.parent x = auxSigma P.toForwardForest x := by
          rw [hi_e.1]; change (auxForest _).parent x = _; exact auxForest_parent _ _
        have hpar : (W2.delSingleton ⟨ℓ, i⟩).forest.parent x = auxSigma P.toForwardForest x := by
          rw [hdel_ok.2.1 x]; simp only [hxe, ↓reduceIte]
          dsimp only [W2, W1, W0, cutOpt]
          cases hp2 : p₂Val with
          | none =>
            cases hp1 : p₁Val with
            | none => simp [hxe, hpar_e]
            | some a₁ => simp [hx1 a₁ hp1, hxe, hpar_e]
          | some a₂ =>
            simp only [WeightedRootedForest.cut_parent, hx2 a₂ hp2, ↓reduceIte]
            cases hp1 : p₁Val with
            | none => simp [hxe, hpar_e]
            | some a₁ => simp [hx1 a₁ hp1, hxe, hpar_e]
        have hwt : (W2.delSingleton ⟨ℓ, i⟩).weight x =
            (WeightedRootedForest.ofAuxForest P.toForwardForest).weight x := by
          rw [hdel_ok.2.2 x]; simp only [hxe, ↓reduceIte]
          dsimp only [W2, W1, W0, cutOpt]
          cases hp2 : p₂Val with
          | none =>
            cases hp1 : p₁Val with
            | none => simp [hxe, hi_e.1]
            | some a₁ => simp [hx1 a₁ hp1, hxe, hi_e.1]
          | some a₂ =>
            simp only [WeightedRootedForest.cut_weight, hx2 a₂ hp2, ↓reduceIte]
            cases hp1 : p₁Val with
            | none => simp [hxe, hi_e.1]
            | some a₁ => simp [hx1 a₁ hp1, hxe, hi_e.1]
        have hsig_same : auxSigma P'.toForwardForest x = auxSigma P.toForwardForest x := by
          by_cases hxF' : x ∈ auxNodes P'.toForwardForest
          · exact hupd.2 x hxF' (by rw [hU_full, Finset.mem_insert]; exact not_or.mpr ⟨hxe, hx⟩)
          · have hxF : x ∉ auxNodes P.toForwardForest := fun h =>
              hxF' (by rw [hupd.1, Finset.mem_erase]; exact ⟨hxe, h⟩)
            rw [auxSigma_of_notMem _ hxF', auxSigma_of_notMem _ hxF]
        refine ⟨hpar.trans hsig_same.symm, ?_⟩
        rw [hwt, WeightedRootedForest.ofAuxForest_weight, WeightedRootedForest.ofAuxForest_weight,
          hsig_same]
        cases auxSigma P.toForwardForest x with
        | none => rfl
        | some y => dsimp only; rw [auxEdgeWeight_eq, auxEdgeWeight_eq]; rfl
    · rw [e₀.2.deleteKey_setAt, hi_e.2 k]
      by_cases hki : k = i <;> simp [P', hki, hi_e.2 i]
  have hold_in_e : (⟨ℓ, i⟩ : AuxNode (Fin n)) ∈ e₀.1.forest.verts := by
    rw [hi_e.1]; change _ ∈ (auxForest _).verts; rw [auxForest_verts]; exact hold_mem
  have hp₁_in : ∀ a₁, p₁Val = some a₁ → a₁ ∈ auxNodes P.toForwardForest := fun a₁ h =>
    Finset.mem_of_mem_erase (hupd.1 ▸ hp₁_mem' a₁ h)
  have hp₂_in : ∀ a₂, p₂Val = some a₂ → a₂ ∈ auxNodes P.toForwardForest := fun a₂ h =>
    Finset.mem_of_mem_erase (hupd.1 ▸ hp₂_mem' a₂ h)
  have hW0_card : W0.forest.verts.card = P.totalLabels := by
    rw [hW0_v, auxNodes_card, P.toForwardForest_totalLabels]
  have hW1_card : W1.forest.verts.card = P.totalLabels := by
    rw [hW1_v, auxNodes_card, P.toForwardForest_totalLabels]
  have hW2_card : W2.forest.verts.card = P.totalLabels := by
    rw [hW2_v, auxNodes_card, P.toForwardForest_totalLabels]
  have hstep_delDict : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W2.delSingleton ⟨ℓ, i⟩, e₀.2)) (pcDict (.delete i ℓ))
      (fun _ e => pathSubforestInv n P' U e) (fun _ => 2 * logBound P.totalLabels) :=
    (pcDict_costHoare (.delete i ℓ) fun e he => by subst e; exact hW3_sub).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e
        change 2 * logBound (e₀.2.setAt i).card ≤ 2 * logBound P.totalLabels
        have := logBound_mono (hi_e.2 i ▸ P.card_le_totalLabels i); omega
  have hstep_delNode : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W2, e₀.2)) (pcAux (.delSingleton ⟨ℓ, i⟩))
      (fun _ e => e = (W2.delSingleton ⟨ℓ, i⟩, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcAux_costHoare (.delSingleton ⟨ℓ, i⟩) fun e he => by
      subst e; exact ⟨⟨hW2_v ▸ hold_mem, hW2_root, hW2_leaf⟩, rfl⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e; change logBound W2.forest.verts.card ≤ _; rw [hW2_card]
  have hstep_c2 : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W1, e₀.2)) (doOpt p₂Val (fun a₂ => pcAux (.cut a₂)))
      (fun _ e => e = (W2, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcCutOpt_costHoare W1 e₀.2 p₂Val (fun a₂ h => hW1_v ▸ hp₂_in a₂ h)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hW1_card])
  have hstep_c1 : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = (W0, e₀.2)) (doOpt p₁Val (fun a₁ => pcAux (.cut a₁)))
      (fun _ e => e = (W1, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcCutOpt_costHoare W0 e₀.2 p₁Val (fun a₁ h => hW0_v ▸ hp₁_in a₁ h)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by rw [hW0_card])
  have hstep_c0 : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n)
      (· = e₀) (pcAux (.cut ⟨ℓ, i⟩))
      (fun _ e => e = (W0, e₀.2)) (fun _ => logBound P.totalLabels) :=
    (pcAux_costHoare (.cut ⟨ℓ, i⟩) fun e he => by subst e; exact ⟨hold_in_e, rfl⟩).consequence
      (fun _ h => h) (fun _ _ h => h) fun e he => by
        subst e; change logBound e₀.1.forest.verts.card ≤ _; rw [hcard_F]
  have htail : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (do
        pcAux (.cut ⟨ℓ, i⟩)
        doOpt p₁Val (fun a₁ => pcAux (.cut a₁))
        doOpt p₂Val (fun a₂ => pcAux (.cut a₂))
        pcAux (.delSingleton ⟨ℓ, i⟩)
        pcDict (.delete i ℓ)
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂Val pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 16 * logBound P.totalLabels) := by
    have h67 := hstep_delDict.bind (fun _ => hphase3) (fun _ _ _ _ _ => le_rfl)
    have h57 := hstep_delNode.bind (fun _ => h67) (fun _ _ _ _ _ => le_rfl)
    have h47 := hstep_c2.bind (fun _ => h57) (fun _ _ _ _ _ => le_rfl)
    have h37 := hstep_c1.bind (fun _ => h47) (fun _ _ _ _ _ => le_rfl)
    exact (hstep_c0.bind (fun _ => h37) (fun _ _ _ _ _ => le_rfl)).consequence
      (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  unfold pathCopyDelLabel
  have hp1_h : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (pcQueryP1 i ℓ) (fun p₁ e => p₁ = p₁Val ∧ e = e₀) (fun _ => 2 * logBound P.totalLabels) := by
    simpa only [hp₁_same] using computeP1_costHoare P i ℓ e₀ hi_e
  have hp2_h : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (pcQueryP2 i ℓ) (fun p₂ e => p₂ = p₂Val ∧ e = e₀) (fun _ => 2 * logBound P.totalLabels) := by
    simpa only [hp₂_same] using computeP2_costHoare P hi ℓ e₀ hi_e
  have h2tail : (pathCopyLowerSpec n).CostHoare (pathCopyCharge n) (· = e₀)
      (do
        let p₂ ← pcQueryP2 i ℓ
        pcAux (.cut ⟨ℓ, i⟩)
        doOpt p₁Val (fun a₁ => pcAux (.cut a₁))
        doOpt p₂ (fun a₂ => pcAux (.cut a₂))
        pcAux (.delSingleton ⟨ℓ, i⟩)
        pcDict (.delete i ℓ)
        doOpt p₁Val pathCopyLinkFromDict
        doOpt p₂ pathCopyLinkFromDict)
      (fun _ e' => pathCopyInv n P' e')
      (fun _ => 18 * logBound P.totalLabels) :=
    costHoare_bind_val hp2_h htail (fun _ _ _ _ => by omega)
  exact costHoare_bind_val hp1_h h2tail (fun _ _ _ _ => by omega)

end Papers.arxiv_2409_18750
