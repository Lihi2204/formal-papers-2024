module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.Defs
public import Papers.arxiv_2406_05742.MicroAggressionPaths
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Papers.arxiv_2406_05742.MatchingsBase
import Papers.arxiv_2406_05742.CyclesBase
import Mathlib.Tactic

/-!
# Micro Aggression on Odd Cycles (Section 5)

This module formalizes the Odd-Cycle Lemma (`main.tex:1026-1031`) of Section 5 of
arXiv:2406.05742 on `SimpleGraph.cycleGraph n` and re-exports the Section 5 path results from
`Papers.arxiv_2406_05742.MicroAggressionPaths`:

- **Base Case `C_5`** (`raj_drawingStrategy_microAggression_cycle5`): Raj has a drawing strategy
  in Micro Aggression on `C_5` for every troop budget `T`.
- **Case-2 Refutation on `C_7`**: the claimed Odd-Cycle Lemma is **false** for `n = 7` — Lata has
  a strict winning strategy for all full-board budgets `4 ≤ T`
  (`lata_winningStrategy_microAggression_cycle7_of_four_le`) and also for `T = 3`
  (`lata_winningStrategy_microAggression_cycle7_three`), refuting the claimed drawing strategy for
  Raj (`not_raj_drawingStrategy_microAggression_cycle7_of_four_le`,
  `not_raj_drawingStrategy_microAggression_cycle7`,
  `not_raj_drawingStrategy_microAggression_cycle7_three`).
-/

namespace Papers.arxiv_2406_05742

public section

/-! ### Bitmask Evaluator for Small Cycles (`C_5` and `C_7`) in Micro Aggression -/

private theorem totalTroops_eq_territories_of_le_one_cyc {V : Type*} [Fintype V] {f : V → ℕ}
    (h : ∀ v, f v ≤ 1) : totalTroops f = territories f := by
  rw [territories_eq_sum_ite]
  simp only [totalTroops_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv := h v
  split_ifs <;> omega

private theorem boardOutcome_of_le_one_ge_cyc {V : Type*} [Fintype V] {f₁ f₂ : V → ℕ}
    (h1 : ∀ v, f₁ v ≤ 1) (h2 : ∀ v, f₂ v ≤ 1) (hle : territories f₂ ≤ territories f₁) :
    boardOutcome f₁ f₂ ≠ .rajWin := by
  simp only [boardOutcome_eq_ite]
  rw [totalTroops_eq_territories_of_le_one_cyc h1, totalTroops_eq_territories_of_le_one_cyc h2]
  split_ifs <;> first | omega | decide

private theorem boardOutcome_of_le_one_le_cyc {V : Type*} [Fintype V] {f₁ f₂ : V → ℕ}
    (h1 : ∀ v, f₁ v ≤ 1) (h2 : ∀ v, f₂ v ≤ 1) (hle : territories f₁ ≤ territories f₂) :
    boardOutcome f₁ f₂ ≠ .lataWin := by
  simp only [boardOutcome_eq_ite]
  rw [totalTroops_eq_territories_of_le_one_cyc h1, totalTroops_eq_territories_of_le_one_cyc h2]
  split_ifs <;> first | omega | decide

private def maskToFun (m mask : ℕ) (v : Fin m) : ℕ :=
  if mask.testBit v.val then 1 else 0

private def popMask (m mask : ℕ) : ℕ :=
  (List.range m).countP fun i => mask.testBit i

private def vulnLMask (m ml mr i : ℕ) : Bool :=
  mr.testBit i && ml.testBit ((i + m - 1) % m) && ml.testBit ((i + 1) % m)

private def vulnRMask (m ml mr i : ℕ) : Bool :=
  ml.testBit i && mr.testBit ((i + m - 1) % m) && mr.testBit ((i + 1) % m)

private def evalCycleAttack (m : ℕ) : ℕ → Player → Player → Bool → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, mover, turn, wantStrict, ml, mr =>
      let lMoves := (List.range m).filter (vulnLMask m ml mr)
      let rMoves := (List.range m).filter (vulnRMask m ml mr)
      if lMoves.isEmpty && rMoves.isEmpty then
        let pL := popMask m ml
        let pR := popMask m mr
        match mover, wantStrict with
        | .lata, true => decide (pR < pL)
        | .lata, false => decide (pR ≤ pL)
        | .raj, true => decide (pL < pR)
        | .raj, false => decide (pL ≤ pR)
      else
        match turn with
        | .lata =>
            if lMoves.isEmpty then
              evalCycleAttack m fuel mover .raj wantStrict ml mr
            else if mover = .lata then
              lMoves.any fun i =>
                evalCycleAttack m fuel mover .raj wantStrict ml (mr ^^^ (1 <<< i))
            else
              lMoves.all fun i =>
                evalCycleAttack m fuel mover .raj wantStrict ml (mr ^^^ (1 <<< i))
        | .raj =>
            if rMoves.isEmpty then
              evalCycleAttack m fuel mover .lata wantStrict ml mr
            else if mover = .raj then
              rMoves.any fun i =>
                evalCycleAttack m fuel mover .lata wantStrict (ml ^^^ (1 <<< i)) mr
            else
              rMoves.all fun i =>
                evalCycleAttack m fuel mover .lata wantStrict (ml ^^^ (1 <<< i)) mr

private theorem testBit_xor_shift {mask i j : ℕ} :
    (mask ^^^ (1 <<< i)).testBit j = if j = i then !mask.testBit j else mask.testBit j := by
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hji : j = i
  · subst hji; simp
  · have h0 : (1 : ℕ).testBit (j - i) = false ∨ ¬ i ≤ j := by
      by_cases hle : i ≤ j
      · left
        exact Bool.eq_false_iff.mpr fun ht => by
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht; omega
      · right; exact hle
    rcases h0 with h | h
    · simp [hji, h]
    · simp [hji, h]

private theorem clearAt_maskToFun {m mask : ℕ} {v : Fin m} (hbit : mask.testBit v.val = true) :
    clearAt (maskToFun m mask) v = maskToFun m (mask ^^^ (1 <<< v.val)) := by
  funext u
  unfold maskToFun
  rw [testBit_xor_shift]
  by_cases huv : u = v
  · subst huv; simp [hbit]
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp [clearAt_of_ne _ huv, hne]

private theorem placeAt_maskToFun {m mask : ℕ} {v : Fin m} (hbit : mask.testBit v.val = false) :
    placeAt (maskToFun m mask) v 1 = maskToFun m (mask ^^^ (1 <<< v.val)) := by
  funext u
  unfold maskToFun
  rw [testBit_xor_shift]
  by_cases huv : u = v
  · subst huv; simp [hbit]
  · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    simp [placeAt_of_ne _ huv, hne]

private theorem maskToFun_le_one (m mask : ℕ) (v : Fin m) : maskToFun m mask v ≤ 1 := by
  unfold maskToFun; split_ifs <;> omega

private theorem territories_maskToFun (m mask : ℕ) :
    territories (maskToFun m mask) = popMask m mask := by
  rw [territories_eq_sum_ite]
  unfold maskToFun popMask
  have h1 : ∀ v : Fin m, (if 0 < (if mask.testBit v.val then 1 else 0) then 1 else 0) =
      if mask.testBit v.val then 1 else 0 := fun v => by
    cases mask.testBit v.val <;> rfl
  simp only [h1]
  have hmap : (List.finRange m).map (fun x : Fin m => if mask.testBit x.val then 1 else 0) =
      ((List.finRange m).map Fin.val).map (fun i => if mask.testBit i then 1 else 0) := by
    rw [List.map_map]; rfl
  have hfr : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [Fin.sum_univ_def, hmap, hfr]
  induction (List.range m) with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
      cases mask.testBit a <;> simp; omega

private theorem fin_sub_one_val {n : ℕ} (v : Fin (n + 3)) :
    (v - 1).val = (v.val + (n + 3) - 1) % (n + 3) := by
  have h : ((v - 1) + 1).val = v.val := by simp
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 3)] at h
  have hlt := (v - 1).isLt
  have hv := v.isLt
  by_cases h1 : (v - 1).val + 1 < n + 3
  · rw [Nat.mod_eq_of_lt h1] at h
    have hadd : v.val + (n + 3) - 1 = (v - 1).val + (n + 3) := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have htop : (v - 1).val + 1 = n + 3 := by omega
    rw [htop, Nat.mod_self] at h
    have hv0 : v.val = 0 := h.symm
    have hsub : v.val + (n + 3) - 1 = n + 2 := by omega
    rw [hsub, Nat.mod_eq_of_lt (by omega : n + 2 < n + 3)]
    omega

private theorem fin_add_one_val {n : ℕ} (v : Fin (n + 3)) :
    (v + 1).val = (v.val + 1) % (n + 3) := by
  rw [Fin.val_add, Fin.val_one']
  simp [Nat.mod_eq_of_lt (by omega : 1 < n + 3)]

private theorem isVulnerableTo_cycle_maskToFun_lata {n : ℕ} (ml mr : ℕ) (v : Fin (n + 3)) :
    IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .lata
      (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v ↔
      vulnLMask (n + 3) ml mr v.val = true := by
  rw [isVulnerableTo_cycle_iff]
  unfold maskToFun vulnLMask
  rw [fin_sub_one_val, fin_add_one_val]
  cases mr.testBit v.val <;> cases ml.testBit ((v.val + (n + 3) - 1) % (n + 3)) <;>
    cases ml.testBit ((v.val + 1) % (n + 3)) <;> simp

private theorem isVulnerableTo_cycle_maskToFun_raj {n : ℕ} (ml mr : ℕ) (v : Fin (n + 3)) :
    IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .raj
      (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v ↔
      vulnRMask (n + 3) ml mr v.val = true := by
  rw [isVulnerableTo_cycle_iff]
  unfold maskToFun vulnRMask
  rw [fin_sub_one_val, fin_add_one_val]
  cases ml.testBit v.val <;> cases mr.testBit ((v.val + (n + 3) - 1) % (n + 3)) <;>
    cases mr.testBit ((v.val + 1) % (n + 3)) <;> simp

private theorem attackGoal_of_evalCycleAttack {n : ℕ} :
    ∀ (fuel : ℕ) (mover turn : Player) (wantStrict : Bool) (ml mr : ℕ),
      evalCycleAttack (n + 3) fuel mover turn wantStrict ml mr = true →
      AttackGoal (SimpleGraph.cycleGraph (n + 3))
        (fun a b => if wantStrict then boardOutcome a b = mover.winOutcome
          else boardOutcome a b ≠ mover.lossOutcome)
        mover turn (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [evalCycleAttack] at h
  | succ fuel ih =>
    intro mover turn wantStrict ml mr h
    dsimp only [evalCycleAttack] at h
    set lMoves := (List.range (n + 3)).filter (vulnLMask (n + 3) ml mr)
    set rMoves := (List.range (n + 3)).filter (vulnRMask (n + 3) ml mr)
    have hL_empty : lMoves.isEmpty = true →
        ∀ v : Fin (n + 3), ¬ IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .lata
          (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v := by
      intro hemp v hv
      rw [isVulnerableTo_cycle_maskToFun_lata] at hv
      have hmem : v.val ∈ lMoves :=
        List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv⟩
      cases hl : lMoves with
      | nil => rw [hl] at hmem; cases hmem
      | cons a l => simp [hl] at hemp
    have hR_empty : rMoves.isEmpty = true →
        ∀ v : Fin (n + 3), ¬ IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .raj
          (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v := by
      intro hemp v hv
      rw [isVulnerableTo_cycle_maskToFun_raj] at hv
      have hmem : v.val ∈ rMoves :=
        List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hv⟩
      cases hr : rMoves with
      | nil => rw [hr] at hmem; cases hmem
      | cons a l => simp [hr] at hemp
    have hL_nonempty : lMoves.isEmpty = false →
        ∃ v : Fin (n + 3), IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .lata
          (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v := by
      intro hne
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil lMoves (by
        intro hnil; rw [hnil] at hne; simp at hne)
      rcases List.mem_filter.mp hi with ⟨hr, hv⟩
      exact ⟨⟨i, List.mem_range.mp hr⟩, (isVulnerableTo_cycle_maskToFun_lata ml mr _).mpr hv⟩
    have hR_nonempty : rMoves.isEmpty = false →
        ∃ v : Fin (n + 3), IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .raj
          (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v := by
      intro hne
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil rMoves (by
        intro hnil; rw [hnil] at hne; simp at hne)
      rcases List.mem_filter.mp hi with ⟨hr, hv⟩
      exact ⟨⟨i, List.mem_range.mp hr⟩, (isVulnerableTo_cycle_maskToFun_raj ml mr _).mpr hv⟩
    by_cases hboth : lMoves.isEmpty && rMoves.isEmpty
    · simp only [hboth, ↓reduceIte] at h
      have hl0 : lMoves.isEmpty = true := (Bool.and_eq_true _ _).mp hboth |>.1
      have hr0 : rMoves.isEmpty = true := (Bool.and_eq_true _ _).mp hboth |>.2
      refine .done (hL_empty hl0) (hR_empty hr0) ?_
      have h1 := maskToFun_le_one (n + 3) ml
      have h2 := maskToFun_le_one (n + 3) mr
      have ht1 := territories_maskToFun (n + 3) ml
      have ht2 := territories_maskToFun (n + 3) mr
      cases mover <;> cases wantStrict <;> simp only [decide_eq_true_eq, ↓reduceIte,
        Bool.false_eq_true] at h ⊢
      · exact boardOutcome_of_le_one_ge_cyc h1 h2 (by rw [ht1, ht2]; exact h)
      · exact territoryWin_implies_win (p := .lata)
          (by rw [territoryWin_lata_iff, ht1, ht2]; exact h)
      · exact boardOutcome_of_le_one_le_cyc h1 h2 (by rw [ht1, ht2]; exact h)
      · exact territoryWin_implies_win (p := .raj)
          (by rw [territoryWin_raj_iff, ht1, ht2]; exact h)
    · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at h
      cases turn
      · -- Lata's turn
        by_cases hl0 : lMoves.isEmpty = true
        · simp only [hl0, ↓reduceIte] at h
          have hr_ne : rMoves.isEmpty = false := by
            cases hr : rMoves.isEmpty
            · rfl
            · simp [hl0, hr] at hboth
          exact .pass (hL_empty hl0) (hR_nonempty hr_ne) (ih mover .raj wantStrict ml mr h)
        · have hl_ne : lMoves.isEmpty = false := Bool.eq_false_iff.mpr hl0
          simp only [hl_ne, Bool.false_eq_true, ↓reduceIte] at h
          cases mover
          · simp only [↓reduceIte, List.any_eq_true] at h
            obtain ⟨i, hi_mem, hi_ok⟩ := h
            rcases List.mem_filter.mp hi_mem with ⟨hi_r, hi_v⟩
            set v : Fin (n + 3) := ⟨i, List.mem_range.mp hi_r⟩
            have hv : IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .lata
                (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v :=
              (isVulnerableTo_cycle_maskToFun_lata ml mr v).mpr hi_v
            have hbit : mr.testBit v.val = true := by
              unfold vulnLMask at hi_v; simp only [Bool.and_eq_true] at hi_v; exact hi_v.1.1
            refine .moveOwn v hv ?_
            simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
            rw [clearAt_maskToFun hbit]
            exact ih .lata .raj wantStrict ml (mr ^^^ (1 <<< i)) hi_ok
          · simp only [reduceCtorEq, ↓reduceIte, List.all_eq_true] at h
            refine .moveOpp (hL_nonempty hl_ne) fun v hv => ?_
            have hi_v := (isVulnerableTo_cycle_maskToFun_lata ml mr v).mp hv
            have hi_mem : v.val ∈ lMoves := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hi_v⟩
            have hbit : mr.testBit v.val = true := by
              unfold vulnLMask at hi_v; simp only [Bool.and_eq_true] at hi_v; exact hi_v.1.1
            simp only [Player.other_raj, applyAttackLata_lata, applyAttackRaj_lata]
            rw [clearAt_maskToFun hbit]
            exact ih .raj .raj wantStrict ml (mr ^^^ (1 <<< v.val)) (h v.val hi_mem)
      · -- Raj's turn
        by_cases hr0 : rMoves.isEmpty = true
        · simp only [hr0, ↓reduceIte] at h
          have hl_ne : lMoves.isEmpty = false := by
            cases hl : lMoves.isEmpty
            · rfl
            · simp [hl, hr0] at hboth
          exact .pass (hR_empty hr0) (hL_nonempty hl_ne) (ih mover .lata wantStrict ml mr h)
        · have hr_ne : rMoves.isEmpty = false := Bool.eq_false_iff.mpr hr0
          simp only [hr_ne, Bool.false_eq_true, ↓reduceIte] at h
          cases mover
          · simp only [reduceCtorEq, ↓reduceIte, List.all_eq_true] at h
            refine .moveOpp (hR_nonempty hr_ne) fun v hv => ?_
            have hi_v := (isVulnerableTo_cycle_maskToFun_raj ml mr v).mp hv
            have hi_mem : v.val ∈ rMoves := List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, hi_v⟩
            have hbit : ml.testBit v.val = true := by
              unfold vulnRMask at hi_v; simp only [Bool.and_eq_true] at hi_v; exact hi_v.1.1
            simp only [Player.other_lata, applyAttackLata_raj, applyAttackRaj_raj]
            rw [clearAt_maskToFun hbit]
            exact ih .lata .lata wantStrict (ml ^^^ (1 <<< v.val)) mr (h v.val hi_mem)
          · simp only [↓reduceIte, List.any_eq_true] at h
            obtain ⟨i, hi_mem, hi_ok⟩ := h
            rcases List.mem_filter.mp hi_mem with ⟨hi_r, hi_v⟩
            set v : Fin (n + 3) := ⟨i, List.mem_range.mp hi_r⟩
            have hv : IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) .raj
                (maskToFun (n + 3) ml) (maskToFun (n + 3) mr) v :=
              (isVulnerableTo_cycle_maskToFun_raj ml mr v).mpr hi_v
            have hbit : ml.testBit v.val = true := by
              unfold vulnRMask at hi_v; simp only [Bool.and_eq_true] at hi_v; exact hi_v.1.1
            refine .moveOwn v hv ?_
            simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
            rw [clearAt_maskToFun hbit]
            exact ih .raj .lata wantStrict (ml ^^^ (1 <<< i)) mr hi_ok

/-! ### Base Case `C_5`: Raj's Drawing Strategy in Micro Aggression (all `T`) -/

private theorem maskToFun_zero (m : ℕ) : maskToFun m 0 = fun _ => 0 := by
  funext v; simp [maskToFun]

/-- On the 5-cycle `C_5`, Raj has a drawing strategy in Micro Aggression for every troop budget
`T` (confirming the base case `n = 5` of the Odd-Cycle Lemma at `main.tex:1026`). -/
theorem raj_drawingStrategy_microAggression_cycle5 (T : ℕ) :
    HasMicroDrawingStrategy (SimpleGraph.cycleGraph 5) T T .raj := by
  by_cases hT0 : T = 0
  · subst hT0
    have hno : ∀ t, ¬ CanPlace (fun _ : Fin 5 => 0) (fun _ => 0) (budgetOf t 0 0) := by
      intro t ⟨h, _⟩; cases t <;> simp at h
    refine .pass (hno .lata) (.toAttack (hno .raj) ?_)
    refine .done (fun v hv => by simp [isVulnerableTo_lata_iff] at hv)
      (fun v hv => by simp [isVulnerableTo_raj_iff] at hv) ?_
    simp [boardOutcome_eq_ite, territories_eq_card_filter, totalTroops_eq_sum]
  · refine .moveOpp ⟨by simp; omega, 0, rfl, rfl⟩ fun u a _ ha => ?_
    simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at ha
    obtain ⟨rfl, _⟩ := ha
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have h0 : PlacementGoal (SimpleGraph.cycleGraph 5) true
        (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .lataWin) .raj .raj none false
        (placeAt (fun _ => 0) 0 1) (fun _ => 0) (T - 1) T := by
      by_cases hT1 : T = 1
      · subst hT1
        refine .moveOwn (2 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_true_iff]) ?_
        simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        have hok : evalCycleAttack 5 6 .raj .lata false (0 ^^^ (1 <<< 0)) (0 ^^^ (1 <<< 2)) =
            true := by decide
        have hat := attackGoal_of_evalCycleAttack (n := 2) 6 .raj .lata false _ _ hok
        rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
          placeAt_maskToFun (v := (2 : Fin 5)) (by decide)]
        exact hat
      · by_cases hT2 : T = 2
        · subst hT2
          -- T = 2: Raj plays 2; responds to L(1) with 3, L(3) with 1, L(4) with 1
          refine .moveOwn (2 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_true_iff]) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          refine .moveOpp ⟨by simp, 1, by simp [isEmptyVertex_iff,
            placeAt_apply]⟩
            fun v2 k2 hv2 hk2 => ?_
          simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at hk2
          obtain ⟨rfl, _⟩ := hk2
          simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          have hv2_c : v2 = 1 ∨ v2 = 3 ∨ v2 = 4 := by
            fin_cases v2 <;> simp [isEmptyVertex_iff, placeAt_apply] at hv2 ⊢
          rcases hv2_c with rfl | rfl | rfl
          · refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj, Nat.sub_self]
            refine .pass (fun ⟨h, _⟩ => by simp at h)
              (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
            have hok : evalCycleAttack 5 6 .raj .lata false
                ((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 1)) ((0 ^^^ (1 <<< 2)) ^^^ (1 <<< 3)) = true := by
              decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (3 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .lata false _ _ hok
          · refine .moveOwn (1 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj, Nat.sub_self]
            refine .pass (fun ⟨h, _⟩ => by simp at h)
              (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
            have hok : evalCycleAttack 5 6 .raj .lata false
                ((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 3)) ((0 ^^^ (1 <<< 2)) ^^^ (1 <<< 1)) = true := by
              decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (3 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .lata false _ _ hok
          · refine .moveOwn (1 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj, Nat.sub_self]
            refine .pass (fun ⟨h, _⟩ => by simp at h)
              (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
            have hok : evalCycleAttack 5 6 .raj .lata false
                ((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 4)) ((0 ^^^ (1 <<< 2)) ^^^ (1 <<< 1)) = true := by
              decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (4 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .lata false _ _ hok
        · -- T ≥ 3: Raj plays 1; responds to L(2) with 3, L(3) with 4, L(4) with 3; Lata fills last
          have hT3 : 3 ≤ T := by omega
          refine .moveOwn (1 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_true_iff]; omega) ?_
          simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          refine .moveOpp ⟨by simp; omega, 2,
              by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun v2 k2 hv2 hk2 => ?_
          simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at hk2
          obtain ⟨rfl, _⟩ := hk2
          simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          have hv2_c : v2 = 2 ∨ v2 = 3 ∨ v2 = 4 := by
            fin_cases v2 <;> simp [isEmptyVertex_iff, placeAt_apply] at hv2 ⊢
          rcases hv2_c with rfl | rfl | rfl
          · refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            refine .moveOpp ⟨by simp; omega, 4,
                by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun v3 k3 hv3 hk3 => ?_
            simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at hk3
            obtain ⟨rfl, _⟩ := hk3
            have hv3_4 : v3 = 4 := by fin_cases v3 <;> simp [isEmptyVertex_iff,
              placeAt_apply] at hv3 ⊢
            subst v3
            simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
              applyBudgetLata_lata, applyBudgetRaj_lata]
            have hfull : ∀ rem, ¬ CanPlace
                (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 1) 2 1) 4 1)
                (placeAt (placeAt (fun _ => 0) 1 1) 3 1) rem := by
              intro rem ⟨_, w, hw⟩; fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw
            refine .pass (hfull _) (.toAttack (hfull _) ?_)
            have hok : evalCycleAttack 5 6 .raj .raj false
                (((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 2)) ^^^ (1 <<< 4))
                ((0 ^^^ (1 <<< 1)) ^^^ (1 <<< 3)) = true := by decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (4 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (3 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .raj false _ _ hok
          · refine .moveOwn (4 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            refine .moveOpp ⟨by simp; omega, 2,
                by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun v3 k3 hv3 hk3 => ?_
            simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at hk3
            obtain ⟨rfl, _⟩ := hk3
            have hv3_2 : v3 = 2 := by fin_cases v3 <;> simp [isEmptyVertex_iff,
              placeAt_apply] at hv3 ⊢
            subst v3
            simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
              applyBudgetLata_lata, applyBudgetRaj_lata]
            have hfull : ∀ rem, ¬ CanPlace
                (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 1) 3 1) 2 1)
                (placeAt (placeAt (fun _ => 0) 1 1) 4 1) rem := by
              intro rem ⟨_, w, hw⟩; fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw
            refine .pass (hfull _) (.toAttack (hfull _) ?_)
            have hok : evalCycleAttack 5 6 .raj .raj false
                (((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 3)) ^^^ (1 <<< 2))
                ((0 ^^^ (1 <<< 1)) ^^^ (1 <<< 4)) = true := by decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (3 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (4 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .raj false _ _ hok
          · refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_true_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            refine .moveOpp ⟨by simp; omega, 2,
                by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun v3 k3 hv3 hk3 => ?_
            simp only [Player.other_raj, budgetOf_lata, legalTroops_true_iff] at hk3
            obtain ⟨rfl, _⟩ := hk3
            have hv3_2 : v3 = 2 := by fin_cases v3 <;> simp [isEmptyVertex_iff,
              placeAt_apply] at hv3 ⊢
            subst v3
            simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
              applyBudgetLata_lata, applyBudgetRaj_lata]
            have hfull : ∀ rem, ¬ CanPlace
                (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 1) 4 1) 2 1)
                (placeAt (placeAt (fun _ => 0) 1 1) 3 1) rem := by
              intro rem ⟨_, w, hw⟩; fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw
            refine .pass (hfull _) (.toAttack (hfull _) ?_)
            have hok : evalCycleAttack 5 6 .raj .raj false
                (((0 ^^^ (1 <<< 0)) ^^^ (1 <<< 4)) ^^^ (1 <<< 2))
                ((0 ^^^ (1 <<< 1)) ^^^ (1 <<< 3)) = true := by decide
            rw [← maskToFun_zero 5, placeAt_maskToFun (v := (0 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (4 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (2 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (1 : Fin 5)) (by decide),
              placeAt_maskToFun (v := (3 : Fin 5)) (by decide)]
            exact attackGoal_of_evalCycleAttack (n := 2) 6 .raj .raj false _ _ hok
    have htr := h0.iso_transfer (cycleRotIso 5 u)
    rw [placeAt_zero_comp_rot] at htr
    exact htr.mono fun g₁ g₂ hg => by
      rwa [boardOutcome_comp_relIso (cycleRotIso 5 u) g₁ g₂] at hg

/-! ### Case-2 Refutation of Odd-Cycle Lemma (`main.tex:1026-1031`) on `C_7` -/

private theorem exists_not_mem_five_fin7 (a b c d e : Fin 7) :
    ∃ x : Fin 7, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (Fin 7)) ⊆ {a, b, c, d, e} := by
    intro x _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    exact hnot.2.2.2.2 (hall x hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1)
  have hcard : ({a, b, c, d, e} : Finset (Fin 7)).card ≤ 5 := by
    calc
      _ ≤ ({b, c, d, e} : Finset (Fin 7)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d, e} : Finset (Fin 7)).card + 2 := by
        have := Finset.card_insert_le b ({c, d, e} : Finset (Fin 7)); omega
      _ ≤ ({d, e} : Finset (Fin 7)).card + 3 := by
        have := Finset.card_insert_le c ({d, e} : Finset (Fin 7)); omega
      _ ≤ 5 := by have := Finset.card_le_two (a := d) (b := e); omega
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hle
  omega

private theorem cycle7_refl_goal {r1 r : Fin 7} {tl tr : ℕ} (hneg : -r = r1)
    (h : PlacementGoal (SimpleGraph.cycleGraph 7) true
      (fun g₁ g₂ => boardOutcome g₁ g₂ = .lataWin) .lata .lata none false
      (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r 1) tl tr) :
    PlacementGoal (SimpleGraph.cycleGraph 7) true
      (fun g₁ g₂ => boardOutcome g₁ g₂ = .lataWin) .lata .lata none false
      (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r1 1) tl tr := by
  have htr := h.iso_transfer (cycleReflIso 7)
  rw [placeAt_comp_refl, placeAt_comp_refl] at htr
  have h0 : -(0 : Fin 7) = 0 := by decide
  rw [h0, hneg] at htr
  exact htr.mono fun g₁ g₂ hg => by
    rwa [boardOutcome_comp_relIso (cycleReflIso 7) g₁ g₂] at hg

/-- Explicit Lata move table on `C_7` for full-board Micro Aggression (`4 ≤ T`). -/
private def lataC7FullL2 (r1 : Fin 7) : Fin 7 :=
  match r1.val with
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | _ => 0

private def lataC7FullL3 (r1 r2 : Fin 7) : Fin 7 :=
  match r1.val, r2.val with
  | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 6 | 1, 6 => 5
  | 2, 1 => 6 | 2, 3 => 5 | 2, 5 => 3 | 2, 6 => 1
  | 3, 1 => 4 | 3, 2 => 5 | 3, 4 => 1 | 3, 5 => 2
  | _, _ => 0

private def lataC7FullL4 (r1 _r2 r3 : Fin 7) : Fin 7 :=
  lataC7FullL3 r1 r3

private def checkC7FullAll : Bool :=
  (List.finRange 7).all fun r1 =>
    (List.finRange 7).all fun r2 =>
      (List.finRange 7).all fun r3 =>
        let l2 := lataC7FullL2 r1
        let l3 := lataC7FullL3 r1 r2
        let l4 := lataC7FullL4 r1 r2 r3
        if (r1 = 1 || r1 = 2 || r1 = 3) &&
            (r2 ≠ 0 && r2 ≠ r1 && r2 ≠ l2) &&
            (r3 ≠ 0 && r3 ≠ r1 && r3 ≠ l2 && r3 ≠ r2 && r3 ≠ l3) then
          let ml := (((1 <<< 0) ^^^ (1 <<< l2.val)) ^^^ (1 <<< l3.val)) ^^^ (1 <<< l4.val)
          let mr := ((1 <<< r1.val) ^^^ (1 <<< r2.val)) ^^^ (1 <<< r3.val)
          l2 ≠ 0 && l2 ≠ r1 &&
          l3 ≠ 0 && l3 ≠ r1 && l3 ≠ l2 && l3 ≠ r2 &&
          l4 ≠ 0 && l4 ≠ r1 && l4 ≠ l2 && l4 ≠ r2 && l4 ≠ l3 && l4 ≠ r3 &&
          evalCycleAttack 7 8 .lata .raj true ml mr
        else true

private theorem checkC7FullAll_true : checkC7FullAll = true := by decide

private theorem checkC7Full_spec (r1 r2 r3 : Fin 7)
    (hr1 : r1 = 1 ∨ r1 = 2 ∨ r1 = 3)
    (hr2 : r2 ≠ 0 ∧ r2 ≠ r1 ∧ r2 ≠ lataC7FullL2 r1)
    (hr3 : r3 ≠ 0 ∧ r3 ≠ r1 ∧ r3 ≠ lataC7FullL2 r1 ∧ r3 ≠ r2 ∧ r3 ≠ lataC7FullL3 r1 r2) :
    let l2 := lataC7FullL2 r1
    let l3 := lataC7FullL3 r1 r2
    let l4 := lataC7FullL4 r1 r2 r3
    let ml := (((1 <<< 0) ^^^ (1 <<< l2.val)) ^^^ (1 <<< l3.val)) ^^^ (1 <<< l4.val)
    let mr := ((1 <<< r1.val) ^^^ (1 <<< r2.val)) ^^^ (1 <<< r3.val)
    (l2 ≠ 0 ∧ l2 ≠ r1) ∧
    (l3 ≠ 0 ∧ l3 ≠ r1 ∧ l3 ≠ l2 ∧ l3 ≠ r2) ∧
    (l4 ≠ 0 ∧ l4 ≠ r1 ∧ l4 ≠ l2 ∧ l4 ≠ r2 ∧ l4 ≠ l3 ∧ l4 ≠ r3) ∧
    evalCycleAttack 7 8 .lata .raj true ml mr = true := by
  have h := checkC7FullAll_true
  unfold checkC7FullAll at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h' := h r1 r2 r3
  have hc1 : (decide (r1 = 1) || decide (r1 = 2) || decide (r1 = 3)) = true := by
    rcases hr1 with rfl | rfl | rfl <;> rfl
  have hc2 : (decide (r2 ≠ 0) && decide (r2 ≠ r1) && decide (r2 ≠ lataC7FullL2 r1)) = true := by
    simp [hr2.1, hr2.2.1, hr2.2.2]
  have hc3 : (decide (r3 ≠ 0) && decide (r3 ≠ r1) && decide (r3 ≠ lataC7FullL2 r1) &&
      decide (r3 ≠ r2) && decide (r3 ≠ lataC7FullL3 r1 r2)) = true := by
    simp [hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2]
  simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨⟨h'.1.1.1.1.1.1.1.1.1.1.1.1, h'.1.1.1.1.1.1.1.1.1.1.1.2⟩,
    ⟨h'.1.1.1.1.1.1.1.1.1.1.2, h'.1.1.1.1.1.1.1.1.1.2, h'.1.1.1.1.1.1.1.1.2, h'.1.1.1.1.1.1.1.2⟩,
    ⟨h'.1.1.1.1.1.1.2, h'.1.1.1.1.1.2, h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2⟩, h'.2⟩

/-- On the 7-cycle `C_7`, Lata has a strict winning strategy in Micro Aggression for every
full-board troop budget `4 ≤ T`. -/
theorem lata_winningStrategy_microAggression_cycle7_of_four_le {T : ℕ} (hT : 4 ≤ T) :
    HasMicroWinningStrategy (SimpleGraph.cycleGraph 7) T T .lata := by
  refine .moveOwn (0 : Fin 7) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_true_iff]; omega) ?_
  simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  refine .moveOpp ⟨by simp; omega, 1, by simp [isEmptyVertex_iff,
    placeAt_apply]⟩
    fun r1 k1 hr1 hk1 => ?_
  simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk1
  obtain ⟨rfl, _⟩ := hk1
  simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
    applyBudgetRaj_raj]
  have hr1_ne0 : r1 ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff] at hr1
  have h123 : ∀ r : Fin 7, (r = 1 ∨ r = 2 ∨ r = 3) →
      PlacementGoal (SimpleGraph.cycleGraph 7) true
        (fun g₁ g₂ => boardOutcome g₁ g₂ = .lataWin) .lata .lata none false
        (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r 1) (T - 1) (T - 1) := by
    intro r hr
    set l2 := lataC7FullL2 r
    have hl2_ne : l2 ≠ 0 ∧ l2 ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
    have hl2_emp : IsEmptyVertex (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r 1) l2 := by
      simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1, hl2_ne.2]
    refine .moveOwn l2 1 hl2_emp (by simp [legalTroops_true_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have hex2 : ∃ w : Fin 7, IsEmptyVertex (placeAt (placeAt (fun _ => 0) 0 1) l2 1)
        (placeAt (fun _ => 0) r 1) w := by
      rcases hr with rfl | rfl | rfl
      · exact ⟨3, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7FullL2]⟩
      · exact ⟨1, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7FullL2]⟩
      · exact ⟨1, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7FullL2]⟩
    refine .moveOpp ⟨by simp; omega, hex2⟩ fun r2 k2 hr2 hk2 => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk2
    obtain ⟨rfl, _⟩ := hk2
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hr2_ne : r2 ≠ 0 ∧ r2 ≠ r ∧ r2 ≠ l2 := by
      refine ⟨fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1.symm] at hr2,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr2,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr2⟩
    set l3 := lataC7FullL3 r r2
    obtain ⟨r3_w, hr3_w⟩ := exists_not_mem_five_fin7 0 r l2 r2 l3
    have hsp_w := checkC7Full_spec r r2 r3_w hr hr2_ne hr3_w
    have hl3_ne : l3 ≠ 0 ∧ l3 ≠ r ∧ l3 ≠ l2 ∧ l3 ≠ r2 := hsp_w.2.1
    have hl3_emp : IsEmptyVertex (placeAt (placeAt (fun _ => 0) 0 1) l2 1)
        (placeAt (placeAt (fun _ => 0) r 1) r2 1) l3 := by
      simp [isEmptyVertex_iff, placeAt_apply, hl3_ne.1, hl3_ne.2.1, hl3_ne.2.2.1, hl3_ne.2.2.2]
    refine .moveOwn l3 1 hl3_emp (by simp [legalTroops_true_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have hr3_w_emp : IsEmptyVertex (placeAt (placeAt (placeAt (fun _ => 0) 0 1) l2 1) l3 1)
        (placeAt (placeAt (fun _ => 0) r 1) r2 1) r3_w := by
      simp [isEmptyVertex_iff, placeAt_apply, hr3_w.1, hr3_w.2.1, hr3_w.2.2.1, hr3_w.2.2.2.1,
        hr3_w.2.2.2.2]
    refine .moveOpp ⟨by simp; omega, r3_w, hr3_w_emp⟩
      fun r3 k3 hr3 hk3 => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk3
    obtain ⟨rfl, _⟩ := hk3
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hr3_ne : r3 ≠ 0 ∧ r3 ≠ r ∧ r3 ≠ l2 ∧ r3 ≠ r2 ∧ r3 ≠ l3 := by
      refine ⟨fun h => by
          subst h; simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1.symm, hl3_ne.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hr2_ne.2.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hl3_ne.2.2.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr3⟩
    have hsp := checkC7Full_spec r r2 r3 hr hr2_ne hr3_ne
    set l4 := lataC7FullL4 r r2 r3
    have hl4_ne : l4 ≠ 0 ∧ l4 ≠ r ∧ l4 ≠ l2 ∧ l4 ≠ r2 ∧ l4 ≠ l3 ∧ l4 ≠ r3 := hsp.2.2.1
    have hl4_emp : IsEmptyVertex (placeAt (placeAt (placeAt (fun _ => 0) 0 1) l2 1) l3 1)
        (placeAt (placeAt (placeAt (fun _ => 0) r 1) r2 1) r3 1) l4 := by
      simp [isEmptyVertex_iff, placeAt_apply, hl4_ne.1, hl4_ne.2.1, hl4_ne.2.2.1, hl4_ne.2.2.2.1,
        hl4_ne.2.2.2.2.1, hl4_ne.2.2.2.2.2]
    refine .moveOwn l4 1 hl4_emp (by simp [legalTroops_true_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have hfull : ∀ rem, ¬ CanPlace
        (placeAt (placeAt (placeAt (placeAt (fun _ : Fin 7 => 0) 0 1) l2 1) l3 1) l4 1)
        (placeAt (placeAt (placeAt (fun _ => 0) r 1) r2 1) r3 1) rem := by
      intro rem ⟨_, w, hw⟩
      have hcard : ({(0 : Fin 7), r, l2, r2, l3, r3, l4} : Finset (Fin 7)).card = 7 := by
        have h1 : (0 : Fin 7) ∉ ({r, l2, r2, l3, r3, l4} : Finset (Fin 7)) := by
          have hr0 : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> decide
          simp [hr0.symm, hl2_ne.1.symm, hr2_ne.1.symm, hl3_ne.1.symm, hr3_ne.1.symm,
            hl4_ne.1.symm]
        have h2 : r ∉ ({l2, r2, l3, r3, l4} : Finset (Fin 7)) := by
          simp [hl2_ne.2.symm, hr2_ne.2.1.symm, hl3_ne.2.1.symm, hr3_ne.2.1.symm, hl4_ne.2.1.symm]
        have h3 : l2 ∉ ({r2, l3, r3, l4} : Finset (Fin 7)) := by
          simp [hr2_ne.2.2.symm, hl3_ne.2.2.1.symm, hr3_ne.2.2.1.symm, hl4_ne.2.2.1.symm]
        have h4 : r2 ∉ ({l3, r3, l4} : Finset (Fin 7)) := by
          simp [hl3_ne.2.2.2.symm, hr3_ne.2.2.2.1.symm, hl4_ne.2.2.2.1.symm]
        have h5 : l3 ∉ ({r3, l4} : Finset (Fin 7)) := by
          simp [hr3_ne.2.2.2.2.symm, hl4_ne.2.2.2.2.1.symm]
        have h6 : r3 ∉ ({l4} : Finset (Fin 7)) := by simp [hl4_ne.2.2.2.2.2.symm]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
          Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6, Finset.card_singleton]
      have huniv : ({(0 : Fin 7), r, l2, r2, l3, r3, l4} : Finset (Fin 7)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have hw_mem : w ∈ ({(0 : Fin 7), r, l2, r2, l3, r3, l4} : Finset (Fin 7)) := by
        rw [huniv]; exact Finset.mem_univ w
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1.symm, hl3_ne.1.symm, hl4_ne.1.symm] at hw
      · simp [isEmptyVertex_iff, placeAt_apply, hr2_ne.2.1.symm, hr3_ne.2.1.symm] at hw
      · simp [isEmptyVertex_iff, placeAt_apply, hl3_ne.2.2.1.symm, hl4_ne.2.2.1.symm] at hw
      · simp [isEmptyVertex_iff, placeAt_apply, hr3_ne.2.2.2.1.symm] at hw
      · simp [isEmptyVertex_iff, placeAt_apply, hl4_ne.2.2.2.2.1.symm] at hw
      · simp [isEmptyVertex_iff, placeAt_apply] at hw
      · simp [isEmptyVertex_iff, placeAt_apply] at hw
    refine .pass (hfull _) (.toAttack (hfull _) ?_)
    have hb0 : (0 : ℕ).testBit (0 : Fin 7).val = false := rfl
    have hb_l2 : (0 ^^^ (1 <<< (0 : Fin 7).val)).testBit l2.val = false := by
      rw [testBit_xor_shift]; simp [hl2_ne.1]
    have hb_l3 : ((0 ^^^ (1 <<< (0 : Fin 7).val)) ^^^ (1 <<< l2.val)).testBit l3.val = false := by
      rw [testBit_xor_shift, testBit_xor_shift]
      simp [hl3_ne.1, Fin.val_ne_of_ne hl3_ne.2.2.1]
    have hb_l4 : (((0 ^^^ (1 <<< (0 : Fin 7).val)) ^^^ (1 <<< l2.val)) ^^^ (1 <<< l3.val)).testBit
        l4.val = false := by
      rw [testBit_xor_shift, testBit_xor_shift, testBit_xor_shift]
      simp [hl4_ne.1, Fin.val_ne_of_ne hl4_ne.2.2.1, Fin.val_ne_of_ne hl4_ne.2.2.2.2.1]
    have hb_r1 : (0 : ℕ).testBit r.val = false := by simp
    have hb_r2 : (0 ^^^ (1 <<< r.val)).testBit r2.val = false := by
      rw [testBit_xor_shift]; simp [Fin.val_ne_of_ne hr2_ne.2.1]
    have hb_r3 : ((0 ^^^ (1 <<< r.val)) ^^^ (1 <<< r2.val)).testBit r3.val = false := by
      rw [testBit_xor_shift, testBit_xor_shift]
      simp [Fin.val_ne_of_ne hr3_ne.2.1, Fin.val_ne_of_ne hr3_ne.2.2.2.1]
    rw [← maskToFun_zero 7, placeAt_maskToFun hb0, placeAt_maskToFun hb_l2,
      placeAt_maskToFun hb_l3, placeAt_maskToFun hb_l4,
      placeAt_maskToFun hb_r1, placeAt_maskToFun hb_r2, placeAt_maskToFun hb_r3]
    have hxor0 : ∀ x : ℕ, 0 ^^^ x = x := Nat.zero_xor
    simp only [hxor0]
    exact attackGoal_of_evalCycleAttack (n := 4) 8 .lata .raj true _ _ hsp.2.2.2
  have hr1_c : r1 = 1 ∨ r1 = 2 ∨ r1 = 3 ∨ r1 = 4 ∨ r1 = 5 ∨ r1 = 6 := by
    fin_cases r1 <;> simp_all
  rcases hr1_c with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h123 1 (Or.inl rfl)
  · exact h123 2 (Or.inr (Or.inl rfl))
  · exact h123 3 (Or.inr (Or.inr rfl))
  · exact cycle7_refl_goal (by decide) (h123 3 (Or.inr (Or.inr rfl)))
  · exact cycle7_refl_goal (by decide) (h123 2 (Or.inr (Or.inl rfl)))
  · exact cycle7_refl_goal (by decide) (h123 1 (Or.inl rfl))

/-- Case-2 refutation of the Odd-Cycle Lemma (`main.tex:1026-1031`): Raj has NO drawing strategy
in Micro Aggression on `C_7` for any full-board troop budget `4 ≤ T`. -/
theorem not_raj_drawingStrategy_microAggression_cycle7_of_four_le {T : ℕ} (hT : 4 ≤ T) :
    ¬ HasMicroDrawingStrategy (SimpleGraph.cycleGraph 7) T T .raj :=
  not_hasMicroDrawingStrategy_of_opp_winning
    (lata_winningStrategy_microAggression_cycle7_of_four_le hT)

/-- Concrete ground corollary (`T = 7`, one troop per vertex) of the `C_7` refutation. -/
theorem not_raj_drawingStrategy_microAggression_cycle7 :
    ¬ HasMicroDrawingStrategy (SimpleGraph.cycleGraph 7) 7 7 .raj :=
  not_raj_drawingStrategy_microAggression_cycle7_of_four_le (by omega)

/-- Explicit Lata move table on `C_7` for half-board budget `T = 3`. -/
private def lataC7ThreeL2 (r1 : Fin 7) : Fin 7 :=
  match r1.val with
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | _ => 0

private def lataC7ThreeL3 (r1 r2 : Fin 7) : Fin 7 :=
  match r1.val, r2.val with
  | 1, 3 => 4 | 1, 4 => 3 | 1, 5 => 3 | 1, 6 => 3
  | 2, 1 => 5 | 2, 4 => 1 | 2, 5 => 1 | 2, 6 => 1
  | 3, 1 => 4 | 3, 4 => 5 | 3, 5 => 4 | 3, 6 => 4
  | _, _ => 0

private def checkC7ThreeAll : Bool :=
  (List.finRange 7).all fun r1 =>
    (List.finRange 7).all fun r2 =>
      (List.finRange 7).all fun r3 =>
        let l2 := lataC7ThreeL2 r1
        let l3 := lataC7ThreeL3 r1 r2
        if (r1 = 1 || r1 = 2 || r1 = 3) &&
            (r2 ≠ 0 && r2 ≠ r1 && r2 ≠ l2) &&
            (r3 ≠ 0 && r3 ≠ r1 && r3 ≠ l2 && r3 ≠ r2 && r3 ≠ l3) then
          let ml := ((1 <<< 0) ^^^ (1 <<< l2.val)) ^^^ (1 <<< l3.val)
          let mr := ((1 <<< r1.val) ^^^ (1 <<< r2.val)) ^^^ (1 <<< r3.val)
          l2 ≠ 0 && l2 ≠ r1 &&
          l3 ≠ 0 && l3 ≠ r1 && l3 ≠ l2 && l3 ≠ r2 &&
          evalCycleAttack 7 8 .lata .lata true ml mr
        else true

private theorem checkC7ThreeAll_true : checkC7ThreeAll = true := by decide

private theorem checkC7Three_spec (r1 r2 r3 : Fin 7)
    (hr1 : r1 = 1 ∨ r1 = 2 ∨ r1 = 3)
    (hr2 : r2 ≠ 0 ∧ r2 ≠ r1 ∧ r2 ≠ lataC7ThreeL2 r1)
    (hr3 : r3 ≠ 0 ∧ r3 ≠ r1 ∧ r3 ≠ lataC7ThreeL2 r1 ∧ r3 ≠ r2 ∧ r3 ≠ lataC7ThreeL3 r1 r2) :
    let l2 := lataC7ThreeL2 r1
    let l3 := lataC7ThreeL3 r1 r2
    let ml := ((1 <<< 0) ^^^ (1 <<< l2.val)) ^^^ (1 <<< l3.val)
    let mr := ((1 <<< r1.val) ^^^ (1 <<< r2.val)) ^^^ (1 <<< r3.val)
    (l2 ≠ 0 ∧ l2 ≠ r1) ∧
    (l3 ≠ 0 ∧ l3 ≠ r1 ∧ l3 ≠ l2 ∧ l3 ≠ r2) ∧
    evalCycleAttack 7 8 .lata .lata true ml mr = true := by
  have h := checkC7ThreeAll_true
  unfold checkC7ThreeAll at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h' := h r1 r2 r3
  have hc1 : (decide (r1 = 1) || decide (r1 = 2) || decide (r1 = 3)) = true := by
    rcases hr1 with rfl | rfl | rfl <;> rfl
  have hc2 : (decide (r2 ≠ 0) && decide (r2 ≠ r1) && decide (r2 ≠ lataC7ThreeL2 r1)) = true := by
    simp [hr2.1, hr2.2.1, hr2.2.2]
  have hc3 : (decide (r3 ≠ 0) && decide (r3 ≠ r1) && decide (r3 ≠ lataC7ThreeL2 r1) &&
      decide (r3 ≠ r2) && decide (r3 ≠ lataC7ThreeL3 r1 r2)) = true := by
    simp [hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2]
  simp only [hc1, hc2, hc3, Bool.and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h'
  exact ⟨⟨h'.1.1.1.1.1.1, h'.1.1.1.1.1.2⟩,
    ⟨h'.1.1.1.1.2, h'.1.1.1.2, h'.1.1.2, h'.1.2⟩, h'.2⟩

/-- On the 7-cycle `C_7` with half-board budget `T = 3`, Lata also has a strict winning strategy in
Micro Aggression. -/
theorem lata_winningStrategy_microAggression_cycle7_three :
    HasMicroWinningStrategy (SimpleGraph.cycleGraph 7) 3 3 .lata := by
  refine .moveOwn (0 : Fin 7) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_true_iff]) ?_
  simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  refine .moveOpp ⟨by simp, 1, by simp [isEmptyVertex_iff, placeAt_apply]⟩
    fun r1 k1 hr1 hk1 => ?_
  simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk1
  obtain ⟨rfl, _⟩ := hk1
  simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
    applyBudgetRaj_raj]
  have hr1_ne0 : r1 ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff] at hr1
  have h123 : ∀ r : Fin 7, (r = 1 ∨ r = 2 ∨ r = 3) →
      PlacementGoal (SimpleGraph.cycleGraph 7) true
        (fun g₁ g₂ => boardOutcome g₁ g₂ = .lataWin) .lata .lata none false
        (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r 1) 2 2 := by
    intro r hr
    set l2 := lataC7ThreeL2 r
    have hl2_ne : l2 ≠ 0 ∧ l2 ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
    have hl2_emp : IsEmptyVertex (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) r 1) l2 := by
      simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1, hl2_ne.2]
    refine .moveOwn l2 1 hl2_emp (by simp [legalTroops_true_iff]) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have hex2 : ∃ w : Fin 7, IsEmptyVertex (placeAt (placeAt (fun _ => 0) 0 1) l2 1)
        (placeAt (fun _ => 0) r 1) w := by
      rcases hr with rfl | rfl | rfl
      · exact ⟨3, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7ThreeL2]⟩
      · exact ⟨1, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7ThreeL2]⟩
      · exact ⟨1, by simp [isEmptyVertex_iff, placeAt_apply, l2, lataC7ThreeL2]⟩
    refine .moveOpp ⟨by simp, hex2⟩ fun r2 k2 hr2 hk2 => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk2
    obtain ⟨rfl, _⟩ := hk2
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hr2_ne : r2 ≠ 0 ∧ r2 ≠ r ∧ r2 ≠ l2 := by
      refine ⟨fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1.symm] at hr2,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr2,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr2⟩
    set l3 := lataC7ThreeL3 r r2
    obtain ⟨r3_w, hr3_w⟩ := exists_not_mem_five_fin7 0 r l2 r2 l3
    have hsp_w := checkC7Three_spec r r2 r3_w hr hr2_ne hr3_w
    have hl3_ne : l3 ≠ 0 ∧ l3 ≠ r ∧ l3 ≠ l2 ∧ l3 ≠ r2 := hsp_w.2.1
    have hl3_emp : IsEmptyVertex (placeAt (placeAt (fun _ => 0) 0 1) l2 1)
        (placeAt (placeAt (fun _ => 0) r 1) r2 1) l3 := by
      simp [isEmptyVertex_iff, placeAt_apply, hl3_ne.1, hl3_ne.2.1, hl3_ne.2.2.1, hl3_ne.2.2.2]
    refine .moveOwn l3 1 hl3_emp (by simp [legalTroops_true_iff]) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    have hr3_w_emp : IsEmptyVertex (placeAt (placeAt (placeAt (fun _ => 0) 0 1) l2 1) l3 1)
        (placeAt (placeAt (fun _ => 0) r 1) r2 1) r3_w := by
      simp [isEmptyVertex_iff, placeAt_apply, hr3_w.1, hr3_w.2.1, hr3_w.2.2.1, hr3_w.2.2.2.1,
        hr3_w.2.2.2.2]
    refine .moveOpp ⟨by simp, r3_w, hr3_w_emp⟩
      fun r3 k3 hr3 hk3 => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_true_iff] at hk3
    obtain ⟨rfl, _⟩ := hk3
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj, Nat.sub_self]
    have hr3_ne : r3 ≠ 0 ∧ r3 ≠ r ∧ r3 ≠ l2 ∧ r3 ≠ r2 ∧ r3 ≠ l3 := by
      refine ⟨fun h => by
          subst h; simp [isEmptyVertex_iff, placeAt_apply, hl2_ne.1.symm, hl3_ne.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hr2_ne.2.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply, hl3_ne.2.2.1.symm] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr3,
        fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hr3⟩
    have hsp := checkC7Three_spec r r2 r3 hr hr2_ne hr3_ne
    refine .pass (fun ⟨h, _⟩ => by simp at h)
      (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
    have hb0 : (0 : ℕ).testBit (0 : Fin 7).val = false := rfl
    have hb_l2 : (0 ^^^ (1 <<< (0 : Fin 7).val)).testBit l2.val = false := by
      rw [testBit_xor_shift]; simp [hl2_ne.1]
    have hb_l3 : ((0 ^^^ (1 <<< (0 : Fin 7).val)) ^^^ (1 <<< l2.val)).testBit l3.val = false := by
      rw [testBit_xor_shift, testBit_xor_shift]
      simp [hl3_ne.1, Fin.val_ne_of_ne hl3_ne.2.2.1]
    have hb_r1 : (0 : ℕ).testBit r.val = false := by simp
    have hb_r2 : (0 ^^^ (1 <<< r.val)).testBit r2.val = false := by
      rw [testBit_xor_shift]; simp [Fin.val_ne_of_ne hr2_ne.2.1]
    have hb_r3 : ((0 ^^^ (1 <<< r.val)) ^^^ (1 <<< r2.val)).testBit r3.val = false := by
      rw [testBit_xor_shift, testBit_xor_shift]
      simp [Fin.val_ne_of_ne hr3_ne.2.1, Fin.val_ne_of_ne hr3_ne.2.2.2.1]
    rw [← maskToFun_zero 7, placeAt_maskToFun hb0, placeAt_maskToFun hb_l2,
      placeAt_maskToFun hb_l3, placeAt_maskToFun hb_r1, placeAt_maskToFun hb_r2,
      placeAt_maskToFun hb_r3]
    have hxor0 : ∀ x : ℕ, 0 ^^^ x = x := Nat.zero_xor
    simp only [hxor0]
    exact attackGoal_of_evalCycleAttack (n := 4) 8 .lata .lata true _ _ hsp.2.2
  have hr1_c : r1 = 1 ∨ r1 = 2 ∨ r1 = 3 ∨ r1 = 4 ∨ r1 = 5 ∨ r1 = 6 := by
    fin_cases r1 <;> simp_all
  rcases hr1_c with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h123 1 (Or.inl rfl)
  · exact h123 2 (Or.inr (Or.inl rfl))
  · exact h123 3 (Or.inr (Or.inr rfl))
  · exact cycle7_refl_goal (by decide) (h123 3 (Or.inr (Or.inr rfl)))
  · exact cycle7_refl_goal (by decide) (h123 2 (Or.inr (Or.inl rfl)))
  · exact cycle7_refl_goal (by decide) (h123 1 (Or.inl rfl))

/-- Half-board (`T = 3`) refutation of the Odd-Cycle Lemma on `C_7`. -/
theorem not_raj_drawingStrategy_microAggression_cycle7_three :
    ¬ HasMicroDrawingStrategy (SimpleGraph.cycleGraph 7) 3 3 .raj :=
  not_hasMicroDrawingStrategy_of_opp_winning lata_winningStrategy_microAggression_cycle7_three

end

end Papers.arxiv_2406_05742
