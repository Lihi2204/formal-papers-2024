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
public import Papers.arxiv_2406_05742.CyclesBase
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Papers.arxiv_2406_05742.MatchingsBase
import Mathlib.Tactic

/-!
# Short Cycles (`C_5` Strategies and Combined `lem:short-cycles-draw` Repair)

This module completes the formalization of Lemma `lem:short-cycles-draw` (Section 4.2 of
arXiv:2406.05742) by proving:

- `raj_drawingStrategy_cycle5`: Raj has a drawing strategy on `C_5` for all `T`.
- `lata_drawingStrategy_cycle5_of_ne_two`: Lata has a full drawing strategy on `C_5` for all
  `T ≠ 2` (complementing the `T = 2` counterexample `not_lata_drawingStrategy_cycle5_two_troops`
  in `CyclesBase`).
- `lata_territoryDrawingStrategy_cycle5`: Lata has a territory-only drawing strategy on `C_5` for
  all `T`.
- `short_cycles_draw_repaired`: combined sharp repair of `lem:short-cycles-draw` for `3 ≤ n ≤ 5`.
-/

namespace Papers.arxiv_2406_05742

public section

private theorem fin5_neg_one : (-1 : Fin 5) = 4 := rfl

private theorem fin5_sum_partition {a b c d e : Fin 5}
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e)
    (g : Fin 5 → ℕ) :
    (∑ x : Fin 5, g x) = g a + g b + g c + g d + g e := by
  have ha : a ∉ ({b, c, d, e} : Finset (Fin 5)) := by simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  have hb : b ∉ ({c, d, e} : Finset (Fin 5)) := by
    simp [h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]
  have hc : c ∉ ({d, e} : Finset (Fin 5)) := by simp [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1]
  have hd : d ∉ ({e} : Finset (Fin 5)) := by simp [h.2.2.2.2.2.2.2.2.2]
  have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
      Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hd, Finset.card_singleton]
    rfl
  rw [← huniv, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
    Finset.sum_insert hd, Finset.sum_singleton]
  omega

/-! ### Cycle `C_5`: Raj's Unconditional Drawing Strategy -/

private theorem attack_cycle5_raj_guard {T : ℕ} (hT : 3 ≤ T)
    (uR u1 uL w₁ w₂ : Fin 5) {f₁ f₂ : Fin 5 → ℕ}
    (hdist : uR ≠ u1 ∧ uR ≠ uL ∧ uR ≠ w₁ ∧ uR ≠ w₂ ∧ u1 ≠ uL ∧ u1 ≠ w₁ ∧ u1 ≠ w₂ ∧
      uL ≠ w₁ ∧ uL ≠ w₂ ∧ w₁ ≠ w₂)
    (hadj1 : f₁ w₁ = 0 ∨ w₁ = uR - 1 ∨ w₁ = uR + 1)
    (hadj2 : f₁ w₂ = 0 ∨ w₂ = uR - 1 ∨ w₂ = uR + 1)
    (hR : f₂ uR = T - 1) (hR1 : f₂ u1 ≤ 1) (hR0 : f₂ uL = 0 ∧ f₂ w₁ = 0 ∧ f₂ w₂ = 0)
    (hL0 : f₁ uR = 0 ∧ f₁ u1 = 0) (hLuL : f₁ uL ≤ T - 1)
    (hsumR : f₁ (uR - 1) + f₁ (uR + 1) ≤ T - 1)
    (hw1 : f₁ w₁ < T - 1) (hw2 : f₁ w₂ < T - 1) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 5)
      (fun a b => boardOutcome a b ≠ .lataWin) .raj fa f₁ f₂ := by
  have hall : ∀ v : Fin 5, v = uR ∨ v = u1 ∨ v = uL ∨ v = w₁ ∨ v = w₂ := by
    have ha : uR ∉ ({u1, uL, w₁, w₂} : Finset (Fin 5)) := by
      simp [hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1]
    have hb : u1 ∉ ({uL, w₁, w₂} : Finset (Fin 5)) := by
      simp [hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1]
    have hc : uL ∉ ({w₁, w₂} : Finset (Fin 5)) := by
      simp [hdist.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.1]
    have hd : w₁ ∉ ({w₂} : Finset (Fin 5)) := by simp [hdist.2.2.2.2.2.2.2.2.2]
    have huniv : ({uR, u1, uL, w₁, w₂} : Finset (Fin 5)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
        Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hd, Finset.card_singleton]
      rfl
    intro v
    have hv : v ∈ ({uR, u1, uL, w₁, w₂} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ v
    simpa using hv
  have hter : ∀ g : Fin 5 → ℕ, territories g =
      (if 0 < g uR then 1 else 0) + (if 0 < g u1 then 1 else 0) +
      (if 0 < g uL then 1 else 0) + (if 0 < g w₁ then 1 else 0) +
      (if 0 < g w₂ then 1 else 0) := fun g => by
    rw [territories_eq_sum_ite]
    exact fin5_sum_partition hdist (fun x => if 0 < g x then 1 else 0)
  have htr : ∀ g : Fin 5 → ℕ, totalTroops g = g uR + g u1 + g uL + g w₁ + g w₂ := fun g =>
    fin5_sum_partition hdist g
  suffices hmain : ∀ (k : ℕ) (a b : Fin 5 → ℕ) (t : Player),
      (if 0 < a w₁ then 1 else 0) + (if 0 < a w₂ then 1 else 0) +
        (if 0 < b u1 then 1 else 0) + (if 0 < a uL then 1 else 0) = k →
      (a w₁ = 0 ∨ w₁ = uR - 1 ∨ w₁ = uR + 1) →
      (a w₂ = 0 ∨ w₂ = uR - 1 ∨ w₂ = uR + 1) →
      b uR = T - 1 → b u1 ≤ 1 → b uL = 0 → b w₁ = 0 → b w₂ = 0 →
      a uR = 0 → a u1 = 0 → a uL ≤ T - 1 →
      a (uR - 1) + a (uR + 1) ≤ T - 1 → a w₁ < T - 1 → a w₂ < T - 1 →
      AttackGoal (SimpleGraph.cycleGraph 5)
        (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .lataWin) .raj t a b by
    exact hmain _ f₁ f₂ fa rfl hadj1 hadj2 hR hR1 hR0.1 hR0.2.1 hR0.2.2 hL0.1 hL0.2 hLuL hsumR
      hw1 hw2
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b t hk ha1_adj ha2_adj hbR hb1 hbL hbw1 hbw2 haR ha1 haL hsum ha1' ha2'
    have hL_only_u1 : ∀ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v → v = u1 := by
      intro v hv
      rw [isVulnerableTo_cycle_iff] at hv
      rcases hall v with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
    have hR_vuln_w : ∀ w, (w = uR - 1 ∨ w = uR + 1) → 0 < a w → a w < T - 1 →
        IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b w := by
      intro w hadj hpos hlt
      rw [isVulnerableTo_cycle_iff]
      refine ⟨hpos, ?_⟩
      rcases hadj with rfl | rfl
      · have h2 : uR - 1 + 1 = uR := by abel
        rw [h2]; omega
      · have h1 : uR + 1 - 1 = uR := by abel
        rw [h1]; omega
    have hstep_raj : (∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v) →
        AttackGoal (SimpleGraph.cycleGraph 5) (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .lataWin)
          .raj .raj a b := by
      intro hR_ex
      by_cases haw1 : 0 < a w₁
      · have hadj : w₁ = uR - 1 ∨ w₁ = uR + 1 := ha1_adj.resolve_left (by omega)
        refine .moveOwn w₁ (hR_vuln_w w₁ hadj haw1 ha1') ?_
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        refine ih _ ?_ (clearAt a w₁) b .lata rfl
          (Or.inl (by simp))
          (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2.symm]; exact ha2_adj)
          hbR hb1 hbL hbw1 hbw2
          (by rw [clearAt_of_ne _ hdist.2.2.1]; exact haR)
          (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.1]; exact ha1)
          (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.1]; exact haL)
          (by
            have h1 : clearAt a w₁ (uR - 1) ≤ a (uR - 1) := by
              by_cases h : uR - 1 = w₁ <;> simp [clearAt_apply, h]
            have h2 : clearAt a w₁ (uR + 1) ≤ a (uR + 1) := by
              by_cases h : uR + 1 = w₁ <;> simp [clearAt_apply, h]
            omega)
          (by simp; omega)
          (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2.symm]; exact ha2')
        rw [clearAt_self, clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2.symm,
          clearAt_of_ne _ hdist.2.2.2.2.2.2.2.1]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        simp only [haw1, ↓reduceIte] at hk; omega
      · by_cases haw2 : 0 < a w₂
        · have hadj : w₂ = uR - 1 ∨ w₂ = uR + 1 := ha2_adj.resolve_left (by omega)
          refine .moveOwn w₂ (hR_vuln_w w₂ hadj haw2 ha2') ?_
          simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
          refine ih _ ?_ (clearAt a w₂) b .lata rfl
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2]; exact ha1_adj)
            (Or.inl (by simp))
            hbR hb1 hbL hbw1 hbw2
            (by rw [clearAt_of_ne _ hdist.2.2.2.1]; exact haR)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.1]; exact ha1)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.1]; exact haL)
            (by
              have h1 : clearAt a w₂ (uR - 1) ≤ a (uR - 1) := by
                by_cases h : uR - 1 = w₂ <;> simp [clearAt_apply, h]
              have h2 : clearAt a w₂ (uR + 1) ≤ a (uR + 1) := by
                by_cases h : uR + 1 = w₂ <;> simp [clearAt_apply, h]
              omega)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2]; exact ha1')
            (by simp; omega)
          rw [clearAt_self, clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.2,
            clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.1]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          simp only [haw2, ↓reduceIte] at hk; omega
        · obtain ⟨v, hv⟩ := hR_ex
          have hvuL : v = uL := by
            rw [isVulnerableTo_cycle_iff] at hv
            rcases hall v with rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          subst v
          have hauL_pos : 0 < a uL := by rw [isVulnerableTo_cycle_iff] at hv; exact hv.1
          refine .moveOwn uL hv ?_
          simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
          refine ih _ ?_ (clearAt a uL) b .lata rfl
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.1.symm]; exact ha1_adj)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.1.symm]; exact ha2_adj)
            hbR hb1 hbL hbw1 hbw2
            (by rw [clearAt_of_ne _ hdist.2.1]; exact haR)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.1]; exact ha1)
            (by simp)
            (by
              have h1 : clearAt a uL (uR - 1) ≤ a (uR - 1) := by
                by_cases h : uR - 1 = uL <;> simp [clearAt_apply, h]
              have h2 : clearAt a uL (uR + 1) ≤ a (uR + 1) := by
                by_cases h : uR + 1 = uL <;> simp [clearAt_apply, h]
              omega)
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.1.symm]; exact ha1')
            (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.1.symm]; exact ha2')
          rw [clearAt_self, clearAt_of_ne _ hdist.2.2.2.2.2.2.2.1.symm,
            clearAt_of_ne _ hdist.2.2.2.2.2.2.2.2.1.symm]
          simp only [Nat.lt_irrefl, ↓reduceIte]
          simp only [hauL_pos, ↓reduceIte] at hk; omega
    have hstep_lata : (∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v) →
        AttackGoal (SimpleGraph.cycleGraph 5) (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .lataWin)
          .raj .lata a b := by
      intro hL
      refine .moveOpp hL fun v hv => ?_
      have hvu1 : v = u1 := hL_only_u1 v hv
      subst v
      have hbu1_pos : 0 < b u1 := by rw [isVulnerableTo_cycle_iff] at hv; exact hv.1
      simp only [Player.other_raj, applyAttackLata_lata, applyAttackRaj_lata]
      refine ih _ ?_ a (clearAt b u1) .raj rfl ha1_adj ha2_adj
        (by rw [clearAt_of_ne _ hdist.1]; exact hbR)
        (by simp)
        (by rw [clearAt_of_ne _ hdist.2.2.2.2.1.symm]; exact hbL)
        (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.1.symm]; exact hbw1)
        (by rw [clearAt_of_ne _ hdist.2.2.2.2.2.2.1.symm]; exact hbw2)
        haR ha1 haL hsum ha1' ha2'
      simp only [clearAt_self, Nat.lt_irrefl, ↓reduceIte]
      simp only [hbu1_pos, ↓reduceIte] at hk; omega
    have hdone : (∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v) →
        (∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v) →
        boardOutcome a b ≠ .lataWin := by
      intro _ hR_no
      have haw10 : a w₁ = 0 := by
        rcases ha1_adj with h0 | hadj
        · exact h0
        · by_contra hne; exact hR_no w₁ (hR_vuln_w w₁ hadj (by omega) ha1')
      have haw20 : a w₂ = 0 := by
        rcases ha2_adj with h0 | hadj
        · exact h0
        · by_contra hne; exact hR_no w₂ (hR_vuln_w w₂ hadj (by omega) ha2')
      simp only [boardOutcome_eq_ite, hter a, hter b, htr a, htr b, hbR, hbL, hbw1, hbw2, haR, ha1,
        haw10, haw20, Nat.lt_irrefl, ↓reduceIte, add_zero, zero_add]
      split_ifs <;> first | decide | omega
    cases t
    · by_cases hL : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v
      · exact hstep_lata hL
      · push Not at hL
        by_cases hR_ex : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v
        · exact .pass hL hR_ex (hstep_raj hR_ex)
        · push Not at hR_ex; exact .done hL hR_ex (hdone hL hR_ex)
    · by_cases hR_ex : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v
      · exact hstep_raj hR_ex
      · push Not at hR_ex
        by_cases hL : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v
        · exact .pass hR_ex hL (hstep_lata hL)
        · push Not at hL; exact .done hL hR_ex (hdone hL hR_ex)

/-- Raj has a drawing strategy on the 5-cycle `C_5` for every troop budget `T`
(Lemma `lem:short-cycles-draw`, Raj case on `C_5`). -/
theorem raj_drawingStrategy_cycle5 (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 5) T T .raj := by
  by_cases hT0 : T = 0
  · subst hT0; exact cycle_zero_troops .raj
  · by_cases hT1 : T = 1
    · subst hT1
      refine .moveOpp ⟨by simp, 0, rfl, rfl⟩ fun u a _ ha => ?_
      simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
      have ha1 : a = 1 := by omega
      subst a
      simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata, Nat.sub_self]
      have h0 : PlacementGoal (SimpleGraph.cycleGraph 5) false
          (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .lataWin) .raj .raj none false
          (placeAt (fun _ => 0) 0 1) (fun _ => 0) 0 1 := by
        refine .moveOwn (2 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hv; fin_cases v <;> simp [placeAt_apply,
          fin5_neg_one] at hv
        · rw [isVulnerableTo_cycle_iff] at hv; fin_cases v <;> simp [placeAt_apply,
          fin5_neg_one] at hv
        · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, placeAt_apply]
      have htr := h0.iso_transfer (cycleRotIso 5 u)
      rw [placeAt_zero_comp_rot] at htr
      exact htr.mono fun g₁ g₂ hg => by
        rwa [boardOutcome_comp_relIso (cycleRotIso 5 u) g₁ g₂] at hg
    · by_cases hT2 : T = 2
      · subst hT2
        exact raj_winningStrategy_cycle5_two_troops.mono fun a b h => by rw [h]; decide
      · have hT3 : 3 ≤ T := by omega
        refine .moveOpp ⟨by simp; omega, 0, rfl, rfl⟩ fun u a _ ha => ?_
        simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
        simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata]
        have h0 : PlacementGoal (SimpleGraph.cycleGraph 5) false
            (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .lataWin) .raj .raj none false
            (placeAt (fun _ => 0) 0 a) (fun _ => 0) (T - a) T := by
          by_cases haT : a = T
          · subst a
            refine .moveOwn (2 : Fin 5) T (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj, Nat.sub_self]
            refine .pass (fun ⟨h, _⟩ => by simp at h)
              (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
            refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
            · rw [isVulnerableTo_cycle_iff] at hv
              fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
            · rw [isVulnerableTo_cycle_iff] at hv
              fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
            · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, placeAt_apply,
              show 0 < T by omega]
          · refine .moveOwn (1 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
              (by simp [legalTroops_false_iff]; omega) ?_
            simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
              applyBudgetRaj_raj]
            refine .moveOpp ⟨by simp; omega, 2,
                by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun u2 b hu2 hb => ?_
            simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hb
            simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
              applyBudgetLata_lata, applyBudgetRaj_lata]
            have hu2_ne0 : u2 ≠ 0 := fun h => by
              subst h; simp [isEmptyVertex_iff, placeAt_apply] at hu2; omega
            have hu2_ne1 : u2 ≠ 1 := fun h => by subst h; simp [isEmptyVertex_iff,
              placeAt_apply] at hu2
            have hu2_cases : u2 = 2 ∨ u2 = 3 ∨ u2 = 4 := by fin_cases u2 <;> simp_all
            rcases hu2_cases with rfl | rfl | rfl
            · by_cases ha1 : a = 1
              · subst a
                refine .moveOwn (4 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
                  (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                by_cases hbT : b = T - 1
                · subst b
                  rw [Nat.sub_self]
                  refine .pass (fun ⟨h, _⟩ => by simp at h)
                    (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                  exact attack_cycle5_raj_guard hT3 4 1 2 0 3 (by decide)
                    (Or.inr (by decide)) (Or.inr (by decide))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp) (by simp [placeAt_apply]; omega)
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega) _
                · refine .moveOpp ⟨by simp; omega, 3,
                      by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun u3 c hu3 hc => ?_
                  simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
                  have hu3_3 : u3 = 3 := by
                    fin_cases u3 <;> simp [isEmptyVertex_iff, placeAt_apply] at hu3 ⊢ <;> omega
                  subst u3
                  simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                    applyBudgetLata_lata, applyBudgetRaj_lata]
                  have hfull : ∀ rem, ¬ CanPlace
                      (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 1) 2 b) 3 c)
                      (placeAt (placeAt (fun _ => 0) 1 1) 4 (T - 1)) rem := by
                    intro rem ⟨_, w, hw⟩
                    fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw <;> omega
                  refine .pass (hfull _) (.toAttack (hfull _) ?_)
                  exact attack_cycle5_raj_guard hT3 4 1 2 0 3 (by decide)
                    (Or.inr (by decide)) (Or.inr (by decide))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                    (by simp [placeAt_apply]; omega) (by simp; omega) _
              · refine .moveOwn (3 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
                  (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                by_cases hab : a + b = T
                · have hsub : T - a - b = 0 := by omega
                  rw [hsub]
                  refine .pass (fun ⟨h, _⟩ => by simp at h)
                    (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                  exact attack_cycle5_raj_guard hT3 3 1 0 2 4 (by decide)
                    (Or.inr (by decide)) (Or.inr (by decide))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                    (by simp; omega) (by simp [placeAt_apply]; omega) _
                · refine .moveOpp ⟨by simp; omega, 4,
                      by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun u3 c hu3 hc => ?_
                  simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
                  have hu3_4 : u3 = 4 := by
                    fin_cases u3 <;> simp [isEmptyVertex_iff, placeAt_apply] at hu3 ⊢ <;> omega
                  subst u3
                  simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                    applyBudgetLata_lata, applyBudgetRaj_lata]
                  have hfull : ∀ rem, ¬ CanPlace
                      (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 a) 2 b) 4 c)
                      (placeAt (placeAt (fun _ => 0) 1 1) 3 (T - 1)) rem := by
                    intro rem ⟨_, w, hw⟩
                    fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw <;> omega
                  refine .pass (hfull _) (.toAttack (hfull _) ?_)
                  exact attack_cycle5_raj_guard hT3 3 1 0 2 4 (by decide)
                    (Or.inr (by decide)) (Or.inr (by decide))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                    (by simp [placeAt_apply]; omega) (by simp; omega) _
            · by_cases hab : a + b = T
              · refine .moveOwn (2 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
                  (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                have hsub : T - a - b = 0 := by omega
                rw [hsub]
                refine .pass (fun ⟨h, _⟩ => by simp at h)
                  (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                by_cases ha1 : a = 1
                · have hbT : b = T - 1 := by omega
                  subst a; subst b
                  refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
                  · rw [isVulnerableTo_cycle_iff] at hv
                    fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
                  · rw [isVulnerableTo_cycle_iff] at hv
                    fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
                  · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, placeAt_apply,
                    show 0 < T - 1 by omega]
                · exact attack_cycle5_raj_guard hT3 2 1 0 3 4 (by decide)
                    (Or.inr (by decide)) (Or.inl (by simp [placeAt_apply]))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                    (by simp; omega) (by simp [placeAt_apply]; omega) _
              · refine .moveOwn (4 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
                  (by simp [legalTroops_false_iff]; omega) ?_
                simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                  applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
                refine .moveOpp ⟨by simp; omega, 2,
                    by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun u3 c hu3 hc => ?_
                simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
                have hu3_2 : u3 = 2 := by
                  fin_cases u3 <;> simp [isEmptyVertex_iff, placeAt_apply] at hu3 ⊢ <;> omega
                subst u3
                simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata]
                have hfull : ∀ rem, ¬ CanPlace
                    (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 a) 3 b) 2 c)
                    (placeAt (placeAt (fun _ => 0) 1 1) 4 (T - 1)) rem := by
                  intro rem ⟨_, w, hw⟩
                  fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw <;> omega
                refine .pass (hfull _) (.toAttack (hfull _) ?_)
                exact attack_cycle5_raj_guard hT3 4 1 2 0 3 (by decide)
                  (Or.inr (by decide)) (Or.inr (by decide))
                  (by simp) (by simp [placeAt_apply])
                  ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                  ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                  (by simp; omega) (by simp [placeAt_apply]; omega)
                  (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega) _
            · refine .moveOwn (3 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
                (by simp [legalTroops_false_iff]; omega) ?_
              simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj,
                applyBudgetLata_raj, applyBudgetRaj_raj, Nat.sub_self]
              by_cases hab : a + b = T
              · have hsub : T - a - b = 0 := by omega
                rw [hsub]
                refine .pass (fun ⟨h, _⟩ => by simp at h)
                  (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
                by_cases ha1 : a = 1
                · have hbT : b = T - 1 := by omega
                  subst a; subst b
                  refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
                  · rw [isVulnerableTo_cycle_iff] at hv
                    fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
                  · rw [isVulnerableTo_cycle_iff] at hv
                    fin_cases v <;> simp [placeAt_apply, fin5_neg_one] at hv
                  · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, placeAt_apply,
                    show 0 < T - 1 by omega]
                · exact attack_cycle5_raj_guard hT3 3 1 0 2 4 (by decide)
                    (Or.inr (by decide)) (Or.inr (by decide))
                    (by simp) (by simp [placeAt_apply])
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                    (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                    (by simp [placeAt_apply]; omega) (by simp; omega) _
              · refine .moveOpp ⟨by simp; omega, 2,
                    by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun u3 c hu3 hc => ?_
                simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hc
                have hu3_2 : u3 = 2 := by
                  fin_cases u3 <;> simp [isEmptyVertex_iff, placeAt_apply] at hu3 ⊢ <;> omega
                subst u3
                simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata,
                  applyBudgetLata_lata, applyBudgetRaj_lata]
                have hfull : ∀ rem, ¬ CanPlace
                    (placeAt (placeAt (placeAt (fun _ : Fin 5 => 0) 0 a) 4 b) 2 c)
                    (placeAt (placeAt (fun _ => 0) 1 1) 3 (T - 1)) rem := by
                  intro rem ⟨_, w, hw⟩
                  fin_cases w <;> simp [isEmptyVertex_iff, placeAt_apply] at hw <;> omega
                refine .pass (hfull _) (.toAttack (hfull _) ?_)
                exact attack_cycle5_raj_guard hT3 3 1 0 2 4 (by decide)
                  (Or.inr (by decide)) (Or.inr (by decide))
                  (by simp) (by simp [placeAt_apply])
                  ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp [placeAt_apply]⟩
                  ⟨by simp [placeAt_apply], by simp [placeAt_apply]⟩
                  (by simp [placeAt_apply]; omega) (by simp [placeAt_apply]; omega)
                  (by simp; omega) (by simp [placeAt_apply]; omega) _
        have htr := h0.iso_transfer (cycleRotIso 5 u)
        rw [placeAt_zero_comp_rot] at htr
        exact htr.mono fun g₁ g₂ hg => by
          rwa [boardOutcome_comp_relIso (cycleRotIso 5 u) g₁ g₂] at hg

/-! ### Cycle `C_5`: Lata's Repaired Drawing Strategy (`T ≠ 2`) and Territory Draw (all `T`) -/

private theorem attack_cycle5_lata_guard {T : ℕ} (hT : 3 ≤ T)
    (f₁ f₂ : Fin 5 → ℕ)
    (hL3 : f₁ 3 = T - 1) (hL0 : f₁ 0 ≤ 1)
    (hL_rest : f₁ 1 = 0 ∧ f₁ 2 = 0 ∧ f₁ 4 = 0)
    (hR_rest : f₂ 3 = 0 ∧ f₂ 0 = 0)
    (hR1 : f₂ 1 ≤ T - 1) (hsum3 : f₂ 2 + f₂ 4 ≤ T - 1)
    (hw2 : f₂ 2 < T - 1) (hw4 : f₂ 4 < T - 1) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 5)
      (fun a b => boardOutcome a b ≠ .rajWin) .lata fa f₁ f₂ := by
  suffices hmain : ∀ (k : ℕ) (a b : Fin 5 → ℕ) (t : Player),
      (if 0 < b 2 then 1 else 0) + (if 0 < b 4 then 1 else 0) +
        (if 0 < a 0 then 1 else 0) + (if 0 < b 1 then 1 else 0) = k →
      a 3 = T - 1 → a 0 ≤ 1 → a 1 = 0 → a 2 = 0 → a 4 = 0 →
      b 3 = 0 → b 0 = 0 → b 1 ≤ T - 1 → b 2 + b 4 ≤ T - 1 →
      b 2 < T - 1 → b 4 < T - 1 →
      AttackGoal (SimpleGraph.cycleGraph 5)
        (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin) .lata t a b by
    exact hmain _ f₁ f₂ fa rfl hL3 hL0 hL_rest.1 hL_rest.2.1 hL_rest.2.2 hR_rest.1 hR_rest.2
      hR1 hsum3 hw2 hw4
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b t hk ha3 ha0 ha1 ha2 ha4 hb3 hb0 hb1 hsum hb2' hb4'
    have hR_only_0 : ∀ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v → v = 0 := by
      intro v hv
      rw [isVulnerableTo_cycle_iff] at hv
      fin_cases v <;> simp [fin5_neg_one] at hv ⊢ <;> omega
    have hstep_lata : (∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v) →
        AttackGoal (SimpleGraph.cycleGraph 5) (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin)
          .lata .lata a b := by
      intro hL_ex
      by_cases hbw2 : 0 < b 2
      · have hv : IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b 2 := by
          rw [isVulnerableTo_cycle_iff]; simp; omega
        refine .moveOwn 2 hv ?_
        simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
        refine ih _ ?_ a (clearAt b 2) .raj rfl ha3 ha0 ha1 ha2 ha4
          (by simp [clearAt_apply, hb3]) (by simp [clearAt_apply, hb0])
          (by simp [clearAt_apply, hb1]) (by simp [clearAt_apply]; omega)
          (by simp; omega) (by simp [clearAt_apply, hb4'])
        simp [clearAt_apply]
        simp only [hbw2, ↓reduceIte] at hk; omega
      · by_cases hbw4 : 0 < b 4
        · have hv : IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b 4 := by
            rw [isVulnerableTo_cycle_iff]; simp; omega
          refine .moveOwn 4 hv ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          refine ih _ ?_ a (clearAt b 4) .raj rfl ha3 ha0 ha1 ha2 ha4
            (by simp [clearAt_apply, hb3]) (by simp [clearAt_apply, hb0])
            (by simp [clearAt_apply, hb1]) (by simp [clearAt_apply]; omega)
            (by simp [clearAt_apply, hb2']) (by simp; omega)
          simp [clearAt_apply]
          simp only [hbw4, ↓reduceIte] at hk; omega
        · obtain ⟨v, hv⟩ := hL_ex
          have hv1 : v = 1 := by
            rw [isVulnerableTo_cycle_iff] at hv
            fin_cases v <;> simp [fin5_neg_one] at hv ⊢ <;> omega
          subst hv1
          have hb1_pos : 0 < b 1 := by rw [isVulnerableTo_cycle_iff] at hv; exact hv.1
          refine .moveOwn 1 hv ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          refine ih _ ?_ a (clearAt b 1) .raj rfl ha3 ha0 ha1 ha2 ha4
            (by simp [clearAt_apply, hb3]) (by simp [clearAt_apply, hb0])
            (by simp) (by simp [clearAt_apply]; omega)
            (by simp [clearAt_apply, hb2']) (by simp [clearAt_apply, hb4'])
          simp [clearAt_apply]
          simp only [hb1_pos, ↓reduceIte] at hk; omega
    have hstep_raj : (∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v) →
        AttackGoal (SimpleGraph.cycleGraph 5) (fun g₁ g₂ => boardOutcome g₁ g₂ ≠ .rajWin)
          .lata .raj a b := by
      intro hR
      refine .moveOpp hR fun v hv => ?_
      have hv0 : v = 0 := hR_only_0 v hv
      subst hv0
      have ha0_pos : 0 < a 0 := by rw [isVulnerableTo_cycle_iff] at hv; exact hv.1
      simp only [Player.other_lata, applyAttackLata_raj, applyAttackRaj_raj]
      refine ih _ ?_ (clearAt a 0) b .lata rfl
        (by simp [clearAt_apply, ha3]) (by simp)
        (by simp [clearAt_apply, ha1]) (by simp [clearAt_apply, ha2])
        (by simp [clearAt_apply, ha4]) hb3 hb0 hb1 hsum hb2' hb4'
      simp
      simp only [ha0_pos, ↓reduceIte] at hk; omega
    have hdone : (∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v) →
        (∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v) →
        boardOutcome a b ≠ .rajWin := by
      intro hL_no _
      have hb20 : b 2 = 0 := by
        by_contra hne
        exact hL_no 2 (by rw [isVulnerableTo_cycle_iff]; simp; omega)
      have hb40 : b 4 = 0 := by
        by_contra hne
        exact hL_no 4 (by rw [isVulnerableTo_cycle_iff]; simp; omega)
      simp only [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, ha3, ha1, ha2, ha4, hb3,
        hb0, hb20, hb40, Nat.lt_irrefl, ↓reduceIte, add_zero, zero_add]
      split_ifs <;> first | decide | omega
    cases t
    · by_cases hL_ex : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v
      · exact hstep_lata hL_ex
      · push Not at hL_ex
        by_cases hR : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v
        · exact .pass hL_ex hR (hstep_raj hR)
        · push Not at hR; exact .done hL_ex hR (hdone hL_ex hR)
    · by_cases hR : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj a b v
      · exact hstep_raj hR
      · push Not at hR
        by_cases hL_ex : ∃ v, IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata a b v
        · exact .pass hR hL_ex (hstep_lata hL_ex)
        · push Not at hL_ex; exact .done hL_ex hR (hdone hL_ex hR)

private theorem attack_cycle5_lata_main {T : ℕ} (hT : 3 ≤ T) (f₂ : Fin 5 → ℕ)
    (h0 : f₂ 0 = 0) (h3 : f₂ 3 = 0) (hsum : f₂ 1 + f₂ 2 + f₂ 4 ≤ T)
    (hpos : 1 ≤ f₂ 1 ∨ 1 ≤ f₂ 2) (h12 : f₂ 1 ≤ T - 1 ∧ f₂ 2 ≤ T - 1) :
    AttackGoal (SimpleGraph.cycleGraph 5) (fun a b => boardOutcome a b ≠ .rajWin)
      .lata .lata (placeAt (placeAt (fun _ => 0) 0 1) 3 (T - 1)) f₂ := by
  set f₁ : Fin 5 → ℕ := placeAt (placeAt (fun _ => 0) 0 1) 3 (T - 1)
  have hf1_0 : f₁ 0 = 1 := by simp [f₁, placeAt_apply]
  have hf1_3 : f₁ 3 = T - 1 := by simp [f₁]
  have hf1_1 : f₁ 1 = 0 := by simp [f₁, placeAt_apply]
  have hf1_2 : f₁ 2 = 0 := by simp [f₁, placeAt_apply]
  have hf1_4 : f₁ 4 = 0 := by simp [f₁, placeAt_apply]
  by_cases h4 : 0 < f₂ 4
  · have hv4 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata f₁ f₂ 4 := by
      rw [isVulnerableTo_cycle_iff]; simp [hf1_3, hf1_0]; omega
    refine .moveOwn 4 hv4 ?_
    simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
    by_cases h2T : f₂ 2 = T - 1
    · have h10 : f₂ 1 = 0 := by omega
      refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;>
          simp [clearAt_apply, fin5_neg_one, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, h0, h3, h10,
            h2T] at hv
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;>
          simp [clearAt_apply, fin5_neg_one, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, h0, h3, h10,
            h2T] at hv
      · simp [boardOutcome_eq_ite, territories_fin5, clearAt_apply, hf1_0, hf1_1, hf1_2, hf1_3,
        hf1_4, h0, h3, h10, h2T, show 0 < T - 1 by omega]
    · exact attack_cycle5_lata_guard hT f₁ (clearAt f₂ 4) hf1_3 (by omega)
        ⟨hf1_1, hf1_2, hf1_4⟩ ⟨by simp [clearAt_apply, h3], by simp [clearAt_apply, h0]⟩
        (by simp [clearAt_apply]; omega) (by simp [clearAt_apply]; omega)
        (by simp [clearAt_apply]; omega) (by simp; omega) .raj
  · have h40 : f₂ 4 = 0 := by omega
    by_cases h2T : f₂ 2 = T - 1
    · have h1le : f₂ 1 ≤ 1 := by omega
      refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;>
          simp [fin5_neg_one, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, h0, h3, h40, h2T] at hv; omega
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;>
          simp [fin5_neg_one, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, h0, h3, h40, h2T] at hv; omega
      · by_cases h10 : f₂ 1 = 0
        · simp [boardOutcome_eq_ite, territories_fin5, hf1_0, hf1_1, hf1_2, hf1_3, hf1_4, h0, h3,
          h40, h2T, h10, show 0 < T - 1 by omega]
        · have h11 : f₂ 1 = 1 := by omega
          simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, hf1_0, hf1_1, hf1_2, hf1_3,
            hf1_4, h0, h3, h40, h2T, h11, show 0 < T - 1 by omega]
    · exact attack_cycle5_lata_guard hT f₁ f₂ hf1_3 (by omega)
        ⟨hf1_1, hf1_2, hf1_4⟩ ⟨h3, h0⟩ (by omega) (by omega) (by omega) (by omega) .lata

/-- Lata has a drawing strategy on the 5-cycle `C_5` for every troop budget `T ≠ 2`
(sharp repair of Lemma `lem:short-cycles-draw` for Lata on `C_5`). -/
theorem lata_drawingStrategy_cycle5_of_ne_two {T : ℕ} (hT : T ≠ 2) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 5) T T .lata := by
  by_cases hT0 : T = 0
  · subst hT0; exact cycle_zero_troops .lata
  · by_cases hT1 : T = 1
    · subst hT1
      refine .moveOwn (0 : Fin 5) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]) ?_
      simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata, Nat.sub_self]
      refine .moveOpp ⟨by simp, 1, by simp [isEmptyVertex_iff,
        placeAt_apply]⟩
        fun v k hv hk => ?_
      simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
      have hk1 : k = 1 := by omega
      subst k
      simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj, Nat.sub_self]
      refine .pass (fun ⟨h, _⟩ => by simp at h)
        (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
      have hv0 : v ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff] at hv
      refine .done (fun w hw => ?_) (fun w hw => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hw
        fin_cases v <;> fin_cases w <;> simp [placeAt_apply, fin5_neg_one] at hv0 hw
      · rw [isVulnerableTo_cycle_iff] at hw
        fin_cases v <;> fin_cases w <;> simp [placeAt_apply, fin5_neg_one] at hv0 hw
      · fin_cases v <;>
          simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, placeAt_apply] at hv0 ⊢
    · have hT3 : 3 ≤ T := by omega
      refine .moveOwn (0 : Fin 5) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]; omega) ?_
      simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata]
      refine .moveOpp ⟨by simp; omega, 1,
          by simp [isEmptyVertex_iff, placeAt_apply]⟩ fun v₁ r₁ hv₁ hr₁ => ?_
      simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₁
      simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj]
      have hv1_ne0 : v₁ ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff] at hv₁
      have hcase1 : PlacementGoal (SimpleGraph.cycleGraph 5) false
          (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .rajWin) .lata .lata none false
          (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) 1 r₁) (T - 1) (T - r₁) := by
        by_cases hrT : r₁ = T
        · subst r₁
          refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
          refine .moveOwn (4 : Fin 5) (T - 2) (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata]
          have hsub : T - 1 - 1 - (T - 2) = 0 := by omega
          rw [hsub]
          refine .pass (fun ⟨h, _⟩ => by simp at h)
            (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          have hv0 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
              (placeAt (placeAt (placeAt (fun _ => 0) 0 1) 3 1) 4 (T - 2))
              (placeAt (fun _ => 0) 1 T) 0 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin5_neg_one]; omega
          refine .moveOpp ⟨0, hv0⟩ fun w hw => ?_
          have hw0 : w = 0 := by
            rw [isVulnerableTo_cycle_iff] at hw
            fin_cases w <;> simp [placeAt_apply, fin5_neg_one] at hw ⊢
          subst w
          simp only [Player.other_lata, applyAttackLata_raj, applyAttackRaj_raj]
          refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hx
          · simp [boardOutcome_eq_ite, territories_fin5, clearAt_apply, placeAt_apply,
            show 0 < T - 2 by omega, show 0 < T by omega]
        · refine .moveOwn (3 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          exact placement_lata_done_first_attack (T := T)
            (Q := fun f₂ : Fin 5 → ℕ => f₂ 0 = 0 ∧ f₂ 3 = 0 ∧ 1 ≤ f₂ 1 ∧ f₂ 1 ≤ T - 1)
            (fun f₂ v k ⟨h0, h3, h1, h1le⟩ hv _ _ => by
              have hv0 : v ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hv
              have hv3 : v ≠ 3 := fun h => by
                subst h; simp [isEmptyVertex_iff] at hv; omega
              have hv1' : v ≠ 1 := fun h => by subst h; have := hv.2; omega
              exact ⟨by rw [placeAt_of_ne _ (Ne.symm hv0), h0],
                by rw [placeAt_of_ne _ (Ne.symm hv3), h3],
                by rw [placeAt_of_ne _ (Ne.symm hv1')]; exact h1,
                by rw [placeAt_of_ne _ (Ne.symm hv1')]; exact h1le⟩)
            (fun f₂ ⟨h0, h3, h1, h1le⟩ hle => by
              have hsum : f₂ 1 + f₂ 2 + f₂ 4 ≤ T := by rw [totalTroops_fin5] at hle; omega
              exact attack_cycle5_lata_main hT3 f₂ h0 h3 hsum (Or.inl h1) ⟨h1le, by omega⟩)
            (placeAt (fun _ => 0) 1 r₁) (T - r₁)
            ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp; omega,
              by simp; omega⟩
            (by simp [totalTroops_fin5, placeAt_apply]; omega)
            ⟨by omega, 2, by simp [isEmptyVertex_iff, placeAt_apply]⟩
      have hcase2 : PlacementGoal (SimpleGraph.cycleGraph 5) false
          (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .rajWin) .lata .lata none false
          (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) 2 r₁) (T - 1) (T - r₁) := by
        by_cases hrT : r₁ = T
        · subst r₁
          refine .moveOwn (4 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          refine .pass (fun ⟨h, _⟩ => by simp at h)
            (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
          refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply,
            fin5_neg_one] at hx
          · simp [boardOutcome_eq_ite, territories_fin5, placeAt_apply, show 0 < T - 1 by omega,
            show 0 < T by omega]
        · refine .moveOwn (3 : Fin 5) (T - 1) (by simp [isEmptyVertex_iff, placeAt_apply])
            (by simp [legalTroops_false_iff]; omega) ?_
          simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata,
            applyBudgetLata_lata, applyBudgetRaj_lata, Nat.sub_self]
          exact placement_lata_done_first_attack (T := T)
            (Q := fun f₂ : Fin 5 → ℕ => f₂ 0 = 0 ∧ f₂ 3 = 0 ∧ 1 ≤ f₂ 2 ∧ f₂ 2 ≤ T - 1)
            (fun f₂ v k ⟨h0, h3, h2, h2le⟩ hv _ _ => by
              have hv0 : v ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hv
              have hv3 : v ≠ 3 := fun h => by
                subst h; simp [isEmptyVertex_iff] at hv; omega
              have hv2' : v ≠ 2 := fun h => by subst h; have := hv.2; omega
              exact ⟨by rw [placeAt_of_ne _ (Ne.symm hv0), h0],
                by rw [placeAt_of_ne _ (Ne.symm hv3), h3],
                by rw [placeAt_of_ne _ (Ne.symm hv2')]; exact h2,
                by rw [placeAt_of_ne _ (Ne.symm hv2')]; exact h2le⟩)
            (fun f₂ ⟨h0, h3, h2, h2le⟩ hle => by
              have hsum : f₂ 1 + f₂ 2 + f₂ 4 ≤ T := by rw [totalTroops_fin5] at hle; omega
              exact attack_cycle5_lata_main hT3 f₂ h0 h3 hsum (Or.inr h2) ⟨by omega, h2le⟩)
            (placeAt (fun _ => 0) 2 r₁) (T - r₁)
            ⟨by simp [placeAt_apply], by simp [placeAt_apply], by simp; omega,
              by simp; omega⟩
            (by simp [totalTroops_fin5, placeAt_apply]; omega)
            ⟨by omega, 1, by simp [isEmptyVertex_iff, placeAt_apply]⟩
      have hv_cases : v₁ = 1 ∨ v₁ = 2 ∨ v₁ = 3 ∨ v₁ = 4 := by fin_cases v₁ <;> simp_all
      rcases hv_cases with rfl | rfl | rfl | rfl
      · exact hcase1
      · exact hcase2
      · have htr := hcase2.iso_transfer (cycleReflIso 5)
        rw [placeAt_comp_refl, placeAt_comp_refl] at htr
        have hneg0 : -(0 : Fin 5) = 0 := by decide
        have hneg2 : -(2 : Fin 5) = 3 := by decide
        rw [hneg0, hneg2] at htr
        exact htr.mono fun g₁ g₂ hg => by
          rwa [boardOutcome_comp_relIso (cycleReflIso 5) g₁ g₂] at hg
      · have htr := hcase1.iso_transfer (cycleReflIso 5)
        rw [placeAt_comp_refl, placeAt_comp_refl] at htr
        have hneg0 : -(0 : Fin 5) = 0 := by decide
        have hneg1 : -(1 : Fin 5) = 4 := by decide
        rw [hneg0, hneg1] at htr
        exact htr.mono fun g₁ g₂ hg => by
          rwa [boardOutcome_comp_relIso (cycleReflIso 5) g₁ g₂] at hg

/-- Lata has a territory-only drawing strategy on `C_5` for every troop budget `T`
(including `T = 2`, where Raj wins only on the total-troop tie-breaker). -/
theorem lata_territoryDrawingStrategy_cycle5 (T : ℕ) :
    HasTerritoryDrawingStrategy (SimpleGraph.cycleGraph 5) T T .lata := by
  by_cases hT2 : T = 2
  · subst hT2
    refine .moveOwn (0 : Fin 5) 1 ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    refine .moveOpp ⟨by simp, 1, by simp [isEmptyVertex_iff,
      placeAt_apply]⟩
      fun v₁ r₁ hv₁ hr₁ => ?_
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hr₁
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hv1_ne0 : v₁ ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff] at hv₁
    have hcase1 : PlacementGoal (SimpleGraph.cycleGraph 5) false (TerritoryDraw .lata)
        .lata .lata none false
        (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) 1 r₁) 1 (2 - r₁) := by
      by_cases hr2 : r₁ = 2
      · subst r₁
        refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        have hv0 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
            (placeAt (placeAt (fun _ => 0) 0 1) 3 1) (placeAt (fun _ => 0) 1 2) 0 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin5_neg_one]
        refine .moveOpp ⟨0, hv0⟩ fun w hw => ?_
        have hw0 : w = 0 := by
          rw [isVulnerableTo_cycle_iff] at hw; fin_cases w <;> simp [placeAt_apply,
            fin5_neg_one] at hw ⊢
        subst w
        simp only [Player.other_lata, applyAttackLata_raj, applyAttackRaj_raj]
        refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hx
          fin_cases x <;> simp [clearAt_apply, placeAt_apply] at hx
        · rw [isVulnerableTo_cycle_iff] at hx
          fin_cases x <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hx
        · simp [territoryDraw_lata_iff, territories_fin5, clearAt_apply, placeAt_apply]
      · have hr1 : r₁ = 1 := by omega
        subst r₁
        refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .moveOpp ⟨by simp, 2, by simp [isEmptyVertex_iff,
          placeAt_apply]⟩
          fun v₂ k hv₂ hk => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
        have hk1 : k = 1 := by omega
        subst k
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        have hv2_cases : v₂ = 2 ∨ v₂ = 4 := by
          fin_cases v₂ <;> simp [isEmptyVertex_iff, placeAt_apply] at hv₂ ⊢
        rcases hv2_cases with rfl | rfl
        · refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [placeAt_apply, fin5_neg_one] at hx
          · simp [territoryDraw_lata_iff, territories_fin5, placeAt_apply]
        · have hv4 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata
              (placeAt (placeAt (fun _ => 0) 0 1) 3 1)
              (placeAt (placeAt (fun _ => 0) 1 1) 4 1) 4 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]
          refine .moveOwn 4 hv4 ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hx
          · simp [territoryDraw_lata_iff, territories_fin5, clearAt_apply, placeAt_apply]
    have hcase2 : PlacementGoal (SimpleGraph.cycleGraph 5) false (TerritoryDraw .lata)
        .lata .lata none false
        (placeAt (fun _ => 0) 0 1) (placeAt (fun _ => 0) 2 r₁) 1 (2 - r₁) := by
      by_cases hr2 : r₁ = 2
      · subst r₁
        refine .moveOwn (4 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply] at hx
        · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply,
          fin5_neg_one] at hx
        · simp [territoryDraw_lata_iff, territories_fin5, placeAt_apply]
      · have hr1 : r₁ = 1 := by omega
        subst r₁
        refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
          (by simp [legalTroops_false_iff]) ?_
        simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
          applyBudgetRaj_lata, Nat.sub_self]
        refine .moveOpp ⟨by simp, 1, by simp [isEmptyVertex_iff,
          placeAt_apply]⟩
          fun v₂ k hv₂ hk => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
        have hk1 : k = 1 := by omega
        subst k
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj, Nat.sub_self]
        refine .pass (fun ⟨h, _⟩ => by simp at h)
          (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
        have hv2_cases : v₂ = 1 ∨ v₂ = 4 := by
          fin_cases v₂ <;> simp [isEmptyVertex_iff, placeAt_apply] at hv₂ ⊢
        rcases hv2_cases with rfl | rfl
        · refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx; fin_cases x <;> simp [placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [placeAt_apply, fin5_neg_one] at hx
          · simp [territoryDraw_lata_iff, territories_fin5, placeAt_apply]
        · have hv4 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata
              (placeAt (placeAt (fun _ => 0) 0 1) 3 1)
              (placeAt (placeAt (fun _ => 0) 2 1) 4 1) 4 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]
          refine .moveOwn 4 hv4 ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          refine .done (fun x hx => ?_) (fun x hx => ?_) ?_
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply] at hx
          · rw [isVulnerableTo_cycle_iff] at hx
            fin_cases x <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hx
          · simp [territoryDraw_lata_iff, territories_fin5, clearAt_apply, placeAt_apply]
    have hv_cases : v₁ = 1 ∨ v₁ = 2 ∨ v₁ = 3 ∨ v₁ = 4 := by fin_cases v₁ <;> simp_all
    rcases hv_cases with rfl | rfl | rfl | rfl
    · exact hcase1
    · exact hcase2
    · have htr := hcase2.iso_transfer (cycleReflIso 5)
      rw [placeAt_comp_refl, placeAt_comp_refl] at htr
      have hneg0 : -(0 : Fin 5) = 0 := by decide
      have hneg2 : -(2 : Fin 5) = 3 := by decide
      rw [hneg0, hneg2] at htr
      exact htr.mono fun g₁ g₂ hg =>
        (territoryDraw_comp_relIso (cycleReflIso 5) .lata g₁ g₂).mp hg
    · have htr := hcase1.iso_transfer (cycleReflIso 5)
      rw [placeAt_comp_refl, placeAt_comp_refl] at htr
      have hneg0 : -(0 : Fin 5) = 0 := by decide
      have hneg1 : -(1 : Fin 5) = 4 := by decide
      rw [hneg0, hneg1] at htr
      exact htr.mono fun g₁ g₂ hg =>
        (territoryDraw_comp_relIso (cycleReflIso 5) .lata g₁ g₂).mp hg
  · exact (lata_drawingStrategy_cycle5_of_ne_two hT2).mono fun f₁ f₂ h => by
      simp only [boardOutcome_eq_ite, Player.lossOutcome_lata, ne_eq] at h
      simp only [territoryDraw_lata_iff]
      by_contra hlt
      have h1 : territories f₁ < territories f₂ := by omega
      have h2 : ¬ territories f₂ < territories f₁ := by omega
      simp [h1, h2] at h

/-- Combined sharp repair of Lemma `lem:short-cycles-draw` (Section 4.2 of arXiv:2406.05742):
for every cycle `C_n` with `3 ≤ n ≤ 5` and every troop budget `T`:
1. Raj always has a drawing strategy;
2. Lata has a territory-only drawing strategy for all `T`, and a full drawing strategy (including
   the total-troop tie-breaker) whenever `¬ (n = 5 ∧ T = 2)`. -/
theorem short_cycles_draw_repaired {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph n) T T .raj ∧
      HasTerritoryDrawingStrategy (SimpleGraph.cycleGraph n) T T .lata ∧
      (¬ (n = 5 ∧ T = 2) → HasDrawingStrategy (SimpleGraph.cycleGraph n) T T .lata) := by
  have hn : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn with rfl | rfl | rfl
  · refine ⟨raj_drawingStrategy_cycle3 T, ?_, fun _ => lata_drawingStrategy_cycle3 T⟩
    exact (lata_drawingStrategy_cycle3 T).mono fun f₁ f₂ h => by
      simp only [boardOutcome_eq_ite, Player.lossOutcome_lata, ne_eq] at h
      simp only [territoryDraw_lata_iff]; by_contra hlt
      have h1 : territories f₁ < territories f₂ := by omega
      have h2 : ¬ territories f₂ < territories f₁ := by omega
      simp [h1, h2] at h
  · refine ⟨raj_drawingStrategy_cycle4 T, ?_, fun _ => lata_drawingStrategy_cycle4 T⟩
    exact (lata_drawingStrategy_cycle4 T).mono fun f₁ f₂ h => by
      simp only [boardOutcome_eq_ite, Player.lossOutcome_lata, ne_eq] at h
      simp only [territoryDraw_lata_iff]; by_contra hlt
      have h1 : territories f₁ < territories f₂ := by omega
      have h2 : ¬ territories f₂ < territories f₁ := by omega
      simp [h1, h2] at h
  · exact ⟨raj_drawingStrategy_cycle5 T, lata_territoryDrawingStrategy_cycle5 T,
      fun h => lata_drawingStrategy_cycle5_of_ne_two (fun h2 => h ⟨rfl, h2⟩)⟩

end

end Papers.arxiv_2406_05742
