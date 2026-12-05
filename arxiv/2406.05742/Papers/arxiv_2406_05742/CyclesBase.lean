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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Papers.arxiv_2406_05742.MatchingsBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Short Cycles Base (`C_3`, `C_4`, and `C_5` Counterexample at `T = 2`)

This module provides cycle automorphisms, neighbor-sum identities, post-exhaustion placement
helpers, unconditional drawing strategies for both Lata and Raj on `C_3` and `C_4` (all `T`), and
the Case-1 counterexample showing Raj wins `C_5` at `T = 2` under the total-troop tie-breaker.
-/

namespace Papers.arxiv_2406_05742

public section

/-! ### Cycle Graph Symmetries and Neighbor Sums -/

/-- Rotational automorphism `v ↦ v + o` of `SimpleGraph.cycleGraph n` (`[NeZero n]`). -/
def cycleRotIso (n : ℕ) [NeZero n] (o : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv :=
    { toFun := fun x => x + o
      invFun := fun x => x - o
      left_inv := fun x => add_sub_cancel_right x o
      right_inv := fun x => sub_add_cancel x o }
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.cycleGraph n).Adj (u + o) (v + o) ↔ (SimpleGraph.cycleGraph n).Adj u v
    simp only [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

/-- Reflection automorphism `v ↦ -v` of `SimpleGraph.cycleGraph n` (`[NeZero n]`). -/
def cycleReflIso (n : ℕ) [NeZero n] :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg }
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.cycleGraph n).Adj (-u) (-v) ↔ (SimpleGraph.cycleGraph n).Adj u v
    simp only [SimpleGraph.cycleGraph_adj', neg_sub_neg]
    exact or_comm

theorem cycleGraph_neighborSum {n : ℕ} (f : Fin (n + 3) → ℕ) (v : Fin (n + 3)) :
    neighborSum (SimpleGraph.cycleGraph (n + 3)) f v = f (v - 1) + f (v + 1) := by
  simp only [neighborSum_eq_sum_ite]
  have hne : v - 1 ≠ v + 1 := by
    intro h
    have h2 : (1 : Fin (n + 3)) + 1 = 0 := by
      have hs : (v + 1) - (v - 1) = 0 := by rw [← h, sub_self]
      have ha : (v + 1) - (v - 1) = (1 : Fin (n + 3)) + 1 := by abel
      exact ha.symm.trans hs
    have hv := congrArg Fin.val h2
    simp only [Fin.val_add, Fin.val_one', Fin.val_zero] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 3)] at hv
    omega
  have hite : (∑ u : Fin (n + 3), if (SimpleGraph.cycleGraph (n + 3)).Adj v u then f u else 0) =
      ∑ u ∈ ({v - 1, v + 1} : Finset (Fin (n + 3))), f u := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.cycleGraph_adj,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left
        exact eq_sub_of_add_eq (by calc
          u + 1 = u + (v - u) := by rw [h]
          _ = v := by abel)
      · right
        calc
          u = (u - v) + v := by abel
          _ = 1 + v := by rw [h]
          _ = v + 1 := by abel
    · rintro (rfl | rfl)
      · left; abel
      · right; abel
  convert hite.trans (Finset.sum_pair hne)

/-! ### Helper Lemmas for Small Boards and Symmetries -/

theorem boardOutcome_comp_relIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (g₁ g₂ : W → ℕ) :
    boardOutcome (g₁ ∘ e) (g₂ ∘ e) = boardOutcome g₁ g₂ :=
  boardOutcome_comp_equiv_fwd e.toEquiv g₁ g₂

theorem territoryDraw_comp_relIso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : Player) (f₁ f₂ : W → ℕ) :
    TerritoryDraw p (f₁ ∘ e) (f₂ ∘ e) ↔ TerritoryDraw p f₁ f₂ := by
  have h1 : territories (f₁ ∘ e) = territories f₁ := by
    simpa using territories_comp_equiv e.toEquiv.symm f₁
  have h2 : territories (f₂ ∘ e) = territories f₂ := by
    simpa using territories_comp_equiv e.toEquiv.symm f₂
  cases p <;> simp only [territoryDraw_lata_iff, territoryDraw_raj_iff, h1, h2]

theorem placeAt_zero_comp_rot {n : ℕ} [NeZero n] (u : Fin n) (a : ℕ) :
    placeAt (fun _ : Fin n => 0) 0 a ∘ (cycleRotIso n u).symm = placeAt (fun _ => 0) u a := by
  funext x
  change placeAt (fun _ : Fin n => 0) 0 a (x - u) = placeAt (fun _ => 0) u a x
  by_cases hx : x = u
  · subst hx; simp
  · have hne : x - u ≠ 0 := sub_ne_zero.mpr hx
    simp [placeAt_apply, hx, hne]

theorem placeAt_comp_refl {n : ℕ} [NeZero n] (v : Fin n) (a : ℕ) :
    placeAt (fun _ : Fin n => 0) v a ∘ (cycleReflIso n).symm = placeAt (fun _ => 0) (-v) a := by
  funext x
  change placeAt (fun _ : Fin n => 0) v a (-x) = placeAt (fun _ => 0) (-v) a x
  by_cases hx : x = -v
  · subst hx; simp
  · have hne : -x ≠ v := fun h => hx (by rw [← h, neg_neg])
    simp [placeAt_apply, hx, hne]

theorem cycle_zero_troops {n : ℕ} (p : Player) :
    HasDrawingStrategy (SimpleGraph.cycleGraph n) 0 0 p := by
  have hno : ∀ t, ¬ CanPlace (fun _ : Fin n => 0) (fun _ => 0) (budgetOf t 0 0) := by
    intro t ⟨h, _⟩; cases t <;> simp at h
  refine .pass (hno .lata) (.toAttack (hno .raj) ?_)
  refine .done (fun v hv => by simp [isVulnerableTo_lata_iff] at hv)
    (fun v hv => by simp [isVulnerableTo_raj_iff] at hv) ?_
  have h0 : boardOutcome (fun _ : Fin n => 0) (fun _ => 0) = .draw := by
    simp [boardOutcome_eq_ite, territories_eq_card_filter, totalTroops_eq_sum]
  cases p <;> simp [h0]

theorem isVulnerableTo_cycle_iff {n : ℕ} (p : Player) (f₁ f₂ : Fin (n + 3) → ℕ)
    (v : Fin (n + 3)) :
    IsVulnerableTo (SimpleGraph.cycleGraph (n + 3)) p f₁ f₂ v ↔
      match p with
      | .lata => 0 < f₂ v ∧ f₂ v < f₁ (v - 1) + f₁ (v + 1)
      | .raj => 0 < f₁ v ∧ f₁ v < f₂ (v - 1) + f₂ (v + 1) := by
  cases p <;> simp only [isVulnerableTo_lata_iff, isVulnerableTo_raj_iff, cycleGraph_neighborSum]

theorem territories_fin3 (f : Fin 3 → ℕ) :
    territories f = (if 0 < f 0 then 1 else 0) + (if 0 < f 1 then 1 else 0) +
      (if 0 < f 2 then 1 else 0) := by
  simp only [territories_eq_card_filter, Finset.card_filter, Fin.sum_univ_three]

theorem totalTroops_fin3 (f : Fin 3 → ℕ) :
    totalTroops f = f 0 + f 1 + f 2 := by
  simp only [totalTroops_eq_sum, Fin.sum_univ_three]

theorem territories_fin4 (f : Fin 4 → ℕ) :
    territories f = (if 0 < f 0 then 1 else 0) + (if 0 < f 1 then 1 else 0) +
      (if 0 < f 2 then 1 else 0) + (if 0 < f 3 then 1 else 0) := by
  simp only [territories_eq_card_filter, Finset.card_filter, Fin.sum_univ_four]

theorem totalTroops_fin4 (f : Fin 4 → ℕ) :
    totalTroops f = f 0 + f 1 + f 2 + f 3 := by
  simp only [totalTroops_eq_sum, Fin.sum_univ_four]

theorem territories_fin5 (f : Fin 5 → ℕ) :
    territories f = (if 0 < f 0 then 1 else 0) + (if 0 < f 1 then 1 else 0) +
      (if 0 < f 2 then 1 else 0) + (if 0 < f 3 then 1 else 0) +
      (if 0 < f 4 then 1 else 0) := by
  simp only [territories_eq_card_filter, Finset.card_filter, Fin.sum_univ_five]

theorem totalTroops_fin5 (f : Fin 5 → ℕ) :
    totalTroops f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [totalTroops_eq_sum, Fin.sum_univ_five]

private theorem fin3_neg_one : (-1 : Fin 3) = 2 := rfl
private theorem fin4_neg_one : (-1 : Fin 4) = 3 := rfl
private theorem fin5_neg_one : (-1 : Fin 5) = 4 := rfl

theorem totalTroops_placeAt_of_zero {V : Type*} [Fintype V] (f : V → ℕ) {v : V} {k : ℕ}
    (hv : f v = 0) : totalTroops (placeAt f v k) = totalTroops f + k := by
  classical
  have h1 := Finset.add_sum_erase Finset.univ (placeAt f v k) (Finset.mem_univ v)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)
  have hrest : ∑ x ∈ Finset.univ.erase v, placeAt f v k x = ∑ x ∈ Finset.univ.erase v, f x :=
    Finset.sum_congr rfl fun x hx => placeAt_of_ne f (Finset.ne_of_mem_erase hx) k
  simp only [totalTroops_eq_sum]
  rw [← h1, ← h2, hrest, placeAt_self, hv]; omega

/-- When Lata has 0 troops left while Raj can still place at least one troop (`CanPlace f₁ f₂ tr`),
Lata is guaranteed to be the first passer and therefore attacks first (`fa = .lata`). -/
theorem placement_lata_done_first_attack {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : (V → ℕ) → (V → ℕ) → Prop} {f₁ : V → ℕ} {T : ℕ}
    (Q : (V → ℕ) → Prop)
    (hQ_step : ∀ f₂ v k, Q f₂ → IsEmptyVertex f₁ f₂ v → 0 < k →
      totalTroops f₂ + k ≤ T → Q (placeAt f₂ v k))
    (hQ_att : ∀ f₂, Q f₂ → totalTroops f₂ ≤ T → AttackGoal G P .lata .lata f₁ f₂) :
    ∀ (f₂ : V → ℕ) (tr : ℕ),
      Q f₂ → totalTroops f₂ + tr ≤ T → CanPlace f₁ f₂ tr →
      PlacementGoal G false P .lata .raj none false f₁ f₂ 0 tr := by
  suffices h : ∀ (e : ℕ) (f₂ : V → ℕ) (tr : ℕ) (turn : Player) (fp : Option Player) (pp : Bool),
      emptyVertexCount f₁ f₂ = e → Q f₂ → totalTroops f₂ + tr ≤ T →
      (fp = some .lata ∨ fp = none) →
      (turn = .raj → fp = none → CanPlace f₁ f₂ tr) →
      (pp = true → turn = .raj → fp = some .lata) →
      (pp = true → turn = .lata → ¬ CanPlace f₁ f₂ tr) →
      PlacementGoal G false P .lata turn fp pp f₁ f₂ 0 tr by
    intro f₂ tr hQ hle hcan0
    exact h _ f₂ tr .raj none false rfl hQ hle (Or.inr rfl) (fun _ _ => hcan0)
      (fun hc => by cases hc) (fun hc => by cases hc)
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro f₂ tr turn fp pp he hQ hle hfp hcanR hppR hppL
    have hnoL : ¬ CanPlace f₁ f₂ (budgetOf .lata 0 tr) := fun ⟨h, _⟩ => by simp at h
    cases turn
    · cases pp
      · have hfp' : fp.or (some .lata) = some .lata := by rcases hfp with rfl | rfl <;> rfl
        refine .pass hnoL ?_
        rw [hfp']
        by_cases hcan : CanPlace f₁ f₂ tr
        · refine .moveOpp hcan fun v k hv hk => ?_
          simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
          simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
            applyBudgetRaj_raj]
          have hlt : emptyVertexCount f₁ (placeAt f₂ v k) < e := by
            rw [← he]
            simpa only [applyPlaceLata_lata, applyPlaceLata_raj, applyPlaceRaj_lata,
              applyPlaceRaj_raj, reduceCtorEq, ↓reduceIte] using
              emptyVertexCount_place_lt (p := .raj) hv (by omega)
          have hsum := totalTroops_placeAt_of_zero f₂ (k := k) hv.2
          exact ih _ hlt (placeAt f₂ v k) (tr - k) .lata (some .lata) false rfl
            (hQ_step f₂ v k hQ hv (by omega) (by omega)) (by omega) (Or.inl rfl)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        · exact .toAttack hcan (hQ_att f₂ hQ (by omega))
      · refine .toAttack hnoL ?_
        have hfa : fp.getD .lata = .lata := by rcases hfp with rfl | rfl <;> rfl
        rw [hfa]
        exact hQ_att f₂ hQ (by omega)
    · by_cases hcan : CanPlace f₁ f₂ tr
      · refine .moveOpp hcan fun v k hv hk => ?_
        simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
        simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
          applyBudgetRaj_raj]
        have hlt : emptyVertexCount f₁ (placeAt f₂ v k) < e := by
          rw [← he]
          simpa only [applyPlaceLata_lata, applyPlaceLata_raj, applyPlaceRaj_lata,
            applyPlaceRaj_raj, reduceCtorEq, ↓reduceIte] using
            emptyVertexCount_place_lt (p := .raj) hv (by omega)
        have hsum := totalTroops_placeAt_of_zero f₂ (k := k) hv.2
        exact ih _ hlt (placeAt f₂ v k) (tr - k) .lata fp false rfl
          (hQ_step f₂ v k hQ hv (by omega) (by omega)) (by omega) hfp
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      · have hfp_some : fp = some .lata := by
          rcases hfp with rfl | rfl
          · rfl
          · exact (hcan (hcanR rfl rfl)).elim
        subst hfp_some
        cases pp
        · exact .pass hcan (.toAttack hnoL (hQ_att f₂ hQ (by omega)))
        · exact .toAttack hcan (hQ_att f₂ hQ (by omega))

/-- Helper when Lata has 0 troops left and `AttackGoal` holds for every first attacker `fa`. -/
theorem placement_lata_done_any_fa {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : (V → ℕ) → (V → ℕ) → Prop} {f₁ : V → ℕ} {T : ℕ}
    (Q : (V → ℕ) → Prop)
    (hQ_step : ∀ f₂ v k, Q f₂ → IsEmptyVertex f₁ f₂ v → 0 < k →
      totalTroops f₂ + k ≤ T → Q (placeAt f₂ v k))
    (hQ_att : ∀ f₂, Q f₂ → totalTroops f₂ ≤ T →
      ∀ fa : Player, AttackGoal G P .lata fa f₁ f₂) :
    ∀ (f₂ : V → ℕ) (tr : ℕ) (turn : Player) (fp : Option Player),
      Q f₂ → totalTroops f₂ + tr ≤ T →
      PlacementGoal G false P .lata turn fp false f₁ f₂ 0 tr := by
  intro f₂ tr turn fp hQ hle
  refine placementGoal_of_closed_inv (G := G) (micro := false) (P := P) (mover := .lata)
    (Inv := fun _ a b tl' tr' => a = f₁ ∧ tl' = 0 ∧ Q b ∧ totalTroops b + tr' ≤ T)
    ?_ ?_ ?_ ?_ ⟨rfl, rfl, hQ, hle⟩ (fun h => by cases h)
  · rintro a b tl' tr' _ _ _ ⟨rfl, rfl, hQb, hleb⟩ fa
    exact hQ_att b hQb (by omega) fa
  · rintro _ a b tl' tr' _ _ ⟨rfl, rfl, hQb, hleb⟩
    exact ⟨rfl, rfl, hQb, hleb⟩
  · rintro _ _ _ _ ⟨h, _⟩ ⟨_, rfl, _, _⟩
    simp at h
  · rintro a b tl' tr' _ ⟨rfl, rfl, hQb, hleb⟩ v k hv hk
    simp only [Player.other_lata, budgetOf_raj, legalTroops_false_iff] at hk
    simp only [Player.other_lata, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
      applyBudgetRaj_raj]
    have hsum := totalTroops_placeAt_of_zero b (k := k) hv.2
    exact ⟨trivial, trivial, hQ_step b v k hQb hv (by omega) (by omega), by omega⟩

/-- Symmetric helper when Raj has 0 troops left and `AttackGoal` holds for every `fa`. -/
theorem placement_raj_done_any_fa {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : (V → ℕ) → (V → ℕ) → Prop} {f₂ : V → ℕ} {T : ℕ}
    (Q : (V → ℕ) → Prop)
    (hQ_step : ∀ f₁ v k, Q f₁ → IsEmptyVertex f₁ f₂ v → 0 < k →
      totalTroops f₁ + k ≤ T → Q (placeAt f₁ v k))
    (hQ_att : ∀ f₁, Q f₁ → totalTroops f₁ ≤ T →
      ∀ fa : Player, AttackGoal G P .raj fa f₁ f₂) :
    ∀ (f₁ : V → ℕ) (tl : ℕ) (turn : Player) (fp : Option Player),
      Q f₁ → totalTroops f₁ + tl ≤ T →
      PlacementGoal G false P .raj turn fp false f₁ f₂ tl 0 := by
  intro f₁ tl turn fp hQ hle
  refine placementGoal_of_closed_inv (G := G) (micro := false) (P := P) (mover := .raj)
    (Inv := fun _ a b tl' tr' => b = f₂ ∧ tr' = 0 ∧ Q a ∧ totalTroops a + tl' ≤ T)
    ?_ ?_ ?_ ?_ ⟨rfl, rfl, hQ, hle⟩ (fun h => by cases h)
  · rintro a b tl' tr' _ _ _ ⟨rfl, rfl, hQa, hlea⟩ fa
    exact hQ_att a hQa (by omega) fa
  · rintro _ a b tl' tr' _ _ ⟨rfl, rfl, hQa, hlea⟩
    exact ⟨rfl, rfl, hQa, hlea⟩
  · rintro _ _ _ _ ⟨h, _⟩ ⟨_, rfl, _, _⟩
    simp at h
  · rintro a b tl' tr' _ ⟨rfl, rfl, hQa, hlea⟩ v k hv hk
    simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hk
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have hsum := totalTroops_placeAt_of_zero a (k := k) hv.1
    exact ⟨trivial, trivial, hQ_step a v k hQa hv (by omega) (by omega), by omega⟩

/-! ### Cycle `C_3` (Triangle) -/

private theorem attack_cycle3_lata {T : ℕ} (hT : 1 ≤ T) (f₂ : Fin 3 → ℕ)
    (hf0 : f₂ 0 = 0) (hle : f₂ 1 + f₂ 2 ≤ T) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .rajWin)
      .lata fa (placeAt (fun _ => 0) 0 T) f₂ := by
  have hnoR : ∀ g₂ : Fin 3 → ℕ, g₂ 0 = 0 → g₂ 1 + g₂ 2 ≤ T →
      ∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 3) .raj (placeAt (fun _ => 0) 0 T) g₂ v := by
    intro g₂ hg0 hgl v hv
    rw [isVulnerableTo_cycle_iff] at hv
    fin_cases v <;> simp [placeAt_apply, fin3_neg_one] at hv; omega
  by_cases h1 : f₂ 1 = T
  · have h2 : f₂ 2 = 0 := by omega
    refine .done (fun v hv => ?_) (hnoR f₂ hf0 hle) ?_
    · rw [isVulnerableTo_cycle_iff] at hv
      fin_cases v <;> simp [placeAt_apply, fin3_neg_one, hf0, h1, h2] at hv
    · simp [boardOutcome_eq_ite, territories_fin3, totalTroops_fin3, placeAt_apply, hf0, h1, h2]
  · by_cases h2 : f₂ 2 = T
    · have h10 : f₂ 1 = 0 := by omega
      refine .done (fun v hv => ?_) (hnoR f₂ hf0 hle) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;> simp [placeAt_apply, fin3_neg_one, hf0, h10, h2] at hv
      · simp [boardOutcome_eq_ite, territories_fin3, totalTroops_fin3, placeAt_apply, hf0, h10, h2]
    · have hfin : ∀ g₂ : Fin 3 → ℕ, g₂ 0 = 0 → g₂ 1 = 0 → g₂ 2 = 0 →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata t (placeAt (fun _ => 0) 0 T) g₂ := by
        intro g₂ g0 g1 g2 t
        refine .done (fun v hv => ?_) (hnoR g₂ g0 (by omega)) ?_
        · rw [isVulnerableTo_cycle_iff] at hv
          fin_cases v <;> simp [g0, g1, g2] at hv
        · simp [boardOutcome_eq_ite, territories_fin3, placeAt_apply, g0, g1, g2,
          show 0 < T by omega]
      have hstep2 : ∀ g₂ : Fin 3 → ℕ, g₂ 0 = 0 → g₂ 1 = 0 → g₂ 2 < T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata t (placeAt (fun _ => 0) 0 T) g₂ := by
        intro g₂ g0 g1 g2 t
        by_cases hg2 : g₂ 2 = 0
        · exact hfin g₂ g0 g1 hg2 t
        · have hv2 : IsVulnerableTo (SimpleGraph.cycleGraph 3) .lata
              (placeAt (fun _ => 0) 0 T) g₂ 2 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
          have hgo : AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .rajWin)
              .lata .lata (placeAt (fun _ => 0) 0 T) g₂ := by
            refine .moveOwn 2 hv2 ?_
            simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
            exact hfin (clearAt g₂ 2) (by simp [clearAt_apply, g0])
              (by simp [clearAt_apply, g1]) (by simp) .raj
          cases t
          · exact hgo
          · exact .pass (hnoR g₂ g0 (by omega)) ⟨2, hv2⟩ hgo
      by_cases hf1 : f₂ 1 = 0
      · exact hstep2 f₂ hf0 hf1 (by omega) fa
      · have hv1 : IsVulnerableTo (SimpleGraph.cycleGraph 3) .lata
            (placeAt (fun _ => 0) 0 T) f₂ 1 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
        have hgo : AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata .lata (placeAt (fun _ => 0) 0 T) f₂ := by
          refine .moveOwn 1 hv1 ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          exact hstep2 (clearAt f₂ 1) (by simp [clearAt_apply, hf0])
            (by simp) (by simp [clearAt_apply]; omega) .raj
        cases fa
        · exact hgo
        · exact .pass (hnoR f₂ hf0 hle) ⟨1, hv1⟩ hgo

/-- Lata has a drawing strategy on the triangle `C_3` for every troop budget `T`
(Lemma `lem:short-cycles-draw`, `C_3` case). -/
theorem lata_drawingStrategy_cycle3 (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 3) T T .lata := by
  by_cases hT : T = 0
  · subst hT; exact cycle_zero_troops .lata
  · refine .moveOwn (0 : Fin 3) T ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    exact placement_lata_done_any_fa (T := T) (fun f₂ => f₂ 0 = 0)
      (fun f₂ v k hf0 hv _ _ => by
        by_cases hv0 : v = 0
        · subst hv0; have := hv.1; simp at this; omega
        · rw [placeAt_of_ne _ (Ne.symm hv0), hf0])
      (fun f₂ hf0 hle fa => by
        have hsum : f₂ 1 + f₂ 2 ≤ T := by rw [totalTroops_fin3] at hle; omega
        exact attack_cycle3_lata (by omega) f₂ hf0 hsum fa)
      (fun _ => 0) T .raj none rfl (by simp [totalTroops_eq_sum])

private theorem attack_cycle3_raj {T : ℕ} (hT : 1 ≤ T) (f₁ : Fin 3 → ℕ)
    (hf1 : f₁ 1 = 0) (hle : f₁ 0 + f₁ 2 ≤ T) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .lataWin)
      .raj fa f₁ (placeAt (fun _ => 0) 1 T) := by
  have hnoL : ∀ g₁ : Fin 3 → ℕ, g₁ 1 = 0 → g₁ 0 + g₁ 2 ≤ T →
      ∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 3) .lata g₁ (placeAt (fun _ => 0) 1 T) v := by
    intro g₁ hg1 hgl v hv
    rw [isVulnerableTo_cycle_iff] at hv
    fin_cases v <;> simp [placeAt_apply, fin3_neg_one] at hv; omega
  by_cases h0 : f₁ 0 = T
  · have h2 : f₁ 2 = 0 := by omega
    refine .done (hnoL f₁ hf1 hle) (fun v hv => ?_) ?_
    · rw [isVulnerableTo_cycle_iff] at hv
      fin_cases v <;> simp [placeAt_apply, fin3_neg_one, h0, hf1, h2] at hv
    · simp [boardOutcome_eq_ite, territories_fin3, totalTroops_fin3, placeAt_apply, h0, hf1, h2]
  · by_cases h2 : f₁ 2 = T
    · have h00 : f₁ 0 = 0 := by omega
      refine .done (hnoL f₁ hf1 hle) (fun v hv => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;> simp [placeAt_apply, fin3_neg_one, h00, hf1, h2] at hv
      · simp [boardOutcome_eq_ite, territories_fin3, totalTroops_fin3, placeAt_apply, h00, hf1, h2]
    · have hfin : ∀ g₁ : Fin 3 → ℕ, g₁ 0 = 0 → g₁ 1 = 0 → g₁ 2 = 0 →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj t g₁ (placeAt (fun _ => 0) 1 T) := by
        intro g₁ g0 g1 g2 t
        refine .done (hnoL g₁ g1 (by omega)) (fun v hv => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hv
          fin_cases v <;> simp [g0, g1, g2] at hv
        · simp [boardOutcome_eq_ite, territories_fin3, placeAt_apply, g0, g1, g2,
          show 0 < T by omega]
      have hstep2 : ∀ g₁ : Fin 3 → ℕ, g₁ 0 = 0 → g₁ 1 = 0 → g₁ 2 < T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj t g₁ (placeAt (fun _ => 0) 1 T) := by
        intro g₁ g0 g1 g2 t
        by_cases hg2 : g₁ 2 = 0
        · exact hfin g₁ g0 g1 hg2 t
        · have hv2 : IsVulnerableTo (SimpleGraph.cycleGraph 3) .raj
              g₁ (placeAt (fun _ => 0) 1 T) 2 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
          have hgo : AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .lataWin)
              .raj .raj g₁ (placeAt (fun _ => 0) 1 T) := by
            refine .moveOwn 2 hv2 ?_
            simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
            exact hfin (clearAt g₁ 2) (by simp [clearAt_apply, g0])
              (by simp [clearAt_apply, g1]) (by simp) .lata
          cases t
          · exact .pass (hnoL g₁ g1 (by omega)) ⟨2, hv2⟩ hgo
          · exact hgo
      by_cases hf0 : f₁ 0 = 0
      · exact hstep2 f₁ hf0 hf1 (by omega) fa
      · have hv0 : IsVulnerableTo (SimpleGraph.cycleGraph 3) .raj
            f₁ (placeAt (fun _ => 0) 1 T) 0 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin3_neg_one]; omega
        have hgo : AttackGoal (SimpleGraph.cycleGraph 3) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj .raj f₁ (placeAt (fun _ => 0) 1 T) := by
          refine .moveOwn 0 hv0 ?_
          simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
          exact hstep2 (clearAt f₁ 0) (by simp)
            (by simp [clearAt_apply, hf1]) (by simp [clearAt_apply]; omega) .lata
        cases fa
        · exact .pass (hnoL f₁ hf1 hle) ⟨0, hv0⟩ hgo
        · exact hgo

/-- Raj has a drawing strategy on the triangle `C_3` for every troop budget `T`
(Lemma `lem:short-cycles-draw`, `C_3` case). -/
theorem raj_drawingStrategy_cycle3 (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 3) T T .raj := by
  by_cases hT : T = 0
  · subst hT; exact cycle_zero_troops .raj
  · refine .moveOpp ⟨by simp; omega, 0, rfl, rfl⟩ fun u a _ ha => ?_
    simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have h0 : PlacementGoal (SimpleGraph.cycleGraph 3) false
        (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .lataWin) .raj .raj none false
        (placeAt (fun _ => 0) 0 a) (fun _ => 0) (T - a) T := by
      refine .moveOwn (1 : Fin 3) T (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]; omega) ?_
      simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj, Nat.sub_self]
      exact placement_raj_done_any_fa (T := T) (fun f₁ => f₁ 1 = 0)
        (fun f₁ v k hf1 hv _ _ => by
          by_cases hv1 : v = 1
          · subst hv1; have := hv.2; simp at this; omega
          · rw [placeAt_of_ne _ (Ne.symm hv1), hf1])
        (fun f₁ hf1 hle fa => by
          have hsum : f₁ 0 + f₁ 2 ≤ T := by rw [totalTroops_fin3] at hle; omega
          exact attack_cycle3_raj (by omega) f₁ hf1 hsum fa)
        (placeAt (fun _ => 0) 0 a) (T - a) .lata none (by simp [placeAt_apply])
        (by simp [totalTroops_fin3, placeAt_apply]; omega)
    have htr := h0.iso_transfer (cycleRotIso 3 u)
    rw [placeAt_zero_comp_rot] at htr
    exact htr.mono fun g₁ g₂ hg => by
      rwa [boardOutcome_comp_relIso (cycleRotIso 3 u) g₁ g₂] at hg

/-! ### Cycle `C_4` -/

private theorem attack_cycle4_lata {T : ℕ} (hT : 1 ≤ T) (f₂ : Fin 4 → ℕ)
    (hf0 : f₂ 0 = 0) (hle : f₂ 1 + f₂ 2 + f₂ 3 ≤ T) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .rajWin)
      .lata fa (placeAt (fun _ => 0) 0 T) f₂ := by
  have hnoR : ∀ g₂ : Fin 4 → ℕ, g₂ 0 = 0 → g₂ 1 + g₂ 3 ≤ T →
      ∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 4) .raj (placeAt (fun _ => 0) 0 T) g₂ v := by
    intro g₂ hg0 hgl v hv
    rw [isVulnerableTo_cycle_iff] at hv
    fin_cases v <;> simp [placeAt_apply, fin4_neg_one] at hv; omega
  by_cases h1 : f₂ 1 = T
  · have h2 : f₂ 2 = 0 := by omega
    have h3 : f₂ 3 = 0 := by omega
    refine .done (fun v hv => ?_) (hnoR f₂ hf0 (by omega)) ?_
    · rw [isVulnerableTo_cycle_iff] at hv
      fin_cases v <;> simp [placeAt_apply, fin4_neg_one, hf0, h1, h2, h3] at hv
    · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, hf0, h1, h2, h3]
  · by_cases h3 : f₂ 3 = T
    · have h10 : f₂ 1 = 0 := by omega
      have h20 : f₂ 2 = 0 := by omega
      refine .done (fun v hv => ?_) (hnoR f₂ hf0 (by omega)) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;> simp [placeAt_apply, fin4_neg_one, hf0, h10, h20, h3] at hv
      · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, hf0, h10, h20,
        h3]
    · have hfin : ∀ g₂ : Fin 4 → ℕ, g₂ 0 = 0 → g₂ 1 = 0 → g₂ 3 = 0 → g₂ 2 ≤ T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata t (placeAt (fun _ => 0) 0 T) g₂ := by
        intro g₂ g0 g1 g3 g2 t
        refine .done (fun v hv => ?_) (hnoR g₂ g0 (by omega)) ?_
        · rw [isVulnerableTo_cycle_iff] at hv
          fin_cases v <;> simp [placeAt_apply, fin4_neg_one, g0, g1, g3] at hv
        · by_cases hg2 : g₂ 2 = 0
          · simp [boardOutcome_eq_ite, territories_fin4, placeAt_apply, g0, g1, g3, hg2,
            show 0 < T by omega]
          · by_cases hlt : g₂ 2 < T
            · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, g0, g1,
              g3, show 0 < T by omega, show 0 < g₂ 2 by omega, hlt]
            · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, g0, g1,
              g3, show 0 < T by omega, show 0 < g₂ 2 by omega, hlt, show ¬ T < g₂ 2 by omega]
      have hstep3 : ∀ g₂ : Fin 4 → ℕ, g₂ 0 = 0 → g₂ 1 = 0 → g₂ 3 < T → g₂ 2 ≤ T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata t (placeAt (fun _ => 0) 0 T) g₂ := by
        intro g₂ g0 g1 g3 g2 t
        by_cases hg3 : g₂ 3 = 0
        · exact hfin g₂ g0 g1 hg3 g2 t
        · have hv3 : IsVulnerableTo (SimpleGraph.cycleGraph 4) .lata
              (placeAt (fun _ => 0) 0 T) g₂ 3 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
          have hgo : AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .rajWin)
              .lata .lata (placeAt (fun _ => 0) 0 T) g₂ := by
            refine .moveOwn 3 hv3 ?_
            simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
            exact hfin (clearAt g₂ 3) (by simp [clearAt_apply, g0])
              (by simp [clearAt_apply, g1]) (by simp)
              (by simp [clearAt_apply]; omega) .raj
          cases t
          · exact hgo
          · exact .pass (hnoR g₂ g0 (by omega)) ⟨3, hv3⟩ hgo
      by_cases hf1 : f₂ 1 = 0
      · exact hstep3 f₂ hf0 hf1 (by omega) (by omega) fa
      · have hv1 : IsVulnerableTo (SimpleGraph.cycleGraph 4) .lata
            (placeAt (fun _ => 0) 0 T) f₂ 1 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
        have hgo : AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .rajWin)
            .lata .lata (placeAt (fun _ => 0) 0 T) f₂ := by
          refine .moveOwn 1 hv1 ?_
          simp only [Player.other_lata, applyAttackLata_lata, applyAttackRaj_lata]
          exact hstep3 (clearAt f₂ 1) (by simp [clearAt_apply, hf0])
            (by simp) (by simp [clearAt_apply]; omega)
            (by simp [clearAt_apply]; omega) .raj
        cases fa
        · exact hgo
        · exact .pass (hnoR f₂ hf0 (by omega)) ⟨1, hv1⟩ hgo

/-- Lata has a drawing strategy on the 4-cycle `C_4` for every troop budget `T`
(Lemma `lem:short-cycles-draw`, `C_4` case). -/
theorem lata_drawingStrategy_cycle4 (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 4) T T .lata := by
  by_cases hT : T = 0
  · subst hT; exact cycle_zero_troops .lata
  · refine .moveOwn (0 : Fin 4) T ⟨rfl, rfl⟩ (by simp [legalTroops_false_iff]; omega) ?_
    simp only [Player.other_lata, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata, Nat.sub_self]
    exact placement_lata_done_any_fa (T := T) (fun f₂ => f₂ 0 = 0)
      (fun f₂ v k hf0 hv _ _ => by
        by_cases hv0 : v = 0
        · subst hv0; have := hv.1; simp at this; omega
        · rw [placeAt_of_ne _ (Ne.symm hv0), hf0])
      (fun f₂ hf0 hle fa => by
        have hsum : f₂ 1 + f₂ 2 + f₂ 3 ≤ T := by rw [totalTroops_fin4] at hle; omega
        exact attack_cycle4_lata (by omega) f₂ hf0 hsum fa)
      (fun _ => 0) T .raj none rfl (by simp [totalTroops_eq_sum])

private theorem attack_cycle4_raj {T : ℕ} (hT : 1 ≤ T) (f₁ : Fin 4 → ℕ)
    (hf2 : f₁ 2 = 0) (hle : f₁ 0 + f₁ 1 + f₁ 3 ≤ T) (fa : Player) :
    AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .lataWin)
      .raj fa f₁ (placeAt (fun _ => 0) 2 T) := by
  have hnoL : ∀ g₁ : Fin 4 → ℕ, g₁ 2 = 0 → g₁ 1 + g₁ 3 ≤ T →
      ∀ v, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 4) .lata g₁ (placeAt (fun _ => 0) 2 T) v := by
    intro g₁ hg2 hgl v hv
    rw [isVulnerableTo_cycle_iff] at hv
    fin_cases v <;> simp [placeAt_apply, fin4_neg_one] at hv; omega
  by_cases h1 : f₁ 1 = T
  · have h0 : f₁ 0 = 0 := by omega
    have h3 : f₁ 3 = 0 := by omega
    refine .done (hnoL f₁ hf2 (by omega)) (fun v hv => ?_) ?_
    · rw [isVulnerableTo_cycle_iff] at hv
      fin_cases v <;> simp [placeAt_apply, fin4_neg_one, h0, h1, hf2, h3] at hv
    · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, h0, h1, hf2, h3]
  · by_cases h3 : f₁ 3 = T
    · have h0 : f₁ 0 = 0 := by omega
      have h10 : f₁ 1 = 0 := by omega
      refine .done (hnoL f₁ hf2 (by omega)) (fun v hv => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hv
        fin_cases v <;> simp [placeAt_apply, fin4_neg_one, h0, h10, hf2, h3] at hv
      · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, h0, h10, hf2,
        h3]
    · have hfin : ∀ g₁ : Fin 4 → ℕ, g₁ 2 = 0 → g₁ 1 = 0 → g₁ 3 = 0 → g₁ 0 ≤ T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj t g₁ (placeAt (fun _ => 0) 2 T) := by
        intro g₁ g2 g1 g3 g0 t
        refine .done (hnoL g₁ g2 (by omega)) (fun v hv => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hv
          fin_cases v <;> simp [placeAt_apply, fin4_neg_one, g2, g1, g3] at hv
        · by_cases hg0 : g₁ 0 = 0
          · simp [boardOutcome_eq_ite, territories_fin4, placeAt_apply, g2, g1, g3, hg0,
            show 0 < T by omega]
          · by_cases hlt : g₁ 0 < T
            · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, g2, g1,
              g3, show 0 < T by omega, show 0 < g₁ 0 by omega, hlt, show ¬ T < g₁ 0 by omega]
            · simp [boardOutcome_eq_ite, territories_fin4, totalTroops_fin4, placeAt_apply, g2, g1,
              g3, show 0 < T by omega, show 0 < g₁ 0 by omega, hlt, show ¬ T < g₁ 0 by omega]
      have hstep3 : ∀ g₁ : Fin 4 → ℕ, g₁ 2 = 0 → g₁ 1 = 0 → g₁ 3 < T → g₁ 0 ≤ T →
          ∀ t, AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj t g₁ (placeAt (fun _ => 0) 2 T) := by
        intro g₁ g2 g1 g3 g0 t
        by_cases hg3 : g₁ 3 = 0
        · exact hfin g₁ g2 g1 hg3 g0 t
        · have hv3 : IsVulnerableTo (SimpleGraph.cycleGraph 4) .raj
              g₁ (placeAt (fun _ => 0) 2 T) 3 := by
            rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
          have hgo : AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .lataWin)
              .raj .raj g₁ (placeAt (fun _ => 0) 2 T) := by
            refine .moveOwn 3 hv3 ?_
            simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
            exact hfin (clearAt g₁ 3) (by simp [clearAt_apply, g2])
              (by simp [clearAt_apply, g1]) (by simp)
              (by simp [clearAt_apply]; omega) .lata
          cases t
          · exact .pass (hnoL g₁ g2 (by omega)) ⟨3, hv3⟩ hgo
          · exact hgo
      by_cases hf1 : f₁ 1 = 0
      · exact hstep3 f₁ hf2 hf1 (by omega) (by omega) fa
      · have hv1 : IsVulnerableTo (SimpleGraph.cycleGraph 4) .raj
            f₁ (placeAt (fun _ => 0) 2 T) 1 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply]; omega
        have hgo : AttackGoal (SimpleGraph.cycleGraph 4) (fun a b => boardOutcome a b ≠ .lataWin)
            .raj .raj f₁ (placeAt (fun _ => 0) 2 T) := by
          refine .moveOwn 1 hv1 ?_
          simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
          exact hstep3 (clearAt f₁ 1) (by simp [clearAt_apply, hf2])
            (by simp) (by simp [clearAt_apply]; omega)
            (by simp [clearAt_apply]; omega) .lata
        cases fa
        · exact .pass (hnoL f₁ hf2 (by omega)) ⟨1, hv1⟩ hgo
        · exact hgo

/-- Raj has a drawing strategy on the 4-cycle `C_4` for every troop budget `T`
(Lemma `lem:short-cycles-draw`, `C_4` case). -/
theorem raj_drawingStrategy_cycle4 (T : ℕ) :
    HasDrawingStrategy (SimpleGraph.cycleGraph 4) T T .raj := by
  by_cases hT : T = 0
  · subst hT; exact cycle_zero_troops .raj
  · refine .moveOpp ⟨by simp; omega, 0, rfl, rfl⟩ fun u a _ ha => ?_
    simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
    simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
      applyBudgetRaj_lata]
    have h0 : PlacementGoal (SimpleGraph.cycleGraph 4) false
        (fun f₁ f₂ => boardOutcome f₁ f₂ ≠ .lataWin) .raj .raj none false
        (placeAt (fun _ => 0) 0 a) (fun _ => 0) (T - a) T := by
      refine .moveOwn (2 : Fin 4) T (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]; omega) ?_
      simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj, Nat.sub_self]
      exact placement_raj_done_any_fa (T := T) (fun f₁ => f₁ 2 = 0)
        (fun f₁ v k hf2 hv _ _ => by
          by_cases hv2 : v = 2
          · subst hv2; have := hv.2; simp at this; omega
          · rw [placeAt_of_ne _ (Ne.symm hv2), hf2])
        (fun f₁ hf2 hle fa => by
          have hsum : f₁ 0 + f₁ 1 + f₁ 3 ≤ T := by rw [totalTroops_fin4] at hle; omega
          exact attack_cycle4_raj (by omega) f₁ hf2 hsum fa)
        (placeAt (fun _ => 0) 0 a) (T - a) .lata none (by simp [placeAt_apply])
        (by simp [totalTroops_fin4, placeAt_apply]; omega)
    have htr := h0.iso_transfer (cycleRotIso 4 u)
    rw [placeAt_zero_comp_rot] at htr
    exact htr.mono fun g₁ g₂ hg => by
      rwa [boardOutcome_comp_relIso (cycleRotIso 4 u) g₁ g₂] at hg

/-! ### Cycle `C_5`: Counterexample at `T = 2` -/

/-- On `C_5` with `T = 2` troops each, Raj has a winning strategy under the total-troop
tie-breaker. After Lata places `a` troops at `u`, Raj plays `1` at `u + 2` and `1` at `u + 3` if
`a = 2`, or places `2` troops at `u + 1` if `a = 1`. -/
theorem raj_winningStrategy_cycle5_two_troops :
    HasWinningStrategy (SimpleGraph.cycleGraph 5) 2 2 .raj := by
  refine .moveOpp ⟨by simp, 0, rfl, rfl⟩ fun u a _ ha => ?_
  simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at ha
  simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
    applyBudgetRaj_lata]
  have h0 : PlacementGoal (SimpleGraph.cycleGraph 5) false
      (fun f₁ f₂ => boardOutcome f₁ f₂ = .rajWin) .raj .raj none false
      (placeAt (fun _ => 0) 0 a) (fun _ => 0) (2 - a) 2 := by
    by_cases ha2 : a = 2
    · subst a
      refine .moveOwn (2 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]) ?_
      simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj, Nat.sub_self]
      refine .pass (fun ⟨h, _⟩ => by simp at h) ?_
      refine .moveOwn (3 : Fin 5) 1 (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]) ?_
      simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj]
      refine .pass (fun ⟨h, _⟩ => by simp at h)
        (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
      refine .done (fun v hv => ?_) (fun v hv => ?_) ?_
      · rw [isVulnerableTo_cycle_iff] at hv; fin_cases v <;> simp [placeAt_apply,
        fin5_neg_one] at hv
      · rw [isVulnerableTo_cycle_iff] at hv; fin_cases v <;> simp [placeAt_apply,
        fin5_neg_one] at hv
      · simp [boardOutcome_eq_ite, territories_fin5, placeAt_apply]
    · have ha1 : a = 1 := by omega
      subst a
      refine .moveOwn (1 : Fin 5) 2 (by simp [isEmptyVertex_iff, placeAt_apply])
        (by simp [legalTroops_false_iff]) ?_
      simp only [Player.other_raj, applyPlaceLata_raj, applyPlaceRaj_raj, applyBudgetLata_raj,
        applyBudgetRaj_raj, Nat.sub_self]
      refine .moveOpp ⟨by simp, 2, by simp [isEmptyVertex_iff,
        placeAt_apply]⟩
        fun v k hv hk => ?_
      simp only [Player.other_raj, budgetOf_lata, legalTroops_false_iff] at hk
      have hk1 : k = 1 := by omega
      subst k
      simp only [Player.other_raj, applyPlaceLata_lata, applyPlaceRaj_lata, applyBudgetLata_lata,
        applyBudgetRaj_lata, Nat.sub_self]
      refine .pass (fun ⟨h, _⟩ => by simp at h)
        (.toAttack (fun ⟨h, _⟩ => by simp at h) ?_)
      have hv0 : v ≠ 0 := fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hv
      have hv1 : v ≠ 1 := fun h => by subst h; simp [isEmptyVertex_iff, placeAt_apply] at hv
      have hv_cases : v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp_all
      rcases hv_cases with rfl | rfl | rfl
      · have hv_0 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
            (placeAt (placeAt (fun _ => 0) 0 1) 2 1) (placeAt (fun _ => 0) 1 2) 0 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin5_neg_one]
        refine .moveOwn 0 hv_0 ?_
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        have hnoL : ∀ w, ¬ IsVulnerableTo (SimpleGraph.cycleGraph 5) .lata
            (clearAt (placeAt (placeAt (fun _ => 0) 0 1) 2 1) 0) (placeAt (fun _ => 0) 1 2) w := by
          intro w hw; rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply] at hw
        have hv_2 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
            (clearAt (placeAt (placeAt (fun _ => 0) 0 1) 2 1) 0) (placeAt (fun _ => 0) 1 2) 2 := by
          rw [isVulnerableTo_cycle_iff]; simp [clearAt_apply, placeAt_apply]
        refine .pass hnoL ⟨2, hv_2⟩ (.moveOwn 2 hv_2 ?_)
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        refine .done (fun w hw => ?_) (fun w hw => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply] at hw
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hw
        · simp [boardOutcome_eq_ite, territories_fin5, clearAt_apply, placeAt_apply]
      · have hv_0 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
            (placeAt (placeAt (fun _ => 0) 0 1) 3 1) (placeAt (fun _ => 0) 1 2) 0 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin5_neg_one]
        refine .moveOwn 0 hv_0 ?_
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        refine .done (fun w hw => ?_) (fun w hw => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply] at hw
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hw
        · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, clearAt_apply,
          placeAt_apply]
      · have hv_0 : IsVulnerableTo (SimpleGraph.cycleGraph 5) .raj
            (placeAt (placeAt (fun _ => 0) 0 1) 4 1) (placeAt (fun _ => 0) 1 2) 0 := by
          rw [isVulnerableTo_cycle_iff]; simp [placeAt_apply, fin5_neg_one]
        refine .moveOwn 0 hv_0 ?_
        simp only [Player.other_raj, applyAttackLata_raj, applyAttackRaj_raj]
        refine .done (fun w hw => ?_) (fun w hw => ?_) ?_
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply] at hw
        · rw [isVulnerableTo_cycle_iff] at hw
          fin_cases w <;> simp [clearAt_apply, placeAt_apply, fin5_neg_one] at hw
        · simp [boardOutcome_eq_ite, territories_fin5, totalTroops_fin5, clearAt_apply,
          placeAt_apply]
  have htr := h0.iso_transfer (cycleRotIso 5 u)
  rw [placeAt_zero_comp_rot] at htr
  exact htr.mono fun g₁ g₂ hg => by
    rwa [boardOutcome_comp_relIso (cycleRotIso 5 u) g₁ g₂] at hg

/-- Counterexample to Lemma `lem:short-cycles-draw` for Lata: on `C_5` with `T = 2` troops each,
Lata has no drawing strategy under the total-troop tie-breaker. -/
theorem not_lata_drawingStrategy_cycle5_two_troops :
    ¬ HasDrawingStrategy (SimpleGraph.cycleGraph 5) 2 2 .lata :=
  not_hasDrawingStrategy_of_opp_winning raj_winningStrategy_cycle5_two_troops

end

end Papers.arxiv_2406_05742
