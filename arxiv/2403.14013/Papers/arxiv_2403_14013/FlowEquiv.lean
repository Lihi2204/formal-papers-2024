module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhakim Abdellaoui, Loubna Benabbou,
   Issmail El Hallaoui, "Towards a connection between the capacitated vehicle routing problem
   and the constrained centroid-based clustering", arXiv:2403.14013,
   https://arxiv.org/abs/2403.14013. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_14013.Formulations
import «Papers».arxiv_2403_14013.RouteIndicators

/-!
# Equivalence Between Vehicle-Flow and Set-Partitioning CVRP Formulations

Proves the bidirectional equivalence between the vehicle-flow MILP and the set-partitioning MILP
from Section 3.2 of *Towards a connection between the capacitated vehicle routing problem and the
constrained centroid-based clustering* (`arXiv:2403.14013v1`, 2024-03-20):

- `Papers.arxiv_2403_14013.exists_isFlowFeasible_of_isSPPFeasible`: any SPP-feasible solution
  yields a flow-feasible solution with equal objective (reassigning routes to distinct vehicles
  when multiple routes share a vehicle index).
- `Papers.arxiv_2403_14013.exists_isSPPFeasible_of_isFlowFeasible`: any flow-feasible solution
  decomposes via subtour elimination into simple depot-to-depot routes forming an SPP-feasible
  solution with equal objective.

## Main declarations

- `Papers.arxiv_2403_14013.exists_isFlowFeasible_of_isSPPFeasible`
- `Papers.arxiv_2403_14013.exists_isSPPFeasible_of_isFlowFeasible`

## Source correspondence

- `paper.tex`:
  - Section 3.2, Eqs. (1)–(7) and Eqs. (8)–(11):
    `exists_isFlowFeasible_of_isSPPFeasible`, `exists_isSPPFeasible_of_isFlowFeasible`.
-/

public section

open Finset Function

namespace Papers.arxiv_2403_14013

section FlowSPPEquiv

variable {n : ℕ}

/-- Every SPP-feasible solution assigns selected routes to distinct vehicles (reassigning vehicles
if multiple routes share a vehicle index) and yields a flow-feasible solution `x` with identical
travel objective value. -/
theorem exists_isFlowFeasible_of_isSPPFeasible {inst : CVRPInstance n}
    (hwp : IsWellPosed inst) {R : Finset (Route n)}
    {θ : Fin inst.numVehicles → Route n → ℝ} (hθ : IsSPPFeasible inst R θ) :
    ∃ x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ,
      IsFlowFeasible inst x ∧ flowObjective inst x = sppObjective inst R θ := by
  classical
  rw [isWellPosed_iff] at hwp
  rcases (isSPPFeasible_iff inst R θ).mp hθ with ⟨hRvalid, hcov, hcnt, hbin⟩
  let sel : Finset (Fin inst.numVehicles × Route n) :=
    (Finset.univ ×ˢ R).filter fun vr ↦ θ vr.1 vr.2 = 1
  have hsel_card : sel.card ≤ inst.numVehicles := by
    have hsum_sel : (sel.card : ℝ) = ∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun vr hvr ↦ ?_
      have hmemR : vr.2 ∈ R := (Finset.mem_product.mp hvr).2
      rcases hbin vr.1 vr.2 hmemR with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hleR : (sel.card : ℝ) ≤ (inst.numVehicles : ℝ) := hsum_sel ▸ hcnt
    exact_mod_cast hleR
  let selList : List (Fin inst.numVehicles × Route n) := sel.toList
  have hlen : selList.length ≤ inst.numVehicles := by
    simpa [selList, Finset.length_toList] using hsel_card
  let x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ := fun v i j ↦
    if hv : (v : ℕ) < selList.length then
      routeArcIndicator (selList[v]'hv).2 i j
    else 0
  have hx_eq : ∀ v : Fin inst.numVehicles, ∀ i j : Fin (n + 1),
      x v i j = if hv : (v : ℕ) < selList.length then
        routeArcIndicator (selList[v]'hv).2 i j else 0 := fun _ _ _ ↦ rfl
  have hmem_selList : ∀ (k : Fin inst.numVehicles) (hk : (k : ℕ) < selList.length),
      (selList[k]'hk) ∈ sel := fun k hk ↦ Finset.mem_toList.mp (List.getElem_mem hk)
  have hvalid_k : ∀ (k : Fin inst.numVehicles) (hk : (k : ℕ) < selList.length),
      (selList[k]'hk).2.IsValid ∧ IsCapFeasibleRoute inst (selList[k]'hk).2 := fun k hk ↦
    hRvalid _ (Finset.mem_product.mp (Finset.mem_filter.mp (hmem_selList k hk)).1).2
  have hsum_sel_eq : ∀ f : Route n → ℝ,
      (∑ k : Fin inst.numVehicles, if hk : (k : ℕ) < selList.length then
        f (selList[k]'hk).2 else 0) =
      ∑ v : Fin inst.numVehicles, ∑ r ∈ R, f r * θ v r := by
    intro f
    have h1 : (∑ k : Fin inst.numVehicles, if hk : (k : ℕ) < selList.length then
        f (selList[k]'hk).2 else 0) = (selList.map fun vr ↦ f vr.2).sum := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin inst.numVehicles))
        (fun k : Fin inst.numVehicles ↦ (k : ℕ) < selList.length)
        (fun k : Fin inst.numVehicles ↦ if hk : (k : ℕ) < selList.length then
          f (selList[k]'hk).2 else 0)
      have hzero : ∑ k ∈ Finset.univ.filter
          (fun k : Fin inst.numVehicles ↦ ¬(k : ℕ) < selList.length),
          (if hk : (k : ℕ) < selList.length then f (selList[k]'hk).2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : ¬(k : ℕ) < selList.length := (Finset.mem_filter.mp hk).2
        simp [hnot]
      rw [hzero, add_zero] at hsplit
      rw [← hsplit, ← Fin.sum_univ_getElem (selList.map fun vr ↦ f vr.2)]
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val, by
        simpa [List.length_map] using (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b _
        have hlt_len : b.val < selList.length := by simpa [List.length_map] using b.isLt
        refine ⟨⟨b.val, lt_of_lt_of_le hlt_len hlen⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_len⟩
      · intro k hk
        have hlt : (k : ℕ) < selList.length := (Finset.mem_filter.mp hk).2
        simp [hlt]
    rw [h1]
    have hnd : selList.Nodup := Finset.nodup_toList sel
    rw [← List.sum_toFinset _ hnd]
    have htoFin : selList.toFinset = sel := by
      ext vr; simp [selList]
    rw [htoFin, Finset.sum_filter, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun vr hvr ↦ ?_
    have hmemR : vr.2 ∈ R := (Finset.mem_product.mp hvr).2
    rcases hbin vr.1 vr.2 hmemR with h0' | h1'
    · simp [h0']
    · simp [h1']
  refine ⟨x, (isFlowFeasible_iff inst x).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    have hin_eq : ∀ v : Fin inst.numVehicles,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ =
        if hv : (v : ℕ) < selList.length then
          routeIncidence j (selList[v]'hv).2
        else 0 := by
      intro v
      by_cases hv : (v : ℕ) < selList.length
      · have hx_v : ∀ i : Fin (n + 1),
            x v i j.succ = routeArcIndicator (selList[v]'hv).2 i j.succ :=
          fun i ↦ by rw [hx_eq v i j.succ, dite_eq_left hv]
        simp only [hx_v]
        rw [dite_eq_left hv, sum_routeArcIndicator_in _ (hvalid_k v hv).1 j.succ]
        by_cases hmem : j ∈ (selList[v]'hv).2.customers
        · have hex : j.succ = 0 ∨ ∃ m : Fin n, m.succ = j.succ ∧
              m ∈ (selList[v]'hv).2.customers := Or.inr ⟨j, rfl, hmem⟩
          rw [ite_eq_left hex, routeIncidence_of_mem hmem]
        · have hnex : ¬(j.succ = 0 ∨ ∃ m : Fin n, m.succ = j.succ ∧
              m ∈ (selList[v]'hv).2.customers) := by
            rintro (h0' | ⟨m, hm, hmm⟩)
            · exact Fin.succ_ne_zero j h0'
            · exact hmem (Fin.succ_injective _ hm ▸ hmm)
          rw [ite_eq_right hnex, routeIncidence_of_notMem hmem]
      · have hx_v : ∀ i : Fin (n + 1), x v i j.succ = 0 :=
          fun i ↦ by rw [hx_eq v i j.succ, dite_eq_right hv]
        simp only [hx_v, Finset.sum_const_zero]
        rw [dite_eq_right hv]
    simp_rw [hin_eq]
    rw [hsum_sel_eq (routeIncidence j)]
    exact hcov j
  · intro v
    by_cases hv : (v : ℕ) < selList.length
    · have hx_v : ∀ i : Fin n, x v 0 i.succ = routeArcIndicator (selList[v]'hv).2 0 i.succ :=
        fun i ↦ by rw [hx_eq v 0 i.succ, dite_eq_left hv]
      simp_rw [hx_v]
      have hout := sum_routeArcIndicator_out _ (hvalid_k v hv).1 0
      have htrue : (0 : Fin (n + 1)) = 0 ∨
          ∃ j : Fin n, j.succ = 0 ∧ j ∈ (selList[v]'hv).2.customers := Or.inl rfl
      rw [ite_eq_left htrue] at hout
      have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ 0),
          routeArcIndicator (selList[v]'hv).2 0 j =
          ∑ i : Fin n, routeArcIndicator (selList[v]'hv).2 0 i.succ := by
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        simp
      rw [hsplit] at hout
      linarith
    · have hx_v : ∀ i : Fin n, x v 0 i.succ = 0 :=
        fun i ↦ by rw [hx_eq v 0 i.succ, dite_eq_right hv]
      simp [hx_v]
  · intro v j
    by_cases hv : (v : ℕ) < selList.length
    · have hx_in : ∀ i : Fin (n + 1),
          x v i j.succ = routeArcIndicator (selList[v]'hv).2 i j.succ :=
        fun i ↦ by rw [hx_eq v i j.succ, dite_eq_left hv]
      have hx_out : ∀ i : Fin (n + 1),
          x v j.succ i = routeArcIndicator (selList[v]'hv).2 j.succ i :=
        fun i ↦ by rw [hx_eq v j.succ i, dite_eq_left hv]
      simp_rw [hx_in, hx_out]
      rw [sum_routeArcIndicator_in _ (hvalid_k v hv).1 j.succ,
        sum_routeArcIndicator_out _ (hvalid_k v hv).1 j.succ, sub_self]
    · have hx_in : ∀ i : Fin (n + 1), x v i j.succ = 0 :=
        fun i ↦ by rw [hx_eq v i j.succ, dite_eq_right hv]
      have hx_out : ∀ i : Fin (n + 1), x v j.succ i = 0 :=
        fun i ↦ by rw [hx_eq v j.succ i, dite_eq_right hv]
      simp [hx_in, hx_out]
  · intro v
    by_cases hv : (v : ℕ) < selList.length
    · have hx_v : ∀ i j : Fin (n + 1),
          x v i j = routeArcIndicator (selList[v]'hv).2 i j :=
        fun i j ↦ by rw [hx_eq v i j, dite_eq_left hv]
      simp_rw [hx_v]
      rw [sum_demand_routeArcIndicator inst hwp.1 _ (hvalid_k v hv).1]
      exact (isCapFeasibleRoute_iff _ _).mp (hvalid_k v hv).2
    · have hx_v : ∀ i j : Fin (n + 1), x v i j = 0 :=
        fun i j ↦ by rw [hx_eq v i j, dite_eq_right hv]
      simp only [hx_v, mul_zero, Finset.sum_const_zero]
      exact hwp.2.2.1.le
  · intro S hS
    have hsub_v : ∀ v : Fin inst.numVehicles,
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j ↦ i ≠ j), x v i.succ j.succ ≤
          if hv : (v : ℕ) < selList.length then
            ((S ∩ (selList[v]'hv).2.customers.toFinset).card : ℝ) -
              if (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty then 1 else 0
          else 0 := by
      intro v
      by_cases hv : (v : ℕ) < selList.length
      · have hx_v : ∀ i j : Fin n,
            x v i.succ j.succ = routeArcIndicator (selList[v]'hv).2 i.succ j.succ :=
          fun i j ↦ by rw [hx_eq v i.succ j.succ, dite_eq_left hv]
        simp_rw [hx_v]
        rw [dite_eq_left hv]
        exact routeArcIndicator_subtour_bound _ (hvalid_k v hv).1 S
      · have hx_v : ∀ i j : Fin n, x v i.succ j.succ = 0 :=
          fun i j ↦ by rw [hx_eq v i.succ j.succ, dite_eq_right hv]
        simp [hx_v, hv]
    have hdisj_sum :
        (∑ v : Fin inst.numVehicles, if hv : (v : ℕ) < selList.length then
          ((S ∩ (selList[v]'hv).2.customers.toFinset).card : ℝ) else 0) = (S.card : ℝ) := by
      rw [hsum_sel_eq (fun r ↦ ((S ∩ r.customers.toFinset).card : ℝ))]
      have hpart : ∀ j ∈ S,
          ∑ v : Fin inst.numVehicles, ∑ r ∈ R,
            (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r = 1 :=
        fun j _ ↦ by simpa only [routeIncidence_def] using hcov j
      calc ∑ v : Fin inst.numVehicles, ∑ r ∈ R, ((S ∩ r.customers.toFinset).card : ℝ) * θ v r
          = ∑ v : Fin inst.numVehicles, ∑ r ∈ R,
              ∑ j ∈ S, (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r := by
            refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_mul, Finset.inter_comm]
            simp only [Finset.sum_boole]
            have hcard :
                #(S.filter (fun x ↦ x ∈ r.customers)) = #(r.customers.toFinset ∩ S) := by
              congr 1; ext a; simp [and_comm]
            rw [hcard]
        _ = ∑ j ∈ S, ∑ v : Fin inst.numVehicles, ∑ r ∈ R,
              (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r := by
            calc ∑ v : Fin inst.numVehicles, ∑ r ∈ R,
                  ∑ j ∈ S, (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r
                = ∑ v : Fin inst.numVehicles, ∑ j ∈ S, ∑ r ∈ R,
                    (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r :=
                  Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
              _ = ∑ j ∈ S, ∑ v : Fin inst.numVehicles, ∑ r ∈ R,
                    (if j ∈ r.customers then (1 : ℝ) else 0) * θ v r :=
                  Finset.sum_comm
        _ = ∑ _j ∈ S, (1 : ℝ) := Finset.sum_congr rfl hpart
        _ = (S.card : ℝ) := by simp
    have hex_nonempty : ∃ v : Fin inst.numVehicles, ∃ hv : (v : ℕ) < selList.length,
        (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty := by
      by_contra hnone
      push Not at hnone
      have hzero : (S.card : ℝ) = 0 := by
        rw [← hdisj_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : (v : ℕ) < selList.length
        · rw [dite_eq_left hv, hnone v hv, Finset.card_empty, Nat.cast_zero]
        · rw [dite_eq_right hv]
      have hScard0 : S.card = 0 := by exact_mod_cast hzero
      omega
    obtain ⟨v₀, hv₀, hne₀⟩ := hex_nonempty
    have hge1 : (1 : ℝ) ≤ ∑ v : Fin inst.numVehicles,
        if hv : (v : ℕ) < selList.length then
          if (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty then (1 : ℝ) else 0
        else 0 := by
      have hv₀_val : (1 : ℝ) = if hv : (v₀ : ℕ) < selList.length then
          if (S ∩ (selList[v₀]'hv).2.customers.toFinset).Nonempty then (1 : ℝ) else 0
        else 0 := by
        rw [dite_eq_left hv₀, ite_eq_left hne₀]
      nth_rw 1 [hv₀_val]
      refine Finset.single_le_sum (f := fun v : Fin inst.numVehicles ↦
        if hv : (v : ℕ) < selList.length then
          if (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty then (1 : ℝ) else 0
        else 0) (fun v _ ↦ ?_) (Finset.mem_univ v₀)
      by_cases hv : (v : ℕ) < selList.length
      · rw [dite_eq_left hv]; split_ifs <;> norm_num
      · rw [dite_eq_right hv]
    calc ∑ v : Fin inst.numVehicles, ∑ i ∈ S,
          ∑ j ∈ S.filter (fun j ↦ i ≠ j), x v i.succ j.succ
        ≤ ∑ v : Fin inst.numVehicles, if hv : (v : ℕ) < selList.length then
            ((S ∩ (selList[v]'hv).2.customers.toFinset).card : ℝ) -
              if (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty then 1 else 0
          else 0 := Finset.sum_le_sum fun v _ ↦ hsub_v v
      _ = (∑ v : Fin inst.numVehicles, if hv : (v : ℕ) < selList.length then
            ((S ∩ (selList[v]'hv).2.customers.toFinset).card : ℝ) else 0) -
          (∑ v : Fin inst.numVehicles, if hv : (v : ℕ) < selList.length then
            if (S ∩ (selList[v]'hv).2.customers.toFinset).Nonempty then (1 : ℝ) else 0
          else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : (v : ℕ) < selList.length
        · rw [dite_eq_left hv, dite_eq_left hv, dite_eq_left hv]
        · rw [dite_eq_right hv, dite_eq_right hv, dite_eq_right hv, sub_zero]
      _ ≤ (S.card : ℝ) - 1 := by linarith
  · intro v i j
    by_cases hv : (v : ℕ) < selList.length
    · rw [hx_eq v i j, dite_eq_left hv]
      exact routeArcIndicator_binary _ i j
    · rw [hx_eq v i j, dite_eq_right hv]
      exact Or.inl rfl
  · rw [flowObjective_def, sppObjective_def]
    have hv_cost : ∀ v : Fin inst.numVehicles,
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
          dist (inst.coords i) (inst.coords j) * x v i j =
        if hv : (v : ℕ) < selList.length then
          routeCost inst (selList[v]'hv).2
        else 0 := by
      intro v
      by_cases hv : (v : ℕ) < selList.length
      · have hx_v : ∀ i j : Fin (n + 1),
            x v i j = routeArcIndicator (selList[v]'hv).2 i j :=
          fun i j ↦ by rw [hx_eq v i j, dite_eq_left hv]
        rw [dite_eq_left hv, routeCost_eq_sum_arcIndicator inst _ (hvalid_k v hv).1]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hx_v i j]
      · have hx_v : ∀ i j : Fin (n + 1), x v i j = 0 :=
          fun i j ↦ by rw [hx_eq v i j, dite_eq_right hv]
        simp [hx_v, hv]
    simp_rw [hv_cost]
    exact hsum_sel_eq (routeCost inst)

private lemma sum_binary_le_one {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) (hle : ∑ a ∈ s, f a ≤ 1) :
    (∑ a ∈ s, f a = 0 ∧ ∀ a ∈ s, f a = 0) ∨
      (∑ a ∈ s, f a = 1 ∧ ∃! a, a ∈ s ∧ f a = 1) := by
  classical
  let t := s.filter fun a ↦ f a = 1
  have hsum : ∑ a ∈ s, f a = (t.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ f a = 1)]
    have h1 : ∑ a ∈ t, f a = (t.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_congr rfl fun a ha ↦ (Finset.mem_filter.mp ha).2
    have h0 : ∑ a ∈ s.filter (fun a ↦ ¬f a = 1), f a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      rcases Finset.mem_filter.mp ha with ⟨has, hne⟩
      rcases hf a has with h0' | h1'
      · exact h0'
      · exact absurd h1' hne
    rw [h1, h0, add_zero]
  have hcard_le : t.card ≤ 1 := by exact_mod_cast (hsum ▸ hle)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with hc0 | hc1
  · left
    have ht0 : t = ∅ := Finset.card_eq_zero.mp hc0
    refine ⟨by rw [hsum, hc0, Nat.cast_zero], fun a has ↦ ?_⟩
    rcases hf a has with h0' | h1'
    · exact h0'
    · exfalso; have : a ∈ t := Finset.mem_filter.mpr ⟨has, h1'⟩
      rw [ht0] at this; exact Finset.notMem_empty a this
  · right
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have hamem : a ∈ t := ha ▸ Finset.mem_singleton_self a
    refine ⟨by rw [hsum, hc1, Nat.cast_one], a,
      ⟨(Finset.mem_filter.mp hamem).1, (Finset.mem_filter.mp hamem).2⟩, fun b ⟨hbs, hfb⟩ ↦ ?_⟩
    have hbt : b ∈ t := Finset.mem_filter.mpr ⟨hbs, hfb⟩
    rw [ha, Finset.mem_singleton] at hbt; exact hbt

private lemma flow_deg_eq_and_binary {inst : CVRPInstance n}
    {x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ} (hx : IsFlowFeasible inst x) :
    (∀ v : Fin inst.numVehicles, ∀ u : Fin (n + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), x v i u =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u), x v u j) ∧
    (∀ v : Fin inst.numVehicles, ∀ u : Fin (n + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), x v i u = 0 ∨
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), x v i u = 1) := by
  rw [isFlowFeasible_iff] at hx
  have hcons : ∀ v : Fin inst.numVehicles, ∀ j : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i := fun v j ↦ by
    have h := hx.2.2.1 v j; linarith
  have h0eq : ∀ v : Fin inst.numVehicles,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0), x v i 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ 0), x v 0 j := by
    intro v
    have hsum : ∑ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ =
      ∑ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i :=
      Finset.sum_congr rfl fun j _ ↦ hcons v j
    have hsplit_in : ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ =
        x v 0 j.succ + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ j), x v k.succ j.succ := by
      intro j; rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [(Fin.succ_injective n).ne_iff, ne_eq, ite_eq_left (Fin.succ_ne_zero j).symm]
      congr 1; rw [Finset.sum_filter]
    have hsplit_out : ∀ j : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v j.succ i =
        x v j.succ 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ j), x v j.succ k.succ := by
      intro j; rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp only [(Fin.succ_injective n).ne_iff, (Fin.succ_ne_zero j).symm, ne_eq,
        not_false_eq_true, ↓reduceIte]; congr 1; rw [Finset.sum_filter]
    simp_rw [hsplit_in, hsplit_out, Finset.sum_add_distrib] at hsum
    have hswap : ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ j),
          x v k.succ j.succ =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≠ j),
          x v j.succ k.succ := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp [ne_comm]
    have h0_eq_fn : ∑ j : Fin n, x v j.succ 0 = ∑ j : Fin n, x v 0 j.succ := by linarith
    have hf0 : ∀ g : Fin (n + 1) → ℝ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0), g i = ∑ j : Fin n, g j.succ := by
      intro g; rw [Finset.sum_filter, Fin.sum_univ_succ]; simp [Fin.succ_ne_zero]
    rw [hf0 (fun i ↦ x v i 0), hf0 (fun j ↦ x v 0 j)]; exact h0_eq_fn
  refine ⟨fun v u ↦
      by cases u using Fin.cases with | zero => exact h0eq v | succ j => exact hcons v j,
    fun v u ↦ ?_⟩
  have hxnn : ∀ v' i j, 0 ≤ x v' i j := fun v' i j ↦ by
    rcases hx.2.2.2.2.2 v' i j with h0 | h1 <;> linarith
  have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), x v i u ≤ 1 := by
    cases u using Fin.cases with
    | zero =>
      rw [h0eq v, Finset.sum_filter, Fin.sum_univ_succ]
      simpa [Fin.succ_ne_zero] using hx.2.1 v
    | succ j =>
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v i j.succ
          ≤ ∑ v' : Fin inst.numVehicles,
              ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ), x v' i j.succ :=
            Finset.single_le_sum (fun v' _ ↦ Finset.sum_nonneg fun i _ ↦ hxnn v' i j.succ)
              (Finset.mem_univ v)
        _ = 1 := hx.1 j
  rcases sum_binary_le_one (Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u))
    (fun i ↦ x v i u) (fun i _ ↦ hx.2.2.2.2.2 v i u) hle with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact Or.inl h0
  · exact Or.inr h1

private def extractCustomers {n : ℕ} (step : Fin (n + 1) → Fin (n + 1)) :
    Fin (n + 1) → ℕ → List (Fin n)
  | _, 0 => []
  | u, k + 1 => Fin.cases [] (fun j ↦ j :: extractCustomers step (step j.succ) k) u

private lemma extractCustomers_props {n : ℕ} (step : Fin (n + 1) → Fin (n + 1))
    (A : Finset (Fin (n + 1))) (h0A : (0 : Fin (n + 1)) ∈ A)
    (hstepA : ∀ a ∈ A, step a ∈ A)
    (hinj : ∀ a ∈ A, ∀ b ∈ A, step a = step b → a = b) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ n + 1 ∧
      step^[L] (0 : Fin (n + 1)) = 0 ∧
      (extractCustomers step (step 0) n).Nodup ∧
      (extractCustomers step (step 0) n).length = L - 1 ∧
      (∀ m < L - 1, ∃ j : Fin n,
        step^[m + 1] (0 : Fin (n + 1)) = j.succ ∧
        j ∈ extractCustomers step (step 0) n) ∧
      (∀ j ∈ extractCustomers step (step 0) n,
        ∃ m < L - 1, step^[m + 1] (0 : Fin (n + 1)) = j.succ) ∧
      ((0 :: ((extractCustomers step (step 0) n).map Fin.succ ++ [0])).zip
        ((extractCustomers step (step 0) n).map Fin.succ ++ [0])).Forall
        (fun p ↦ p.2 = step p.1) := by
  have hmemA : ∀ m : ℕ, step^[m] (0 : Fin (n + 1)) ∈ A := fun m ↦ by
    induction m with
    | zero => simpa using h0A
    | succ m ih => rw [Function.iterate_succ_apply']; exact hstepA _ ih
  have hshift : ∀ s t : ℕ, s ≤ t → step^[t] (0 : Fin (n + 1)) = step^[s] (0 : Fin (n + 1)) →
      step^[t - s] (0 : Fin (n + 1)) = 0 := by
    intro s; induction s with
    | zero => intro t _ h; simpa using h
    | succ s ih =>
      intro t hst h
      have ht1 : 1 ≤ t := Nat.succ_le_iff.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ s) hst)
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      have heq := hinj _ (hmemA t') _ (hmemA s) h
      have hsub : t' + 1 - (s + 1) = t' - s := by omega
      rw [hsub]; exact ih t' (by omega) heq
  have hex0 : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧ step^[m] (0 : Fin (n + 1)) = 0 := by
    by_contra hnone; push Not at hnone
    have hne : ∀ m : Fin (n + 2), m ≠ 0 → step^[m.val] (0 : Fin (n + 1)) ≠ 0 := fun m hm0 ↦
      hnone m.val (Nat.pos_of_ne_zero (fun h ↦ hm0 (Fin.ext h))) (Nat.lt_succ_iff.mp m.isLt)
    let f : Fin (n + 1) → Fin n := fun m ↦
      Fin.pred (step^[m.val + 1] (0 : Fin (n + 1))) (hne m.succ (Fin.succ_ne_zero m))
    obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hstep_eq : step^[a.val + 1] (0 : Fin (n + 1)) = step^[b.val + 1] (0 : Fin (n + 1)) := by
      simpa [f] using congrArg Fin.succ hfab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · have hsub : (b.val + 1) - (a.val + 1) = b.val - a.val := by omega
      exact hne ⟨b.val - a.val, by omega⟩
        (fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega)
        (hsub ▸ hshift (a.val + 1) (b.val + 1) (by omega) hstep_eq.symm)
    · have hsub : (a.val + 1) - (b.val + 1) = a.val - b.val := by omega
      exact hne ⟨a.val - b.val, by omega⟩
        (fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega)
        (hsub ▸ hshift (b.val + 1) (a.val + 1) (by omega) hstep_eq)
  classical
  let L := Nat.find hex0
  have hLspec := Nat.find_spec hex0
  have hLmin : ∀ m < L, 0 < m → step^[m] (0 : Fin (n + 1)) ≠ 0 := fun m hmL hm0 hzero ↦
    Nat.find_min hex0 hmL ⟨hm0, hmL.le.trans hLspec.2.1, hzero⟩
  have hinj_lt : ∀ s t : ℕ, s < t → t < L →
      step^[t] (0 : Fin (n + 1)) ≠ step^[s] (0 : Fin (n + 1)) := fun s t hst htL heq ↦
    hLmin (t - s) (by omega) (by omega) (hshift s t hst.le heq)
  have haux : ∀ (r k : ℕ), r + k = L - 1 → ∀ (rem : ℕ), k ≤ rem →
      (extractCustomers step (step^[r + 1] 0) rem).Nodup ∧
      (extractCustomers step (step^[r + 1] 0) rem).length = k ∧
      (∀ t < k, ∃ j : Fin n, step^[r + t + 1] (0 : Fin (n + 1)) = j.succ ∧
        j ∈ extractCustomers step (step^[r + 1] 0) rem) ∧
      ((step^[r] 0 :: ((extractCustomers step (step^[r + 1] 0) rem).map Fin.succ ++ [0])).zip
        ((extractCustomers step (step^[r + 1] 0) rem).map Fin.succ ++ [0])).Forall
        (fun p ↦ p.2 = step p.1) ∧
      (∀ j ∈ extractCustomers step (step^[r + 1] 0) rem,
        ∃ t < k, step^[r + t + 1] (0 : Fin (n + 1)) = j.succ) := by
    intro r k; induction k generalizing r with
    | zero =>
      intro hrk rem _
      have hrL : r + 1 = L := by omega
      have hzero : step^[r + 1] (0 : Fin (n + 1)) = 0 := hrL ▸ hLspec.2.2
      have hsplit : ∀ rem', extractCustomers step (0 : Fin (n + 1)) rem' = [] := fun rem' ↦ by
        cases rem' <;> simp [extractCustomers]
      rw [hzero, hsplit rem]
      refine ⟨List.nodup_nil, rfl, fun t ht ↦ by omega, ?_, fun _ h ↦ by simp at h⟩
      simp only [List.map_nil, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.forall_cons, List.Forall]
      exact ⟨((Function.iterate_succ_apply' step r 0).symm.trans hzero).symm, trivial⟩
    | succ k ih =>
      intro hrk rem hrem
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (Nat.lt_of_lt_of_le
        (Nat.zero_lt_succ k) hrem))
      have hne0 : step^[r + 1] (0 : Fin (n + 1)) ≠ 0 := hLmin (r + 1) (by omega) (by omega)
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne0
      have hex_eq : extractCustomers step (step^[r + 1] 0) (rem' + 1) =
          j :: extractCustomers step (step j.succ) rem' := by simp [extractCustomers, ← hj]
      have hstep_j : step j.succ = step^[r + 2] (0 : Fin (n + 1)) := by
        rw [hj, ← Function.iterate_succ_apply' step (r + 1) 0]
      rw [hex_eq, hstep_j]
      obtain ⟨ih_nd, ih_len, ih_cov, ih_arcs, ih_mem⟩ := ih (r + 1) (by omega) rem' (by omega)
      refine ⟨List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih_nd⟩, ?_, fun t ht ↦ ?_, ?_, fun x hx ↦ ?_⟩
      · obtain ⟨t, ht, hjt⟩ := ih_mem j hmem
        exact hinj_lt (r + 1) (r + 1 + t + 1) (by omega) (by omega) (hjt.trans hj)
      · rw [List.length_cons, ih_len]
      · cases t with
        | zero => exact ⟨j, hj.symm, List.mem_cons_self⟩
        | succ t =>
          obtain ⟨j', hj', hmem'⟩ := ih_cov t (by omega)
          exact ⟨j', by rw [show r + (t + 1) + 1 = r + 1 + t + 1 by omega]; exact hj',
            List.mem_cons_of_mem j hmem'⟩
      · simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.forall_cons]
        refine ⟨by rw [hj, Function.iterate_succ_apply'], ?_⟩
        simpa only [← hj, show r + 1 + 1 = r + 2 by omega] using ih_arcs
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨0, Nat.zero_lt_succ k, hj.symm⟩
        · obtain ⟨t, ht, hxt⟩ := ih_mem x hx'
          exact ⟨t + 1, Nat.succ_lt_succ ht,
            by rw [show r + (t + 1) + 1 = r + 1 + t + 1 by omega]; exact hxt⟩
  obtain ⟨hnd, hlen, hcov, harcs, hmem⟩ := haux 0 (L - 1) (by omega) n (by omega)
  refine ⟨L, hLspec.1, hLspec.2.1, hLspec.2.2, hnd, hlen, fun m hm ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · obtain ⟨j, hj, hmem'⟩ := hcov m hm; exact ⟨j, by simpa using hj, by simpa using hmem'⟩
  · obtain ⟨m, hm, hjm⟩ := hmem j (by simpa using hj); exact ⟨m, hm, by simpa using hjm⟩
  · simpa using harcs

/-- Every flow-feasible CVRP solution decomposes into valid capacity-feasible routes (one per
active vehicle) forming an SPP-feasible solution with identical travel objective value. -/
theorem exists_isSPPFeasible_of_isFlowFeasible {inst : CVRPInstance n}
    (hwp : IsWellPosed inst)
    {x : Fin inst.numVehicles → Fin (n + 1) → Fin (n + 1) → ℝ}
    (hx : IsFlowFeasible inst x) :
    ∃ (R : Finset (Route n)) (θ : Fin inst.numVehicles → Route n → ℝ),
      IsSPPFeasible inst R θ ∧ sppObjective inst R θ = flowObjective inst x := by
  classical
  obtain ⟨hdeg_eq, hdeg_bin⟩ := flow_deg_eq_and_binary hx
  rw [isWellPosed_iff] at hwp
  rw [isFlowFeasible_iff] at hx
  let inDeg (v : Fin inst.numVehicles) (u : Fin (n + 1)) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u), x v i u
  let outDeg (v : Fin inst.numVehicles) (u : Fin (n + 1)) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u), x v u j
  have hout_eq_in : ∀ v u, outDeg v u = inDeg v u := fun v u ↦ (hdeg_eq v u).symm
  have hxnn : ∀ v' i j, 0 ≤ x v' i j := fun v' i j ↦ by
    rcases hx.2.2.2.2.2 v' i j with h | h <;> linarith
  have hx_uniq_out : ∀ v u, outDeg v u = 1 →
      ∃! w : Fin (n + 1), w ≠ u ∧ x v u w = 1 := fun v u hu ↦ by
    rcases sum_binary_le_one (Finset.univ.filter (fun j : Fin (n + 1) ↦ j ≠ u))
      (fun j ↦ x v u j) (fun j _ ↦ hx.2.2.2.2.2 v u j) hu.le with ⟨h0, _⟩ |
      ⟨_, w, ⟨hwm, hw1⟩, huniq⟩
    · linarith
    · exact ⟨w, ⟨(Finset.mem_filter.mp hwm).2, hw1⟩, fun w' hw' ↦
        huniq w' ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, hw'.2⟩⟩
  have hx_uniq_in : ∀ v u, inDeg v u = 1 →
      ∃! w : Fin (n + 1), w ≠ u ∧ x v w u = 1 := fun v u hu ↦ by
    rcases sum_binary_le_one (Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ u))
      (fun i ↦ x v i u) (fun i _ ↦ hx.2.2.2.2.2 v i u) hu.le with ⟨h0, _⟩ |
      ⟨_, w, ⟨hwm, hw1⟩, huniq⟩
    · linarith
    · exact ⟨w, ⟨(Finset.mem_filter.mp hwm).2, hw1⟩, fun w' hw' ↦
        huniq w' ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1⟩, hw'.2⟩⟩
  let step (v : Fin inst.numVehicles) (u : Fin (n + 1)) : Fin (n + 1) :=
    if h : outDeg v u = 1 then (hx_uniq_out v u h).choose else 0
  have hstep_spec : ∀ v u, outDeg v u = 1 →
      step v u ≠ u ∧ x v u (step v u) = 1 ∧
      (∀ j : Fin (n + 1), j ≠ u → j ≠ step v u → x v u j = 0) := fun v u hu ↦ by
    have hs : step v u = (hx_uniq_out v u hu).choose := dite_eq_left hu
    have hsp := (hx_uniq_out v u hu).choose_spec.1
    rw [← hs] at hsp
    refine ⟨hsp.1, hsp.2, fun j hju hjstep ↦ ?_⟩
    rcases hx.2.2.2.2.2 v u j with h0 | h1
    · exact h0
    · exact absurd ((hx_uniq_out v u hu).choose_spec.2 j ⟨hju, h1⟩ |>.trans hs.symm) hjstep
  have hstep_in : ∀ v u, outDeg v u = 1 → inDeg v (step v u) = 1 := fun v u hu ↦ by
    obtain ⟨hne, hx1, _⟩ := hstep_spec v u hu
    rcases hdeg_bin v (step v u) with h0 | h1
    · exfalso
      have hle : x v u (step v u) ≤ inDeg v (step v u) :=
        Finset.single_le_sum (f := fun i ↦ x v i (step v u)) (fun i _ ↦ hxnn v i (step v u))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun h ↦ hne h.symm⟩)
      linarith
    · exact h1
  have hstep_inj : ∀ v (a b : Fin (n + 1)), outDeg v a = 1 → outDeg v b = 1 →
      step v a = step v b → a = b := fun v a b ha hb heq ↦ by
    obtain ⟨hna, hxa, _⟩ := hstep_spec v a ha
    obtain ⟨hnb, hxb, _⟩ := hstep_spec v b hb
    exact (hx_uniq_in v (step v a) (hstep_in v a ha)).unique ⟨hna.symm, hxa⟩
      ⟨(heq ▸ hnb).symm, heq ▸ hxb⟩
  have no_closed_sub : ∀ v (U : Finset (Fin n)),
      (∀ j ∈ U, outDeg v j.succ = 1) →
      (∀ j ∈ U, ∃ k ∈ U, step v j.succ = k.succ) → U = ∅ := by
    intro v U hUout hUin; by_contra hne
    have hU2 : 2 ≤ U.card := by
      obtain ⟨j, hjU⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨k, hkU, hjk⟩ := hUin j hjU
      exact Finset.one_lt_card.mpr ⟨j, hjU, k, hkU, fun heq ↦
        (hstep_spec v j.succ (hUout j hjU)).1 (heq ▸ hjk)⟩
    have hsub := hx.2.2.2.2.1 U hU2
    have hv_sum : (U.card : ℝ) ≤ ∑ i ∈ U, ∑ k ∈ U.filter (fun k ↦ i ≠ k),
        x v i.succ k.succ := by
      calc (U.card : ℝ) = ∑ _i ∈ U, (1 : ℝ) := by simp
        _ ≤ ∑ i ∈ U, ∑ k ∈ U.filter (fun k ↦ i ≠ k), x v i.succ k.succ :=
          Finset.sum_le_sum fun i hiU ↦ by
            obtain ⟨k, hkU, hik⟩ := hUin i hiU
            have hne_ik : i ≠ k := fun heq ↦
              (hstep_spec v i.succ (hUout i hiU)).1 (heq ▸ hik)
            calc (1 : ℝ) = x v i.succ k.succ :=
                  (hik ▸ (hstep_spec v i.succ (hUout i hiU)).2.1).symm
              _ ≤ ∑ k' ∈ U.filter (fun k' ↦ i ≠ k'), x v i.succ k'.succ :=
                Finset.single_le_sum (fun k' _ ↦ hxnn v i.succ k'.succ)
                  (Finset.mem_filter.mpr ⟨hkU, hne_ik⟩)
    have htot : ∑ i ∈ U, ∑ k ∈ U.filter (fun k : Fin n ↦ i ≠ k), x v i.succ k.succ ≤
        ∑ v' : Fin inst.numVehicles, ∑ i ∈ U, ∑ k ∈ U.filter (fun k : Fin n ↦ i ≠ k),
          x v' i.succ k.succ :=
      Finset.single_le_sum
        (f := fun v' : Fin inst.numVehicles ↦
          ∑ i ∈ U, ∑ k ∈ U.filter (fun k : Fin n ↦ i ≠ k), x v' i.succ k.succ)
        (fun v' _ ↦ Finset.sum_nonneg fun (i : Fin n) _ ↦
          Finset.sum_nonneg fun (k : Fin n) _ ↦ hxnn v' i.succ k.succ) (Finset.mem_univ v)
    linarith
  let routeOf (v : Fin inst.numVehicles) : Route n :=
    ⟨extractCustomers (step v) (step v 0) n⟩
  have hactive_route : ∀ v, outDeg v 0 = 1 →
      (routeOf v).IsValid ∧
      (∀ j : Fin n, inDeg v j.succ = 1 ↔ j ∈ (routeOf v).customers) ∧
      (∀ i j : Fin (n + 1), i ≠ j → x v i j = routeArcIndicator (routeOf v) i j) := by
    intro v hv0
    let A : Finset (Fin (n + 1)) := Finset.univ.filter fun u ↦ outDeg v u = 1
    have h0A : (0 : Fin (n + 1)) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
    have hstepA : ∀ a ∈ A, step v a ∈ A := fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hout_eq_in v (step v a)).trans (hstep_in v a (Finset.mem_filter.mp ha).2)⟩
    have hiterA : ∀ m : ℕ, (step v)^[m] 0 ∈ A := fun m ↦ by
      induction m with
      | zero => simpa using h0A
      | succ m ih => rw [Function.iterate_succ_apply']; exact hstepA _ ih
    have hinjA : ∀ a ∈ A, ∀ b ∈ A, step v a = step v b → a = b := fun a ha b hb ↦
      hstep_inj v a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    obtain ⟨L, hL1, _, hL0, hnd, hlen, hcovL, hmemL, harcs⟩ :=
      extractCustomers_props (step v) A h0A hstepA hinjA
    have harcs' : ((routeOf v).toFullWalk.zip (routeOf v).toFullWalk.tail).Forall
        (fun p ↦ p.2 = step v p.1) := by
      simpa [routeOf, Route.toFullWalk_def] using harcs
    have hL2 : 2 ≤ L := by
      by_contra hlt
      have hLeq1 : L = 1 := by omega
      exact (hstep_spec v 0 hv0).1 (by simpa [hLeq1] using hL0)
    have hne_nil : (routeOf v).customers ≠ [] := fun heq ↦ by
      have hlen0 : (routeOf v).customers.length = 0 := by rw [heq]; rfl
      change (routeOf v).customers.length = L - 1 at hlen; omega
    have hvalid : (routeOf v).IsValid := (Route.isValid_iff _).mpr ⟨hne_nil, hnd⟩
    have hmem_in : ∀ j ∈ (routeOf v).customers, inDeg v j.succ = 1 := fun j hj ↦ by
      obtain ⟨m, _, hjm⟩ := hmemL j hj
      have hA := hiterA (m + 1); rw [hjm] at hA
      exact (hout_eq_in v j.succ).symm.trans (Finset.mem_filter.mp hA).2
    have hmem_iff : ∀ j : Fin n, inDeg v j.succ = 1 ↔ j ∈ (routeOf v).customers := fun j ↦ by
      refine ⟨fun hin ↦ ?_, hmem_in j⟩; by_contra hnot
      let U : Finset (Fin n) := Finset.univ.filter fun u ↦
        inDeg v u.succ = 1 ∧ u ∉ (routeOf v).customers
      have hUempty := no_closed_sub v U
        (fun u hu ↦ (hout_eq_in v u.succ).trans (Finset.mem_filter.mp hu).2.1)
        (fun u hu ↦ by
          rcases Finset.mem_filter.mp hu with ⟨_, hu_in, hu_not⟩
          have hu_out : outDeg v u.succ = 1 := (hout_eq_in v u.succ).trans hu_in
          have huA : u.succ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_out⟩
          have hne0 : step v u.succ ≠ 0 := fun h0 ↦ by
            have hLprev : L = (L - 1) + 1 := by omega
            have hstep_prev : step v ((step v)^[L - 1] 0) = 0 := by
              have hl' : (step v)^[(L - 1) + 1] 0 = 0 := hLprev ▸ hL0
              rwa [Function.iterate_succ_apply'] at hl'
            have hu_eq : u.succ = (step v)^[L - 1] 0 :=
              hinjA u.succ huA ((step v)^[L - 1] 0) (hiterA (L - 1)) (h0.trans hstep_prev.symm)
            obtain ⟨k₀, hk₀, hk₀mem⟩ := hcovL (L - 2) (by omega)
            exact hu_not ((Fin.succ_injective _ (hu_eq.trans (by
              simpa [show L - 2 + 1 = L - 1 by omega] using hk₀))) ▸ hk₀mem)
          obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
          have hk_not : k ∉ (routeOf v).customers := fun hkmem ↦ by
            obtain ⟨m, hmL, hkm⟩ := hmemL k hkmem
            have hstep_m : (step v)^[m + 1] 0 = step v u.succ := hkm.trans hk
            have hstep_m' : step v ((step v)^[m] 0) = step v u.succ := by
              rwa [Function.iterate_succ_apply'] at hstep_m
            have hu_eq : u.succ = (step v)^[m] 0 :=
              hinjA u.succ huA ((step v)^[m] 0) (hiterA m) hstep_m'.symm
            cases m with
            | zero => simp at hu_eq
            | succ m' =>
              obtain ⟨k', hk', hk'mem⟩ := hcovL m' (by omega)
              exact hu_not (Fin.succ_injective _ (hu_eq.trans hk') ▸ hk'mem)
          exact ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hk ▸ hstep_in v u.succ hu_out, hk_not⟩, hk.symm⟩)
      have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin, hnot⟩
      rw [hUempty] at hjU; exact Finset.notMem_empty j hjU
    have harc_eq : ∀ i j : Fin (n + 1), i ≠ j →
        x v i j = routeArcIndicator (routeOf v) i j := fun i j hij ↦ by
      have hsum_out := sum_routeArcIndicator_out (routeOf v) hvalid i
      by_cases hi_mem : i = 0 ∨ ∃ k : Fin n, k.succ = i ∧ k ∈ (routeOf v).customers
      · have hi_out : outDeg v i = 1 := by
          rcases hi_mem with rfl | ⟨k, rfl, hk⟩
          · exact hv0
          · exact (hout_eq_in v k.succ).trans ((hmem_iff k).mpr hk)
        have hstep_arc :
            (i, step v i) ∈ (routeOf v).toFullWalk.zip (routeOf v).toFullWalk.tail := by
          by_contra hnot_arc
          have h0_sum : ∑ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) ↦ j' ≠ i),
              routeArcIndicator (routeOf v) i j' = 0 := Finset.sum_eq_zero fun j' _ ↦ by
            by_cases ha : (i, j') ∈ (routeOf v).toFullWalk.zip (routeOf v).toFullWalk.tail
            · exact absurd ((List.forall_iff_forall_mem.mp harcs' (i, j') ha) ▸ ha) hnot_arc
            · exact routeArcIndicator_of_notMem ha
          rw [ite_eq_left hi_mem] at hsum_out; linarith
        by_cases hjstep : j = step v i
        · subst hjstep; rw [(hstep_spec v i hi_out).2.1, routeArcIndicator_of_mem hstep_arc]
        · rw [(hstep_spec v i hi_out).2.2 j hij.symm hjstep]
          have hnot_arc :
              (i, j) ∉ (routeOf v).toFullWalk.zip (routeOf v).toFullWalk.tail := fun ha ↦
            hjstep (List.forall_iff_forall_mem.mp harcs' (i, j) ha)
          rw [routeArcIndicator_of_notMem hnot_arc]
      · have hi_out0 : outDeg v i = 0 := by
          rcases hdeg_bin v i with h0 | h1
          · exact (hout_eq_in v i).trans h0
          · exfalso; apply hi_mem
            cases i using Fin.cases with
            | zero => exact Or.inl rfl
            | succ k => exact Or.inr ⟨k, rfl, (hmem_iff k).mp h1⟩
        have hle : x v i j ≤ outDeg v i :=
          Finset.single_le_sum (f := fun j' ↦ x v i j') (fun j' _ ↦ hxnn v i j')
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩)
        have hx0 : x v i j = 0 := by have := hxnn v i j; linarith
        have hnot_arc :
            (i, j) ∉ (routeOf v).toFullWalk.zip (routeOf v).toFullWalk.tail := fun ha ↦ by
          have h1 : routeArcIndicator (routeOf v) i j = 1 := routeArcIndicator_of_mem ha
          have hle' : routeArcIndicator (routeOf v) i j ≤
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) ↦ j' ≠ i),
                routeArcIndicator (routeOf v) i j' :=
            Finset.single_le_sum (f := fun j' ↦ routeArcIndicator (routeOf v) i j')
              (fun j' _ ↦ by
                rcases routeArcIndicator_binary (routeOf v) i j' with h0 | h1' <;> linarith)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩)
          rw [hsum_out, ite_eq_right hi_mem] at hle'; linarith
        rw [hx0, routeArcIndicator_of_notMem hnot_arc]
    exact ⟨hvalid, hmem_iff, harc_eq⟩
  have hinactive_zero : ∀ v, outDeg v 0 = 0 →
      (∀ j : Fin n, inDeg v j.succ = 0) ∧ (∀ i j : Fin (n + 1), i ≠ j → x v i j = 0) := by
    intro v hv0
    have hin0 : ∀ j : Fin n, inDeg v j.succ = 0 := fun j ↦ by
      rcases hdeg_bin v j.succ with h0 | h1
      · exact h0
      · exfalso
        let U : Finset (Fin n) := Finset.univ.filter fun u ↦ inDeg v u.succ = 1
        have hUempty := no_closed_sub v U
          (fun u hu ↦ (hout_eq_in v u.succ).trans (Finset.mem_filter.mp hu).2)
          (fun u hu ↦ by
            have hu_out : outDeg v u.succ = 1 :=
              (hout_eq_in v u.succ).trans (Finset.mem_filter.mp hu).2
            have hne0 : step v u.succ ≠ 0 := fun h0 ↦ by
              have hin_zero := hstep_in v u.succ hu_out
              rw [h0, ← hout_eq_in v 0, hv0] at hin_zero; linarith
            obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hne0
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk ▸ hstep_in v u.succ hu_out⟩,
              hk.symm⟩)
        have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        rw [hUempty] at hjU; exact Finset.notMem_empty j hjU
    refine ⟨hin0, fun i j hij ↦ ?_⟩
    have hi_out0 : outDeg v i = 0 := by
      cases i using Fin.cases with
      | zero => exact hv0
      | succ k => exact (hout_eq_in v k.succ).trans (hin0 k)
    have hle : x v i j ≤ outDeg v i :=
      Finset.single_le_sum (f := fun j' ↦ x v i j') (fun j' _ ↦ hxnn v i j')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩)
    have := hxnn v i j; linarith
  let active := (Finset.univ : Finset (Fin inst.numVehicles)).filter fun v ↦ outDeg v 0 = 1
  let R : Finset (Route n) := active.image routeOf
  let θ : Fin inst.numVehicles → Route n → ℝ := fun v r ↦
    if outDeg v 0 = 1 ∧ r = routeOf v then 1 else 0
  have hsum_v : ∀ (v : Fin inst.numVehicles) (f : Route n → ℝ),
      ∑ r ∈ R, f r * θ v r = if outDeg v 0 = 1 then f (routeOf v) else 0 := fun v f ↦ by
    by_cases hv : outDeg v 0 = 1
    · have hmem : routeOf v ∈ R :=
        Finset.mem_image_of_mem routeOf (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
      rw [ite_eq_left hv, ← Finset.add_sum_erase R _ hmem]
      have h0 : ∑ r ∈ R.erase (routeOf v), f r * θ v r = 0 := Finset.sum_eq_zero fun r hr ↦ by
        simp [θ, (Finset.mem_erase.mp hr).1]
      rw [h0, add_zero]; simp [θ, hv]
    · rw [ite_eq_right hv]; exact Finset.sum_eq_zero fun r _ ↦ by simp [θ, hv]
  refine ⟨R, θ, (isSPPFeasible_iff inst R θ).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨v, hv_act, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hvalid, _, harc⟩ := hactive_route v (Finset.mem_filter.mp hv_act).2
    refine ⟨hvalid, ?_⟩
    rw [isCapFeasibleRoute_iff, ← sum_demand_routeArcIndicator inst hwp.1 (routeOf v) hvalid]
    calc ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
          inst.demand j * routeArcIndicator (routeOf v) i j
        = ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j),
            inst.demand j * x v i j := Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i hi ↦ by rw [harc i j (Finset.mem_filter.mp hi).2]
      _ ≤ inst.capacity := hx.2.2.2.1 v
  · intro j
    have hv_term : ∀ v : Fin inst.numVehicles,
        ∑ r ∈ R, routeIncidence j r * θ v r = inDeg v j.succ := fun v ↦ by
      rw [hsum_v v (routeIncidence j)]
      by_cases hv : outDeg v 0 = 1
      · rw [ite_eq_left hv]
        obtain ⟨_, hmem_iff, _⟩ := hactive_route v hv
        by_cases hj : j ∈ (routeOf v).customers
        · rw [routeIncidence_of_mem hj, (hmem_iff j).mpr hj]
        · rw [routeIncidence_of_notMem hj]
          rcases hdeg_bin v j.succ with h0 | h1
          · exact h0.symm
          · exact absurd ((hmem_iff j).mp h1) hj
      · have hv0 : outDeg v 0 = 0 := by
          rcases hdeg_bin v 0 with h0 | h1
          · exact (hout_eq_in v 0).trans h0
          · exact absurd ((hout_eq_in v 0).trans h1) hv
        rw [ite_eq_right hv, (hinactive_zero v hv0).1 j]
    simp_rw [hv_term]; exact hx.1 j
  · calc ∑ v : Fin inst.numVehicles, ∑ r ∈ R, θ v r
        ≤ ∑ _v : Fin inst.numVehicles, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
          have h := hsum_v v (fun _ ↦ (1 : ℝ))
          simp only [one_mul] at h; rw [h]; split_ifs <;> norm_num
      _ = (inst.numVehicles : ℝ) := by simp
  · intro v r _; simp only [θ]; split_ifs <;> simp
  · rw [sppObjective_def, flowObjective_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsum_v v (routeCost inst)]
    by_cases hv : outDeg v 0 = 1
    · rw [ite_eq_left hv]
      obtain ⟨hvalid, _, harc⟩ := hactive_route v hv
      rw [routeCost_eq_sum_arcIndicator inst (routeOf v) hvalid]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      rw [harc i j (Finset.mem_filter.mp hj).2]
    · have hv0 : outDeg v 0 = 0 := by
        rcases hdeg_bin v 0 with h0 | h1
        · exact (hout_eq_in v 0).trans h0
        · exact absurd ((hout_eq_in v 0).trans h1) hv
      rw [ite_eq_right hv]; symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      rw [(hinactive_zero v hv0).2 i j (Finset.mem_filter.mp hj).2, mul_zero]

end FlowSPPEquiv

end Papers.arxiv_2403_14013
