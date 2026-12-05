module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Wagner, Frauke Liers, "Quantum
   Subroutines in Branch-Price-and-Cut for Vehicle Routing", arXiv:2412.15665,
   https://arxiv.org/abs/2412.15665, DOI: https://doi.org/10.1109/TQE.2026.3688001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15665.Cvrp
public import Papers.arxiv_2412_15665.PricingModel
public import Papers.arxiv_2412_15665.Qubo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CPCTSP Pricing QUBO Exactness and Lemma 4.1 (Counterexample and Sharp Repair)

This module proves the encoding/decoding exactness of the CPCTSP pricing QUBO model
(`eq:qubo_costfunction_cpctsp`), disproves the literal penalty bound of Lemma 4.1
(`eq:PenaltyRatio`, `main.tex:691-724`), proves the sharp repaired penalty bound (`2 · ∑ π_v`),
and deduces global QUBO exactness for Friedrich Wagner and Frauke Liers, *Quantum Subroutines in
Branch-Price-and-Cut for Vehicle Routing* (`arXiv:2412.15665`).

## Main results

* `cpctsp_encode_route`: every nonempty elementary capacity-feasible route `r` of length `≤ m`
  encodes as a feasible binary vector `(x, y, w)` (`C^CPCTSP_2 = 0`) with exact cost `c̄_r`.
* `cpctsp_decode_route`: every feasible binary vector (`C^CPCTSP_2 = 0`) decodes to a nonempty
  elementary capacity-feasible route `r` with `c̄_r ≤ C^CPCTSP_1` (by the triangle inequality).
* `lemma_4_1_counterexample`: concrete disproof under standard Lean axioms showing that the
  literal inequality `P > (n + 1) · max t + ∑ π_v` (`eq:PenaltyRatio`) fails on a valid 3-customer
  unit-metric CVRP instance (`g = 1`, `m = n = 3`).
* `cpctsp_penalty_sufficient` and `cpctsp_penalty_sufficient_of_le_n`: sharp repaired Lemma 4.1
  under `P > (m + 1) · max t + 2 · ∑ π_v` (and hence `P > (n + 1) · max t + 2 · ∑ π_v`).
* `cpctsp_qubo_exact`: under the repaired penalty threshold, every global minimizer of
  `C^CPCTSP` is feasible and decodes to an optimal nonempty route for the pricing problem
  (`eq:pricing`).
* `cpctsp_repaired_witness`: concrete non-degenerate joint satisfiability witness for the
  repaired Lemma 4.1 and QUBO exactness.
-/

public section

namespace Papers.arxiv_2412_15665

/-! ### Walk-cost helpers and route encoding/decoding exactness (`main.tex:654-660`) -/

private def rawWalkCost {n : ℕ} (inst : CvrpInstance n) (u : Option (Fin n)) :
    List (Option (Fin n)) → ℝ
  | [] => inst.dist u none
  | v :: vs => inst.dist u v + rawWalkCost inst v vs

private noncomputable def modWalkCost {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ)
    (u : Option (Fin n)) : List (Option (Fin n)) → ℝ
  | [] => modDist inst π u none
  | v :: vs => modDist inst π u v + modWalkCost inst π v vs

private def routeDistFrom {n : ℕ} (inst : CvrpInstance n) (u : Option (Fin n)) :
    List (Fin n) → ℝ
  | [] => inst.dist u none
  | w :: ws => inst.dist u (some w) + inst.chainDist w ws

private theorem routeDistFrom_none {n : ℕ} (inst : CvrpInstance n) (r : Route n) :
    routeDistFrom inst none r = inst.routeLength r := by
  cases r with
  | nil => simp [routeDistFrom, inst.dist_self]
  | cons v vs => rw [routeDistFrom, inst.routeLength_cons]

private theorem chainDist_eq_routeDistFrom {n : ℕ} (inst : CvrpInstance n) (w : Fin n)
    (ws : List (Fin n)) : inst.chainDist w ws = routeDistFrom inst (some w) ws := by
  cases ws with
  | nil => rw [inst.chainDist_nil, routeDistFrom]
  | cons u us => rw [inst.chainDist_cons, routeDistFrom]

private theorem routeDistFrom_triangle {n : ℕ} (inst : CvrpInstance n)
    (u v : Option (Fin n)) (r : Route n) :
    routeDistFrom inst u r ≤ inst.dist u v + routeDistFrom inst v r := by
  cases r with
  | nil => exact inst.dist_triangle u v none
  | cons w ws =>
    simp only [routeDistFrom]
    linarith [inst.dist_triangle u v (some w)]

private theorem routeDistFrom_filterMap_le_rawWalkCost {n : ℕ} (inst : CvrpInstance n) :
    ∀ (ls : List (Option (Fin n))) (u : Option (Fin n)),
      routeDistFrom inst u (ls.filterMap id) ≤ rawWalkCost inst u ls
  | [], _ => le_rfl
  | none :: vs, u => by
    have hfm : (none :: vs).filterMap id = vs.filterMap id := by simp
    rw [hfm, rawWalkCost]
    linarith [routeDistFrom_triangle inst u none (vs.filterMap id),
      routeDistFrom_filterMap_le_rawWalkCost inst vs none]
  | some w :: vs, u => by
    have hfm : (some w :: vs).filterMap id = w :: vs.filterMap id := by simp
    rw [hfm, routeDistFrom, rawWalkCost, chainDist_eq_routeDistFrom inst w (vs.filterMap id)]
    linarith [routeDistFrom_filterMap_le_rawWalkCost inst vs (some w)]

private theorem rawWalkCost_map_some_append_replicate {n : ℕ} (inst : CvrpInstance n) :
    ∀ (r : Route n) (k : ℕ) (u : Option (Fin n)),
      rawWalkCost inst u (r.map some ++ List.replicate k none) = routeDistFrom inst u r
  | [], 0, _ => rfl
  | [], k + 1, u => by
    simp only [List.map_nil, List.nil_append, List.replicate_succ, rawWalkCost, routeDistFrom]
    have hih := rawWalkCost_map_some_append_replicate inst [] k none
    simp only [List.map_nil, List.nil_append, routeDistFrom, inst.dist_self] at hih
    linarith
  | w :: ws, k, u => by
    simp only [List.map_cons, List.cons_append, rawWalkCost, routeDistFrom]
    have hih := rawWalkCost_map_some_append_replicate inst ws k (some w)
    rw [chainDist_eq_routeDistFrom inst w ws, hih]

private theorem modDist_eq_sub_avg {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ)
    {u v : Option (Fin n)} (h : u = v → u = none) :
    modDist inst π u v = inst.dist u v - (extPrice π u + extPrice π v) / 2 := by
  rw [modDist_eq]
  split_ifs with huv
  · have hu := h huv
    subst huv; subst hu
    simp [inst.dist_self]
  · rfl

private theorem modWalkCost_eq_rawWalkCost_sub {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ) :
    ∀ (ls : List (Option (Fin n))) (u : Option (Fin n)),
      (ls.filterMap id).Nodup → (∀ v, u = some v → v ∉ ls.filterMap id) →
      modWalkCost inst π u ls =
        rawWalkCost inst u ls - extPrice π u / 2 - (ls.map (extPrice π)).sum
  | [], u, _, _ => by
    simp only [modWalkCost, rawWalkCost, List.map_nil, List.sum_nil, sub_zero]
    rw [modDist_eq_sub_avg inst π (fun h ↦ h)]
    simp only [extPrice_none, add_zero]
  | none :: vs, u, hnd, _ => by
    have hfm : (none :: vs).filterMap id = vs.filterMap id := by simp
    rw [hfm] at hnd
    simp only [modWalkCost, rawWalkCost, List.map_cons, List.sum_cons, extPrice_none, zero_add]
    rw [modDist_eq_sub_avg inst π (fun h ↦ h)]
    have hih := modWalkCost_eq_rawWalkCost_sub inst π vs none hnd (fun _ h ↦ by simp at h)
    simp only [extPrice_none, zero_div, sub_zero] at hih ⊢
    linarith
  | some w :: vs, u, hnd, hu => by
    have hfm : (some w :: vs).filterMap id = w :: vs.filterMap id := by simp
    rw [hfm] at hnd
    have hnd' := List.nodup_cons.mp hnd
    have hne : u ≠ some w := fun h ↦ hu w h (by rw [hfm]; simp)
    simp only [modWalkCost, rawWalkCost, List.map_cons, List.sum_cons]
    rw [modDist_eq_sub_avg inst π (fun h ↦ (hne h).elim)]
    have hih := modWalkCost_eq_rawWalkCost_sub inst π vs (some w) hnd'.2
      (fun v hv ↦ by cases hv; exact hnd'.1)
    linarith

private theorem sum_modDist_fin_eq_modWalkCost {n : ℕ} (inst : CvrpInstance n) (π : Fin n → ℝ) :
    ∀ (m : ℕ) (p : Fin m → Option (Fin n)) (u : Option (Fin n)),
      let q : Fin (m + 2) → Option (Fin n) := fun j ↦
        if h0 : j.val = 0 then u
        else if hm : j.val ≤ m then p ⟨j.val - 1, by omega⟩
        else none
      ∑ j : Fin (m + 1), modDist inst π (q j.castSucc) (q j.succ) =
        modWalkCost inst π u (List.ofFn p)
  | 0, p, u => by
    simp [modWalkCost]
  | k + 1, p, u => by
    intro q
    rw [Fin.sum_univ_succ, List.ofFn_succ, modWalkCost]
    have hfirst : modDist inst π (q (0 : Fin (k + 2)).castSucc) (q (0 : Fin (k + 2)).succ) =
        modDist inst π u (p 0) := by
      simp [q]
    rw [hfirst]
    congr 1
    have hih := sum_modDist_fin_eq_modWalkCost inst π k (fun j ↦ p j.succ) (p 0)
    rw [← hih]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : q j.succ.castSucc =
        if h0 : j.castSucc.val = 0 then p 0
        else if hm : j.castSucc.val ≤ k then p (⟨j.castSucc.val - 1, by omega⟩ : Fin k).succ
        else none := by
      by_cases hj : j.val = 0
      · simp only [q, Fin.val_castSucc, Fin.val_succ, hj, zero_add, dite_false,
          Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, dite_true, Nat.sub_self]
        rfl
      · have hle : j.val + 1 ≤ k + 1 := by omega
        have hle2 : j.val ≤ k := by omega
        simp only [q, Fin.val_castSucc, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          dite_false, hle, dite_true, Nat.add_sub_cancel, hj, hle2]
        congr 1; ext; simp; omega
    have h2 : q j.succ.succ =
        if h0 : j.succ.val = 0 then p 0
        else if hm : j.succ.val ≤ k then p (⟨j.succ.val - 1, by omega⟩ : Fin k).succ
        else none := by
      by_cases hjk : j.val + 1 ≤ k
      · have hle : j.val + 2 ≤ k + 1 := by omega
        simp only [q, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
          hle, hjk, dite_true]
        congr 1
      · have hnot : ¬ (j.val + 2 ≤ k + 1) := by omega
        simp [q, hjk, hnot]
    rw [h1, h2]

private theorem exists_unique_of_sum_bitVal_eq_one {α : Type*} [Fintype α]
    {f : α → Bool} (h : ∑ a : α, bitVal (f a) = 1) :
    ∃ a₀ : α, ∀ a : α, f a = true ↔ a = a₀ := by
  classical
  have hcard : (Finset.univ.filter fun a : α ↦ f a = true).card = 1 := by
    have hsum : ∑ a : α, bitVal (f a) =
        ((Finset.univ.filter fun a : α ↦ f a = true).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      cases f a <;> simp
    rw [hsum] at h
    exact_mod_cast h
  rcases Finset.card_eq_one.mp hcard with ⟨a₀, ha₀⟩
  refine ⟨a₀, fun a ↦ ?_⟩
  have hmem : a ∈ Finset.univ.filter (fun a : α ↦ f a = true) ↔ a ∈ ({a₀} : Finset α) := by
    rw [ha₀]
  simpa using hmem

/-- Encoding theorem for the CPCTSP pricing QUBO model (`eq:qubo_costfunction_cpctsp`):
every nonempty elementary capacity-feasible route `r` of length `≤ m` can be encoded as a binary
vector `(x, y, w)` with zero penalty `C^CPCTSP_2(x, y, w) = 0` and exact QUBO objective equal to
the reduced cost `c̄_r = c_r - ∑_{v ∈ r} π_v`. -/
theorem cpctsp_encode_route {n m : ℕ} (hn : 0 < n) (inst : IntCvrpInstance n)
    (hmin_le : inst.minScaledDemand hn ≤ inst.scaledCapacity) (π : Fin n → ℝ)
    {r : Route n} (hr_ne : r ≠ []) (hr_nd : r.Nodup) (hr_len : r.length ≤ m)
    (hr_feas : inst.toCvrp.IsFeasibleRoute r) :
    ∃ (x : Option (Fin n) → Fin m → Bool) (y : Fin n → Bool)
      (w : Fin (capNumBits (inst.scaledCapacity - inst.minScaledDemand hn)) → Bool),
      cpctspC2 inst.scaledDemand (inst.minScaledDemand hn)
        (inst.scaledCapacity - inst.minScaledDemand hn) m x y w = 0 ∧
      cpctspC1 inst.toCvrp m π x = inst.toCvrp.routeReducedCost π r := by
  classical
  let dMin := inst.minScaledDemand hn
  let B := inst.scaledCapacity - dMin
  let p : Fin m → Option (Fin n) := fun j ↦
    if hj : j.val < r.length then some (r.get ⟨j.val, hj⟩) else none
  let x : Option (Fin n) → Fin m → Bool := fun u j ↦ decide (u = p j)
  let y : Fin n → Bool := fun v ↦ decide (v ∈ r)
  have hr_scaled : (r.map inst.scaledDemand).sum ≤ inst.scaledCapacity := by
    have hs := (inst.scaled_feasible_iff r).mp hr_feas
    rw [CvrpInstance.isFeasibleRoute_iff, inst.scaled.routeDemand_toCvrp_eq] at hs
    simp only [IntCvrpInstance.toCvrp_capacity, IntCvrpInstance.scaled_capacityNat] at hs
    have hmap : r.map inst.scaled.demandNat = r.map inst.scaledDemand :=
      List.map_congr_left fun i _ ↦ inst.scaled_demandNat i
    rw [hmap] at hs
    exact_mod_cast hs
  have hr_sum_eq : ∑ v : Fin n, inst.scaledDemand v * (y v).toNat =
      (r.map inst.scaledDemand).sum := by
    have h1 : ∑ v : Fin n, inst.scaledDemand v * (y v).toNat =
        ∑ v ∈ r.toFinset, inst.scaledDemand v := by
      have hstep : ∀ v : Fin n, inst.scaledDemand v * (y v).toNat =
          if v ∈ r.toFinset then inst.scaledDemand v else 0 := by
        intro v
        by_cases hv : v ∈ r <;> simp [y, hv]
      simp_rw [hstep, ← Finset.sum_filter]
      congr 1; ext v; simp
    rw [h1]
    have h2 : ∀ l : List (Fin n), l.Nodup →
        ∑ v ∈ l.toFinset, inst.scaledDemand v = (l.map inst.scaledDemand).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), ih hl.2]
        simp
    exact h2 r hr_nd
  have hr_ge_min : dMin ≤ (r.map inst.scaledDemand).sum := by
    cases r with
    | nil => exact (hr_ne rfl).elim
    | cons v vs =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (inst.minScaledDemand_le hn v) (Nat.le_add_right _ _)
  obtain ⟨w, hw⟩ := exists_capEncode_eq B (s := (r.map inst.scaledDemand).sum - dMin) (by omega)
  refine ⟨x, y, w, ?_, ?_⟩
  · rw [cpctspC2_eq_zero_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_, ?_⟩
    · rw [Finset.sum_eq_single (p j)]
      · simp [x]
      · intro u _ hne; simp [x, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · by_cases hv : v ∈ r
      · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hv
        let j₀ : Fin m := ⟨idx.val, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · have hlt : j₀.val < r.length := idx.isLt
          have hget : r[j₀.val]'hlt = v := by simpa [List.get_eq_getElem] using hidx
          simp [x, y, hv, p, hlt, hget]
        · intro j _ hjne
          have hne_p : some v ≠ p j := by
            intro heq
            by_cases hlt : j.val < r.length
            · simp only [p, hlt, dite_true, Option.some.injEq] at heq
              have hidx_eq : idx = ⟨j.val, hlt⟩ :=
                (List.Nodup.get_inj_iff hr_nd).mp (hidx.trans heq)
              apply hjne
              ext
              exact (congr_arg Fin.val hidx_eq).symm
            · simp [p, hlt] at heq
          simp [x, hne_p]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [y, hv, decide_false, bitVal_false]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne_p : some v ≠ p j := by
          intro heq
          by_cases hlt : j.val < r.length
          · simp only [p, hlt, dite_true, Option.some.injEq] at heq
            exact hv (heq ▸ List.get_mem r ⟨j.val, hlt⟩)
          · simp [p, hlt] at heq
        simp [x, hne_p]
    · rw [hr_sum_eq, hw]
      omega
  · rw [cpctspC1_eq_padded_sum]
    let q : Fin (m + 2) → Option (Fin n) := fun j ↦
      if h0 : j.val = 0 then none
      else if hm : j.val ≤ m then p ⟨j.val - 1, by omega⟩
      else none
    have hpad : ∀ (u : Option (Fin n)) (j : Fin (m + 2)), padX x u j = decide (u = q j) := by
      intro u j
      rw [padX_eq]
      dsimp only [q]
      split_ifs with h0 hm
      · cases u <;> simp
      · simp [x]
      · cases u <;> simp
    have hsum : ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
        modDist inst.toCvrp π u v * bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ) =
        ∑ j : Fin (m + 1), modDist inst.toCvrp π (q j.castSucc) (q j.succ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single (q j.castSucc)]
      · rw [Finset.sum_eq_single (q j.succ)]
        · simp [hpad]
        · intro v _ hne; simp [hpad, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hne
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hpad, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, sum_modDist_fin_eq_modWalkCost inst.toCvrp π m p none]
    have hofFn : List.ofFn p = r.map some ++ List.replicate (m - r.length) none := by
      refine List.ext_get ?_ fun i h1 h2 ↦ ?_
      · simp; omega
      · simp only [List.get_eq_getElem, List.getElem_ofFn]
        by_cases hlt : i < r.length
        · have hlt' : i < (r.map some).length := by simp [hlt]
          rw [List.getElem_append_left hlt']
          simp [p, hlt]
        · have hge' : (r.map some).length ≤ i := by simp; omega
          rw [List.getElem_append_right hge']
          simp [p, hlt]
    rw [hofFn]
    have hfm : (r.map some ++ List.replicate (m - r.length) none).filterMap id = r := by
      rw [List.filterMap_append, List.filterMap_map]
      have hrep : (List.replicate (m - r.length) (none : Option (Fin n))).filterMap id = [] := by
        induction (m - r.length) with
        | zero => rfl
        | succ t _ => simp
      rw [hrep, List.append_nil]
      have hcomp : (id ∘ some : Fin n → Option (Fin n)) = some := rfl
      rw [hcomp]
      exact List.filterMap_some
    rw [modWalkCost_eq_rawWalkCost_sub inst.toCvrp π _ none (by rwa [hfm]) (fun _ h ↦ by simp at h)]
    rw [rawWalkCost_map_some_append_replicate inst.toCvrp r (m - r.length) none,
      routeDistFrom_none, extPrice_none, zero_div, sub_zero, inst.toCvrp.routeReducedCost_eq]
    have hprice : ((r.map some ++ List.replicate (m - r.length) none).map (extPrice π)).sum =
        ∑ v ∈ r.toFinset, π v := by
      rw [List.map_append, List.sum_append, List.map_map]
      have hrep : ((List.replicate (m - r.length) (none : Option (Fin n))).map (extPrice π)).sum =
          0 := by
        induction (m - r.length) with
        | zero => simp
        | succ t _ => simp [List.replicate_succ]
      rw [hrep, add_zero]
      have hcomp : extPrice π ∘ some = π := funext fun _ ↦ extPrice_some π _
      rw [hcomp]
      have hnodup_sum : ∀ l : List (Fin n), l.Nodup →
          (l.map π).sum = ∑ v ∈ l.toFinset, π v := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1),
            List.map_cons, List.sum_cons, ih hl.2]
      exact hnodup_sum r hr_nd
    rw [hprice]

/-- Decoding theorem for the CPCTSP pricing QUBO model (`eq:qubo_costfunction_cpctsp`):
every feasible binary vector `(x, y, w)` with `C^CPCTSP_2(x, y, w) = 0` decodes to a nonempty
elementary capacity-feasible route `r` of length `≤ m` whose reduced cost satisfies
`c̄_r ≤ C^CPCTSP_1(x, y, w)` (using the triangle inequality to shortcut any intermediate depot
visits). -/
theorem cpctsp_decode_route {n m : ℕ} (hn : 0 < n) (inst : IntCvrpInstance n)
    (hmin_le : inst.minScaledDemand hn ≤ inst.scaledCapacity) (π : Fin n → ℝ)
    {x : Option (Fin n) → Fin m → Bool} {y : Fin n → Bool}
    {w : Fin (capNumBits (inst.scaledCapacity - inst.minScaledDemand hn)) → Bool}
    (hfeas : cpctspC2 inst.scaledDemand (inst.minScaledDemand hn)
      (inst.scaledCapacity - inst.minScaledDemand hn) m x y w = 0) :
    ∃ r : Route n, r ≠ [] ∧ r.Nodup ∧ r.length ≤ m ∧ inst.toCvrp.IsFeasibleRoute r ∧
      inst.toCvrp.routeReducedCost π r ≤ cpctspC1 inst.toCvrp m π x := by
  classical
  let dMin := inst.minScaledDemand hn
  let B := inst.scaledCapacity - dMin
  obtain ⟨htime, hnode, hcap⟩ := (cpctspC2_eq_zero_iff inst.scaledDemand dMin B m x y w).mp hfeas
  have hp_ex : ∀ j : Fin m, ∃ u : Option (Fin n), ∀ v : Option (Fin n), x v j = true ↔ v = u :=
    fun j ↦ exists_unique_of_sum_bitVal_eq_one (htime j)
  choose p hp using hp_ex
  let r : Route n := (List.ofFn p).filterMap id
  have hmem_r : ∀ v : Fin n, v ∈ r ↔ y v = true := by
    intro v
    constructor
    · intro hv
      rw [List.mem_filterMap] at hv
      rcases hv with ⟨o, ho, hoid⟩
      cases o with
      | none => simp at hoid
      | some a =>
        simp only [id_eq, Option.some.injEq] at hoid
        subst hoid
        rcases List.mem_ofFn.mp ho with ⟨j, hj⟩
        have hxvj : x (some a) j = true := (hp j (some a)).mpr hj.symm
        have hsum_ge : 1 ≤ ∑ j' : Fin m, bitVal (x (some a) j') := by
          have hle := Finset.single_le_sum (fun j' _ ↦ bitVal_nonneg (x (some a) j'))
            (Finset.mem_univ j)
          simpa [hxvj] using hle
        rw [hnode a] at hsum_ge
        cases hyv : y a
        · simp [hyv] at hsum_ge
          linarith
        · rfl
    · intro hyv
      have hsum : ∑ j : Fin m, bitVal (x (some v) j) = 1 := by
        rw [hnode v, hyv, bitVal_true]
      obtain ⟨j₀, hj₀⟩ := exists_unique_of_sum_bitVal_eq_one hsum
      have hxtrue : x (some v) j₀ = true := (hj₀ j₀).mpr rfl
      have hpj₀ : p j₀ = some v := ((hp j₀ (some v)).mp hxtrue).symm
      rw [List.mem_filterMap]
      exact ⟨some v, List.mem_ofFn.mpr ⟨j₀, hpj₀⟩, rfl⟩
  have hr_nd : r.Nodup := by
    have hcount_le : ∀ v : Fin n, (List.ofFn p).count (some v) ≤ 1 := by
      intro v
      have hcnt : ((List.ofFn p).count (some v) : ℝ) = ∑ j : Fin m, bitVal (x (some v) j) := by
        have hcard : (List.ofFn p).count (some v) =
            (Finset.univ.filter fun j : Fin m ↦ x (some v) j = true).card := by
          have hlist_cnt : ∀ (k : ℕ) (f : Fin k → Option (Fin n)) (a : Option (Fin n)),
              (List.ofFn f).count a = (Finset.univ.filter fun j : Fin k ↦ f j = a).card := by
            intro k f a
            induction k with
            | zero => simp
            | succ k ih =>
              rw [List.ofFn_succ, List.count_cons, ih (fun j ↦ f j.succ)]
              conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
              by_cases h0 : f 0 = a
              · simp [h0, add_comm]
              · simp [h0]
          rw [hlist_cnt m p (some v)]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ (hp j (some v)).mpr h.symm, fun h ↦ ((hp j (some v)).mp h).symm⟩
        rw [hcard, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases x (some v) j <;> simp
      rw [hnode v] at hcnt
      have hle1 : ((List.ofFn p).count (some v) : ℝ) ≤ 1 := hcnt ▸ bitVal_le_one (y v)
      exact_mod_cast hle1
    rw [List.nodup_iff_count_le_one]
    intro v
    have hfilt_count : r.count v = (List.ofFn p).count (some v) := by
      change ((List.ofFn p).filterMap id).count v = (List.ofFn p).count (some v)
      generalize List.ofFn p = l
      induction l with
      | nil => simp
      | cons o os ih =>
        cases o with
        | none =>
          have hfm : (none :: os).filterMap id = os.filterMap id := by simp
          rw [hfm, List.count_cons_of_ne (by simp), ih]
        | some a =>
          have hfm : (some a :: os).filterMap id = a :: os.filterMap id := by simp
          rw [hfm]
          by_cases hav : a = v
          · subst hav
            rw [List.count_cons_self, List.count_cons_self, ih]
          · rw [List.count_cons_of_ne hav, List.count_cons_of_ne (by simp [hav]), ih]
    rw [hfilt_count]
    exact hcount_le v
  have hr_len : r.length ≤ m := by
    calc
      r.length ≤ (List.ofFn p).length := List.length_filterMap_le _ _
      _ = m := List.length_ofFn
  have hr_dem_eq : (r.map inst.scaledDemand).sum = ∑ v : Fin n, inst.scaledDemand v * (y v).toNat :=
    by
      have h1 : ∀ l : List (Fin n), l.Nodup →
          (l.map inst.scaledDemand).sum = ∑ v ∈ l.toFinset, inst.scaledDemand v := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.nodup_cons] at hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1),
            List.map_cons, List.sum_cons, ih hl.2]
      rw [h1 r hr_nd]
      have hstep : ∀ v : Fin n, inst.scaledDemand v * (y v).toNat =
          if v ∈ r.toFinset then inst.scaledDemand v else 0 := by
        intro v
        by_cases hv : v ∈ r
        · simp [hv, (hmem_r v).mp hv]
        · have hyf : y v = false := Bool.eq_false_iff.mpr fun ht ↦ hv ((hmem_r v).mpr ht)
          simp [hv, hyf]
      simp_rw [hstep, ← Finset.sum_filter]
      congr 1; ext v; simp
  have hr_ne : r ≠ [] := by
    intro hnil
    rw [hnil] at hr_dem_eq
    simp only [List.map_nil, List.sum_nil] at hr_dem_eq
    have h0 : dMin + capEncode B w = 0 := hcap.trans hr_dem_eq.symm
    have hpos : 0 < dMin := inst.minScaledDemand_pos hn
    omega
  have hr_feas : inst.toCvrp.IsFeasibleRoute r := by
    rw [inst.scaled_feasible_iff, CvrpInstance.isFeasibleRoute_iff,
      inst.scaled.routeDemand_toCvrp_eq]
    simp only [IntCvrpInstance.toCvrp_capacity, IntCvrpInstance.scaled_capacityNat]
    have hmap : r.map inst.scaled.demandNat = r.map inst.scaledDemand :=
      List.map_congr_left fun i _ ↦ inst.scaled_demandNat i
    rw [hmap]
    have hle : (r.map inst.scaledDemand).sum ≤ inst.scaledCapacity := by
      have hcap_le := capEncode_le B w
      have : dMin + capEncode B w ≤ inst.scaledCapacity := by omega
      omega
    exact_mod_cast hle
  refine ⟨r, hr_ne, hr_nd, hr_len, hr_feas, ?_⟩
  rw [cpctspC1_eq_padded_sum]
  let q : Fin (m + 2) → Option (Fin n) := fun j ↦
    if h0 : j.val = 0 then none
    else if hm : j.val ≤ m then p ⟨j.val - 1, by omega⟩
    else none
  have hpad : ∀ (u : Option (Fin n)) (j : Fin (m + 2)), padX x u j = decide (u = q j) := by
    intro u j
    rw [padX_eq]
    dsimp only [q]
    split_ifs with h0 hm
    · cases u <;> simp
    · cases hxu : x u ⟨j.val - 1, by omega⟩
      · have hne : u ≠ p ⟨j.val - 1, by omega⟩ := fun h ↦ by
          have := (hp ⟨j.val - 1, by omega⟩ u).mpr h
          simp [hxu] at this
        simp [hne]
      · have heq : u = p ⟨j.val - 1, by omega⟩ := (hp ⟨j.val - 1, by omega⟩ u).mp hxu
        simp [heq]
    · cases u <;> simp
  have hsum : ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
      modDist inst.toCvrp π u v * bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ) =
      ∑ j : Fin (m + 1), modDist inst.toCvrp π (q j.castSucc) (q j.succ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (q j.castSucc)]
    · rw [Finset.sum_eq_single (q j.succ)]
      · simp [hpad]
      · intro v _ hne; simp [hpad, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hne
      exact Finset.sum_eq_zero fun v _ ↦ by simp [hpad, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum, sum_modDist_fin_eq_modWalkCost inst.toCvrp π m p none]
  rw [modWalkCost_eq_rawWalkCost_sub inst.toCvrp π (List.ofFn p) none hr_nd
    (fun _ h ↦ by simp at h)]
  rw [extPrice_none, zero_div, sub_zero, inst.toCvrp.routeReducedCost_eq]
  have hraw : inst.toCvrp.routeLength r ≤ rawWalkCost inst.toCvrp none (List.ofFn p) := by
    rw [← routeDistFrom_none]
    exact routeDistFrom_filterMap_le_rawWalkCost inst.toCvrp (List.ofFn p) none
  have hprice : ((List.ofFn p).map (extPrice π)).sum = ∑ v ∈ r.toFinset, π v := by
    have h1 : ∀ l : List (Option (Fin n)), (l.filterMap id).Nodup →
        (l.map (extPrice π)).sum = ∑ v ∈ (l.filterMap id).toFinset, π v := by
      intro l hl
      induction l with
      | nil => simp
      | cons o os ih =>
        cases o with
        | none =>
          have hfm : (none :: os).filterMap id = os.filterMap id := by simp
          rw [hfm] at hl ⊢
          simp [ih hl]
        | some a =>
          have hfm : (some a :: os).filterMap id = a :: os.filterMap id := by simp
          rw [hfm] at hl ⊢
          have hl' := List.nodup_cons.mp hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl'.1),
            List.map_cons, List.sum_cons, extPrice_some, ih hl'.2]
    exact h1 (List.ofFn p) hr_nd
  linarith

/-! ### Lemma 4.1: Counterexample and Sharp Repaired Penalty Theorem (`eq:PenaltyRatio`) -/

/-- Uniform unit-metric 3-customer integer CVRP instance with `d = (1, 1, 1)`, `K = 3` (`g = 1`,
`d̃ = d`, `m = n = 3`), used to refute the literal penalty bound of Lemma 4.1 (`eq:PenaltyRatio`).
-/
def counterexampleCvrp3 : IntCvrpInstance 3 where
  dist u v := if u = v then 0 else 1
  dist_nonneg u v := by split_ifs <;> norm_num
  dist_self u := by simp
  dist_symm u v := by
    by_cases h : u = v
    · simp [h]
    · simp [h, Ne.symm h]
  dist_triangle u v w := by
    by_cases h1 : u = w <;> by_cases h2 : u = v <;> by_cases h3 : v = w <;> simp_all
  eq_of_dist_eq_zero u v h := by
    by_contra hne
    simp [hne] at h
  demandNat _ := 1
  demandNat_pos _ := zero_lt_one
  capacityNat := 3
  capacityNat_pos := by norm_num

/-- **Counterexample to literal Lemma 4.1** (`eq:PenaltyRatio`, `main.tex:691-699`):
on the valid 3-customer unit-metric CVRP instance `counterexampleCvrp3` (`g = 1`, `d̃_v = d_v = 1`,
`K̃ = K = 3`, `m = n = 3`, `d̃_min = 1`, `M = 2`) with nonnegative prices `π = (100, 0, 0)` and
penalty `P = 105`, the literal inequality `P > (n + 1) · max t + ∑ π_v = 104` holds, yet the
infeasible binary vector visiting customer `0` twice (`0 → cust 0 → depot → cust 0 → 0`,
`C^CPCTSP_2 = 1`) has strictly smaller QUBO cost (`-91`) than the feasible single-customer route
visiting customer `1` (`C^CPCTSP_2 = 0`, cost `2`). -/
theorem lemma_4_1_counterexample :
    let inst := counterexampleCvrp3
    let π : Fin 3 → ℝ := fun v ↦ if v = 0 then 100 else 0
    let P : ℝ := 105
    let dMin : ℕ := inst.minScaledDemand (by norm_num)
    let B : ℕ := inst.scaledCapacity - dMin
    (∀ v : Fin 3, 0 ≤ π v) ∧
      inst.demandGcd = 1 ∧
      ((3 + 1 : ℕ) : ℝ) * inst.toCvrp.maxDist + (∑ v : Fin 3, π v) < P ∧
      ∃ (x : Option (Fin 3) → Fin 3 → Bool) (y : Fin 3 → Bool) (w : Fin (capNumBits B) → Bool)
        (x' : Option (Fin 3) → Fin 3 → Bool) (y' : Fin 3 → Bool) (w' : Fin (capNumBits B) → Bool),
        cpctspC2 inst.scaledDemand dMin B 3 x y w = 0 ∧
        0 < cpctspC2 inst.scaledDemand dMin B 3 x' y' w' ∧
        cpctspCost inst.toCvrp inst.scaledDemand dMin B 3 π P x' y' w' <
          cpctspCost inst.toCvrp inst.scaledDemand dMin B 3 π P x y w := by
  classical
  intro inst π P dMin B
  have hgcd : inst.demandGcd = 1 := by
    have h1 := inst.demandGcd_dvd_demand 0
    have h2 : inst.demandNat 0 = 1 := rfl
    rw [h2] at h1
    exact Nat.dvd_one.mp h1
  have hscaledD : ∀ i : Fin 3, inst.scaledDemand i = 1 := by
    intro i
    rw [inst.scaledDemand_eq, hgcd]
    simp [inst, counterexampleCvrp3]
  have hscaledK : inst.scaledCapacity = 3 := by
    rw [inst.scaledCapacity_eq, hgcd]
    simp [inst, counterexampleCvrp3]
  have hdMin : dMin = 1 := by
    apply le_antisymm
    · exact le_trans (inst.minScaledDemand_le (by norm_num) 0) (le_of_eq (hscaledD 0))
    · exact inst.minScaledDemand_pos (by norm_num)
  have hπ_nn : ∀ v : Fin 3, 0 ≤ π v := by
    intro v; fin_cases v <;> simp [π]
  have hmaxD : inst.toCvrp.maxDist ≤ 1 := by
    apply inst.toCvrp.maxDist_le
    intro u v
    rw [inst.toCvrp_dist]
    change (if u = v then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  have hsumπ : ∑ v : Fin 3, π v = 100 := by
    simp [π]
  have hP_gt : ((3 + 1 : ℕ) : ℝ) * inst.toCvrp.maxDist + (∑ v : Fin 3, π v) < P := by
    rw [hsumπ]
    dsimp only [P]
    norm_num at hmaxD ⊢
    linarith
  let x : Option (Fin 3) → Fin 3 → Bool := fun u j ↦
    match j.val with
    | 0 => decide (u = some 1)
    | _ => decide (u = none)
  let y : Fin 3 → Bool := fun v ↦ decide (v = 1)
  let w : Fin (capNumBits B) → Bool := fun _ ↦ false
  let x' : Option (Fin 3) → Fin 3 → Bool := fun u j ↦
    match j.val with
    | 0 => decide (u = some 0)
    | 1 => decide (u = none)
    | _ => decide (u = some 0)
  let y' : Fin 3 → Bool := fun v ↦ decide (v = 0)
  let w' : Fin (capNumBits B) → Bool := fun _ ↦ false
  have hC2_x : cpctspC2 inst.scaledDemand dMin B 3 x y w = 0 := by
    rw [cpctspC2_eq_zero_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_, ?_⟩
    · fin_cases j <;> simp [Fintype.sum_option, Fin.sum_univ_three, x]
    · fin_cases v <;> simp [Fin.sum_univ_three, x, y]
    · rw [hdMin, capEncode_false]
      simp [Fin.sum_univ_three, hscaledD, y]
  have hC2_x' : cpctspC2 inst.scaledDemand dMin B 3 x' y' w' = 1 := by
    rw [cpctspC2_eq]
    have ht : ∑ j : Fin 3, (1 - ∑ v : Option (Fin 3), bitVal (x' v j)) ^ 2 = 0 := by
      simp [Fin.sum_univ_three, Fintype.sum_option, x']
    have hn' : ∑ v : Fin 3, (bitVal (y' v) - ∑ j : Fin 3, bitVal (x' (some v) j)) ^ 2 = 1 := by
      simp [Fin.sum_univ_three, x', y']
    have hc : ((dMin : ℝ) + (capEncode B w' : ℝ) -
        ∑ v : Fin 3, (inst.scaledDemand v : ℝ) * bitVal (y' v)) ^ 2 = 0 := by
      rw [hdMin, capEncode_false]
      simp [Fin.sum_univ_three, hscaledD, y']
    rw [ht, hn', hc]
    norm_num
  have hC1_x : cpctspC1 inst.toCvrp 3 π x = 2 := by
    rw [cpctspC1_eq]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Fintype.sum_option, x, modDist_eq,
      inst, counterexampleCvrp3, π]
    norm_num
  have hC1_x' : cpctspC1 inst.toCvrp 3 π x' = -196 := by
    rw [cpctspC1_eq]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, Fintype.sum_option, x', modDist_eq,
      inst, counterexampleCvrp3, π]
    norm_num
  refine ⟨hπ_nn, hgcd, hP_gt, x, y, w, x', y', w', hC2_x, by linarith, ?_⟩
  rw [cpctspCost_eq, cpctspCost_eq, hC1_x, hC2_x, hC1_x', hC2_x']
  dsimp only [P]
  norm_num

private theorem int_le_sq (z : ℤ) : z ≤ z ^ 2 := by
  rcases le_or_gt z 0 with h | h
  · exact le_trans h (sq_nonneg z)
  · have h1 : 1 ≤ z := by omega
    nlinarith

private theorem nat_le_one_add_sq_sub_bit (k : ℕ) (b : Bool) :
    (k : ℝ) ≤ 1 + (bitVal b - (k : ℝ)) ^ 2 := by
  cases b with
  | false =>
    simp only [bitVal_false, zero_sub, neg_sq]
    have h : (k : ℤ) ≤ (k : ℤ) ^ 2 := int_le_sq (k : ℤ)
    have hr : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast h
    linarith
  | true =>
    simp only [bitVal_true]
    have h : (k : ℤ) - 1 ≤ ((k : ℤ) - 1) ^ 2 := int_le_sq ((k : ℤ) - 1)
    have hr : (k : ℝ) - 1 ≤ ((k : ℝ) - 1) ^ 2 := by exact_mod_cast h
    nlinarith

/-- **Sharp Repaired Lemma 4.1** (`eq:PenaltyRatio`, `main.tex:691-724`):
for any feasible binary vector `(x, y, w)` (`C^CPCTSP_2 = 0`) and any infeasible binary vector
`(x', y', w')` (`C^CPCTSP_2 > 0`), if `π ≥ 0` and
`P > (m + 1) · max_{u,v ∈ V⁰} t_{uv} + 2 · ∑_{v ∈ V} π_v`,
then `C^CPCTSP(x', y', w') > C^CPCTSP(x, y, w)`. -/
theorem cpctsp_penalty_sufficient {n m : ℕ} (inst : CvrpInstance n)
    (dScaled : Fin n → ℕ) (dMin B : ℕ) {π : Fin n → ℝ} (hπ : ∀ v, 0 ≤ π v) {P : ℝ}
    (hP : ((m + 1 : ℕ) : ℝ) * inst.maxDist + 2 * (∑ v : Fin n, π v) < P)
    {x : Option (Fin n) → Fin m → Bool} {y : Fin n → Bool} {w : Fin (capNumBits B) → Bool}
    {x' : Option (Fin n) → Fin m → Bool} {y' : Fin n → Bool} {w' : Fin (capNumBits B) → Bool}
    (hfeas : cpctspC2 dScaled dMin B m x y w = 0)
    (hinf : 0 < cpctspC2 dScaled dMin B m x' y' w') :
    cpctspCost inst dScaled dMin B m π P x y w <
      cpctspCost inst dScaled dMin B m π P x' y' w' := by
  have htime_feas : ∀ j : Fin m, ∑ v : Option (Fin n), bitVal (x v j) = 1 :=
    ((cpctspC2_eq_zero_iff dScaled dMin B m x y w).mp hfeas).1
  have hpad_sum_feas : ∀ j : Fin (m + 2), ∑ u : Option (Fin n), bitVal (padX x u j) = 1 := by
    intro j
    rw [Finset.sum_congr rfl fun u _ ↦ congrArg bitVal (padX_eq x u j)]
    split_ifs with h0 hm
    · rw [Fintype.sum_option]; simp
    · exact htime_feas ⟨j.val - 1, by omega⟩
    · rw [Fintype.sum_option]; simp
  -- Step 1: Upper bound `C₁(x) ≤ (m + 1) · maxDist`.
  have hC1_upper : cpctspC1 inst m π x ≤ ((m + 1 : ℕ) : ℝ) * inst.maxDist := by
    rw [cpctspC1_eq_padded_sum]
    calc
      ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v * bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ)
        ≤ ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
            inst.maxDist * (bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ)) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun v _ ↦ ?_
          have hmt : modDist inst π u v ≤ inst.maxDist :=
            le_trans (modDist_le_dist inst hπ u v) (inst.dist_le_maxDist u v)
          have hnn : 0 ≤ bitVal (padX x u j.castSucc) * bitVal (padX x v j.succ) :=
            mul_nonneg (bitVal_nonneg _) (bitVal_nonneg _)
          nlinarith
      _ = ∑ j : Fin (m + 1), inst.maxDist *
            ((∑ u : Option (Fin n), bitVal (padX x u j.castSucc)) *
              (∑ v : Option (Fin n), bitVal (padX x v j.succ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * inst.maxDist := by
          simp_rw [hpad_sum_feas, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  -- Step 2: Lower bound `C₁(x')` via time-step excess `A` and node-visit excess `Bnode`.
  let sumPi : ℝ := ∑ v : Fin n, π v
  have hsumPi_nn : 0 ≤ sumPi := Finset.sum_nonneg fun v _ ↦ hπ v
  let s : Fin (m + 2) → ℝ := fun j ↦ ∑ u : Option (Fin n), bitVal (padX x' u j)
  let a : Fin (m + 2) → ℝ := fun j ↦ s j - 1
  let A : ℝ := ∑ j : Fin m, (1 - ∑ u : Option (Fin n), bitVal (x' u j)) ^ 2
  let Bnode : ℝ := ∑ v : Fin n, (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2
  have hA_B_le : A + Bnode ≤ cpctspC2 dScaled dMin B m x' y' w' := by
    rw [cpctspC2_eq]
    linarith [sq_nonneg ((dMin : ℝ) + (capEncode B w' : ℝ) -
      ∑ v : Fin n, (dScaled v : ℝ) * bitVal (y' v))]
  have ha_zero_first : a 0 = 0 := by
    change (∑ u : Option (Fin n), bitVal (padX x' u 0)) - 1 = 0
    rw [Fintype.sum_option]
    simp
  have ha_zero_last : a (Fin.last (m + 1)) = 0 := by
    change (∑ u : Option (Fin n), bitVal (padX x' u (Fin.last (m + 1)))) - 1 = 0
    rw [Fintype.sum_option]
    simp
  have ha_le_sq : ∀ j : Fin (m + 2), a j ≤ a j ^ 2 := by
    intro j
    have hint : ∃ z : ℤ, a j = (z : ℝ) := by
      refine ⟨(∑ u : Option (Fin n), ((padX x' u j).toNat : ℤ)) - 1, ?_⟩
      simp only [a, s, Int.cast_sub, Int.cast_sum, Int.cast_natCast, Int.cast_one,
        bitVal_eq_natCast]
    rcases hint with ⟨z, hz⟩
    rw [hz]
    exact_mod_cast int_le_sq z
  have hC1_lower_step1 :
      -cpctspC1 inst m π x' ≤
        (1 / 2) * ∑ j : Fin (m + 1),
          (s j.succ * (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) +
           s j.castSucc * (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ))) := by
    rw [cpctspC1_eq_padded_sum]
    have hlb :
        -(1 / 2) * ∑ j : Fin (m + 1),
          (s j.succ * (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) +
           s j.castSucc * (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ))) ≤
        ∑ j : Fin (m + 1), ∑ u : Option (Fin n), ∑ v : Option (Fin n),
          modDist inst π u v * bitVal (padX x' u j.castSucc) * bitVal (padX x' v j.succ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hexp :
          -(1 / 2) * (s j.succ *
              (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) +
            s j.castSucc *
              (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ))) =
          ∑ u : Option (Fin n), ∑ v : Option (Fin n),
            (-((extPrice π u + extPrice π v) / 2)) *
              (bitVal (padX x' u j.castSucc) * bitVal (padX x' v j.succ)) := by
        simp only [s]
        have hpart1 :
            (∑ v : Option (Fin n), bitVal (padX x' v j.succ)) *
              (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) =
            ∑ u : Option (Fin n), ∑ v : Option (Fin n),
              extPrice π u * bitVal (padX x' u j.castSucc) * bitVal (padX x' v j.succ) := by
          rw [mul_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
        have hpart2 :
            (∑ u : Option (Fin n), bitVal (padX x' u j.castSucc)) *
              (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ)) =
            ∑ u : Option (Fin n), ∑ v : Option (Fin n),
              extPrice π v * bitVal (padX x' u j.castSucc) * bitVal (padX x' v j.succ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
        rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hexp]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      have hnn : 0 ≤ bitVal (padX x' u j.castSucc) * bitVal (padX x' v j.succ) :=
        mul_nonneg (bitVal_nonneg _) (bitVal_nonneg _)
      have hmd := neg_avg_price_le_modDist inst hπ u v
      nlinarith
    linarith
  have hreindex :
      ∑ j : Fin (m + 1),
        (s j.succ * (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) +
         s j.castSucc * (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ))) =
      ∑ j : Fin m, (s j.succ.succ + s j.castSucc.castSucc) *
        (∑ v : Fin n, π v * bitVal (x' (some v) j)) := by
    rw [Finset.sum_add_distrib]
    have hleft :
        ∑ j : Fin (m + 1),
          s j.succ * (∑ u : Option (Fin n), extPrice π u * bitVal (padX x' u j.castSucc)) =
        ∑ j : Fin m, s j.succ.succ * (∑ v : Fin n, π v * bitVal (x' (some v) j)) := by
      rw [Fin.sum_univ_succ]
      have h0 : ∑ u : Option (Fin n),
          extPrice π u * bitVal (padX x' u (0 : Fin (m + 1)).castSucc) = 0 := by
        have h0eq : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        rw [h0eq, Fintype.sum_option]
        simp
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Fintype.sum_option, extPrice_none, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have heq : j.succ.castSucc = j.castSucc.succ := by ext; simp
      rw [heq, padX_mid, extPrice_some]
    have hright :
        ∑ j : Fin (m + 1),
          s j.castSucc * (∑ v : Option (Fin n), extPrice π v * bitVal (padX x' v j.succ)) =
        ∑ j : Fin m, s j.castSucc.castSucc * (∑ v : Fin n, π v * bitVal (x' (some v) j)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ∑ v : Option (Fin n),
          extPrice π v * bitVal (padX x' v (Fin.last m).succ) = 0 := by
        have hleq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        rw [hleq, Fintype.sum_option]
        simp
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [Fintype.sum_option, extPrice_none, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [padX_mid, extPrice_some]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit_s :
      (1 / 2) * ∑ j : Fin m, (s j.succ.succ + s j.castSucc.castSucc) *
        (∑ v : Fin n, π v * bitVal (x' (some v) j)) =
      (∑ v : Fin n, π v * (∑ j : Fin m, bitVal (x' (some v) j))) +
      (1 / 2) * ∑ j : Fin m, (a j.succ.succ + a j.castSucc.castSucc) *
        (∑ v : Fin n, π v * bitVal (x' (some v) j)) := by
    have hterm : ∀ j : Fin m,
        (s j.succ.succ + s j.castSucc.castSucc) * (∑ v : Fin n, π v * bitVal (x' (some v) j)) =
        2 * (∑ v : Fin n, π v * bitVal (x' (some v) j)) +
        (a j.succ.succ + a j.castSucc.castSucc) * (∑ v : Fin n, π v * bitVal (x' (some v) j)) := by
      intro j
      have hs1 : s j.succ.succ = 1 + a j.succ.succ := by simp [a]
      have hs2 : s j.castSucc.castSucc = 1 + a j.castSucc.castSucc := by simp [a]
      rw [hs1, hs2]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hswap : ∑ j : Fin m, ∑ v : Fin n, π v * bitVal (x' (some v) j) =
        ∑ v : Fin n, π v * ∑ j : Fin m, bitVal (x' (some v) j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
    rw [← Finset.mul_sum, hswap]
    ring
  have hterm1_bound :
      ∑ v : Fin n, π v * (∑ j : Fin m, bitVal (x' (some v) j)) ≤ sumPi + sumPi * Bnode := by
    have h1 : ∑ v : Fin n, π v * (∑ j : Fin m, bitVal (x' (some v) j)) ≤
        ∑ v : Fin n, π v * (1 + (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2) := by
      refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ v)
      have hnat : ∑ j : Fin m, bitVal (x' (some v) j) =
          ((∑ j : Fin m, (x' (some v) j).toNat : ℕ) : ℝ) := by
        simp [bitVal_eq_natCast]
      rw [hnat]
      exact nat_le_one_add_sq_sub_bit _ (y' v)
    have h2 :
        ∑ v : Fin n, π v * (1 + (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2) ≤
          sumPi + sumPi * Bnode := by
      have hexp :
          ∑ v : Fin n, π v * (1 + (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2) =
            sumPi +
              ∑ v : Fin n, π v * (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2 := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        rfl
      rw [hexp]
      have hlePi : ∑ v : Fin n, π v * (bitVal (y' v) - ∑ j : Fin m, bitVal (x' (some v) j)) ^ 2 ≤
          sumPi * Bnode := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hπv : π v ≤ sumPi := Finset.single_le_sum (fun u _ ↦ hπ u) (Finset.mem_univ v)
        exact mul_le_mul_of_nonneg_right hπv (sq_nonneg _)
      linarith
    linarith
  have hterm2_bound :
      (1 / 2) * ∑ j : Fin m, (a j.succ.succ + a j.castSucc.castSucc) *
        (∑ v : Fin n, π v * bitVal (x' (some v) j)) ≤ sumPi * A := by
    have hstep1 : ∑ j : Fin m, (a j.succ.succ + a j.castSucc.castSucc) *
          (∑ v : Fin n, π v * bitVal (x' (some v) j)) ≤
        ∑ j : Fin m, (a j.succ.succ ^ 2 + a j.castSucc.castSucc ^ 2) * sumPi := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : a j.succ.succ + a j.castSucc.castSucc ≤
          a j.succ.succ ^ 2 + a j.castSucc.castSucc ^ 2 :=
        add_le_add (ha_le_sq _) (ha_le_sq _)
      have h2 : 0 ≤ ∑ v : Fin n, π v * bitVal (x' (some v) j) :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hπ v) (bitVal_nonneg _)
      have h3 : ∑ v : Fin n, π v * bitVal (x' (some v) j) ≤ sumPi :=
        Finset.sum_le_sum fun v _ ↦ by
          have := bitVal_le_one (x' (some v) j)
          nlinarith [hπ v]
      have h4 : 0 ≤ a j.succ.succ ^ 2 + a j.castSucc.castSucc ^ 2 :=
        add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith
    have ha_sq_eq : ∑ j : Fin (m + 2), a j ^ 2 = A := by
      rw [Fin.sum_univ_succ, ha_zero_first, zero_pow two_ne_zero, zero_add,
        Fin.sum_univ_castSucc]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hlast, ha_zero_last, zero_pow two_ne_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsj : s j.castSucc.succ = ∑ u : Option (Fin n), bitVal (x' u j) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [padX_mid]
      simp only [a, hsj]
      ring
    have hsum_succ : ∑ j : Fin m, a j.succ.succ ^ 2 ≤ A := by
      rw [← ha_sq_eq]
      let f : Fin m ↪ Fin (m + 2) :=
        ⟨fun j ↦ j.succ.succ, fun j₁ j₂ h ↦ by ext; simpa using congr_arg Fin.val h⟩
      calc
        ∑ j : Fin m, a j.succ.succ ^ 2 = ∑ k ∈ Finset.univ.map f, a k ^ 2 := by
          rw [Finset.sum_map]; rfl
        _ ≤ ∑ k : Fin (m + 2), a k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsum_cast : ∑ j : Fin m, a j.castSucc.castSucc ^ 2 ≤ A := by
      rw [← ha_sq_eq]
      let f : Fin m ↪ Fin (m + 2) :=
        ⟨fun j ↦ j.castSucc.castSucc, fun j₁ j₂ h ↦ by ext; simpa using congr_arg Fin.val h⟩
      calc
        ∑ j : Fin m, a j.castSucc.castSucc ^ 2 = ∑ k ∈ Finset.univ.map f, a k ^ 2 := by
          rw [Finset.sum_map]; rfl
        _ ≤ ∑ k : Fin (m + 2), a k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hstep2 : ∑ j : Fin m, (a j.succ.succ ^ 2 + a j.castSucc.castSucc ^ 2) * sumPi ≤
        2 * A * sumPi := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      nlinarith
    nlinarith
  have hC1_lower : -cpctspC1 inst m π x' ≤ sumPi + sumPi * (A + Bnode) := by
    rw [hreindex, hsplit_s] at hC1_lower_step1
    linarith
  -- Step 3: Combine with `C₂(x') ≥ 1` and `A + Bnode ≤ C₂(x')`.
  have hC2_ge1 : 1 ≤ cpctspC2 dScaled dMin B m x' y' w' := cpctspC2_ge_one_of_pos hinf
  have hdiff : cpctspC1 inst m π x - cpctspC1 inst m π x' ≤
      (((m + 1 : ℕ) : ℝ) * inst.maxDist + 2 * sumPi) * cpctspC2 dScaled dMin B m x' y' w' := by
    have hnn1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * inst.maxDist + sumPi :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) inst.maxDist_nonneg) hsumPi_nn
    nlinarith
  rw [cpctspCost_eq, cpctspCost_eq, hfeas, mul_zero, add_zero]
  nlinarith

/-- Corollary of the repaired Lemma 4.1 phrased directly with `(n + 1) · max t + 2 ∑ π_v`
(mirroring `eq:PenaltyRatio` with the sharp factor `2` on `∑ π_v`). -/
theorem cpctsp_penalty_sufficient_of_le_n {n m : ℕ} (hm : m ≤ n) (inst : CvrpInstance n)
    (dScaled : Fin n → ℕ) (dMin B : ℕ) {π : Fin n → ℝ} (hπ : ∀ v, 0 ≤ π v) {P : ℝ}
    (hP : ((n + 1 : ℕ) : ℝ) * inst.maxDist + 2 * (∑ v : Fin n, π v) < P)
    {x : Option (Fin n) → Fin m → Bool} {y : Fin n → Bool} {w : Fin (capNumBits B) → Bool}
    {x' : Option (Fin n) → Fin m → Bool} {y' : Fin n → Bool} {w' : Fin (capNumBits B) → Bool}
    (hfeas : cpctspC2 dScaled dMin B m x y w = 0)
    (hinf : 0 < cpctspC2 dScaled dMin B m x' y' w') :
    cpctspCost inst dScaled dMin B m π P x y w <
      cpctspCost inst dScaled dMin B m π P x' y' w' := by
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
  have hP' : ((m + 1 : ℕ) : ℝ) * inst.maxDist + 2 * (∑ v : Fin n, π v) < P := by
    nlinarith [inst.maxDist_nonneg]
  exact cpctsp_penalty_sufficient inst dScaled dMin B hπ hP' hfeas hinf

/-- Exactness of the CPCTSP pricing QUBO model under the sharp repaired penalty threshold:
every global minimizer `(x*, y*, w*)` of `C^CPCTSP` is feasible (`C_2 = 0`) and decodes to a
nonempty elementary feasible route `r*` achieving the minimum reduced cost over all nonempty
elementary feasible routes of length `≤ m`. -/
theorem cpctsp_qubo_exact {n m : ℕ} (hn : 0 < n) (inst : IntCvrpInstance n)
    (hmin_le : inst.minScaledDemand hn ≤ inst.scaledCapacity)
    (hhas_route : ∃ r₀ : Route n, r₀ ≠ [] ∧ r₀.Nodup ∧ r₀.length ≤ m ∧
      inst.toCvrp.IsFeasibleRoute r₀)
    {π : Fin n → ℝ} (hπ : ∀ v, 0 ≤ π v) {P : ℝ}
    (hP : ((m + 1 : ℕ) : ℝ) * inst.toCvrp.maxDist + 2 * (∑ v : Fin n, π v) < P)
    {x : Option (Fin n) → Fin m → Bool} {y : Fin n → Bool}
    {w : Fin (capNumBits (inst.scaledCapacity - inst.minScaledDemand hn)) → Bool}
    (hopt : ∀ x' y' w',
      cpctspCost inst.toCvrp inst.scaledDemand (inst.minScaledDemand hn)
        (inst.scaledCapacity - inst.minScaledDemand hn) m π P x y w ≤
      cpctspCost inst.toCvrp inst.scaledDemand (inst.minScaledDemand hn)
        (inst.scaledCapacity - inst.minScaledDemand hn) m π P x' y' w') :
    cpctspC2 inst.scaledDemand (inst.minScaledDemand hn)
      (inst.scaledCapacity - inst.minScaledDemand hn) m x y w = 0 ∧
    ∃ r : Route n, r ≠ [] ∧ r.Nodup ∧ r.length ≤ m ∧ inst.toCvrp.IsFeasibleRoute r ∧
      cpctspCost inst.toCvrp inst.scaledDemand (inst.minScaledDemand hn)
        (inst.scaledCapacity - inst.minScaledDemand hn) m π P x y w =
        inst.toCvrp.routeReducedCost π r ∧
      ∀ r' : Route n, r' ≠ [] → r'.Nodup → r'.length ≤ m → inst.toCvrp.IsFeasibleRoute r' →
        inst.toCvrp.routeReducedCost π r ≤ inst.toCvrp.routeReducedCost π r' := by
  let dMin := inst.minScaledDemand hn
  let B := inst.scaledCapacity - dMin
  obtain ⟨r₀, hr₀_ne, hr₀_nd, hr₀_len, hr₀_feas⟩ := hhas_route
  obtain ⟨x₀, y₀, w₀, hx₀_feas, _⟩ :=
    cpctsp_encode_route hn inst hmin_le π hr₀_ne hr₀_nd hr₀_len hr₀_feas
  have hx_feas : cpctspC2 inst.scaledDemand dMin B m x y w = 0 := by
    by_contra hne
    have hpos : 0 < cpctspC2 inst.scaledDemand dMin B m x y w :=
      lt_of_le_of_ne (cpctspC2_nonneg _ _ _ _ _ _ _) (Ne.symm hne)
    have hlt := cpctsp_penalty_sufficient inst.toCvrp inst.scaledDemand dMin B hπ hP hx₀_feas hpos
    linarith [hopt x₀ y₀ w₀]
  obtain ⟨r, hr_ne, hr_nd, hr_len, hr_feas, hr_le⟩ :=
    cpctsp_decode_route hn inst hmin_le π hx_feas
  obtain ⟨xr, yr, wr, hxr_feas, hxr_eq⟩ :=
    cpctsp_encode_route hn inst hmin_le π hr_ne hr_nd hr_len hr_feas
  have hcost_x : cpctspCost inst.toCvrp inst.scaledDemand dMin B m π P x y w =
      cpctspC1 inst.toCvrp m π x := by
    rw [cpctspCost_eq, hx_feas, mul_zero, add_zero]
  have hcost_xr : cpctspCost inst.toCvrp inst.scaledDemand dMin B m π P xr yr wr =
      inst.toCvrp.routeReducedCost π r := by
    rw [cpctspCost_eq, hxr_feas, mul_zero, add_zero, hxr_eq]
  have heq : cpctspCost inst.toCvrp inst.scaledDemand dMin B m π P x y w =
      inst.toCvrp.routeReducedCost π r := by
    have hle1 := hopt xr yr wr
    linarith
  refine ⟨hx_feas, r, hr_ne, hr_nd, hr_len, hr_feas, heq,
    fun r' hr'_ne hr'_nd hr'_len hr'_feas ↦ ?_⟩
  obtain ⟨xr', yr', wr', hxr'_feas, hxr'_eq⟩ :=
    cpctsp_encode_route hn inst hmin_le π hr'_ne hr'_nd hr'_len hr'_feas
  have hcost_xr' : cpctspCost inst.toCvrp inst.scaledDemand dMin B m π P xr' yr' wr' =
      inst.toCvrp.routeReducedCost π r' := by
    rw [cpctspCost_eq, hxr'_feas, mul_zero, add_zero, hxr'_eq]
  have hle := hopt xr' yr' wr'
  linarith

/-- Joint non-vacuity witness for the repaired Lemma 4.1 (`cpctsp_penalty_sufficient`) and QUBO
exactness (`cpctsp_qubo_exact`) on `counterexampleCvrp3` with `P = 205 > 4 · 1 + 2 · 100`. -/
theorem cpctsp_repaired_witness :
    let inst := counterexampleCvrp3
    let π : Fin 3 → ℝ := fun v ↦ if v = 0 then 100 else 0
    let P : ℝ := 205
    let dMin : ℕ := inst.minScaledDemand (by norm_num)
    let B : ℕ := inst.scaledCapacity - dMin
    (∀ v : Fin 3, 0 ≤ π v) ∧
      ((3 + 1 : ℕ) : ℝ) * inst.toCvrp.maxDist + 2 * (∑ v : Fin 3, π v) < P ∧
      (∃ r₀ : Route 3, r₀ ≠ [] ∧ r₀.Nodup ∧ r₀.length ≤ 3 ∧ inst.toCvrp.IsFeasibleRoute r₀) ∧
      ∃ (x : Option (Fin 3) → Fin 3 → Bool) (y : Fin 3 → Bool) (w : Fin (capNumBits B) → Bool)
        (x' : Option (Fin 3) → Fin 3 → Bool) (y' : Fin 3 → Bool) (w' : Fin (capNumBits B) → Bool),
        cpctspC2 inst.scaledDemand dMin B 3 x y w = 0 ∧
        0 < cpctspC2 inst.scaledDemand dMin B 3 x' y' w' ∧
        cpctspCost inst.toCvrp inst.scaledDemand dMin B 3 π P x y w <
          cpctspCost inst.toCvrp inst.scaledDemand dMin B 3 π P x' y' w' := by
  classical
  intro inst π P dMin B
  have hπ_nn : ∀ v : Fin 3, 0 ≤ π v := by intro v; fin_cases v <;> simp [π]
  have hmaxD : inst.toCvrp.maxDist ≤ 1 := by
    apply inst.toCvrp.maxDist_le
    intro u v; rw [inst.toCvrp_dist]
    change (if u = v then (0 : ℝ) else 1) ≤ 1
    split_ifs <;> norm_num
  have hsumπ : ∑ v : Fin 3, π v = 100 := by simp [π]
  have hP : ((3 + 1 : ℕ) : ℝ) * inst.toCvrp.maxDist + 2 * (∑ v : Fin 3, π v) < P := by
    rw [hsumπ]; dsimp only [P]; norm_num at hmaxD ⊢; linarith
  have hr₀ : ∃ r₀ : Route 3, r₀ ≠ [] ∧ r₀.Nodup ∧ r₀.length ≤ 3 ∧
      inst.toCvrp.IsFeasibleRoute r₀ := by
    refine ⟨[0], List.cons_ne_nil _ _, List.nodup_singleton 0, by simp, ?_⟩
    rw [CvrpInstance.isFeasibleRoute_iff, inst.routeDemand_toCvrp_eq]
    simp [inst, counterexampleCvrp3]
  obtain ⟨_, _, _, x, y, w, x', y', w', hx, hx', _⟩ := lemma_4_1_counterexample
  exact ⟨hπ_nn, hP, hr₀, x, y, w, x', y', w', hx, hx',
    cpctsp_penalty_sufficient inst.toCvrp inst.scaledDemand dMin B hπ_nn hP hx hx'⟩

end Papers.arxiv_2412_15665
