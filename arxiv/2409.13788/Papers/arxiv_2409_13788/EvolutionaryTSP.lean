/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijiang Ma, Tan Chye Cheah, "Quantum
   evolutionary algorithm for TSP combinatorial optimisation problem", arXiv:2409.13788,
   https://arxiv.org/abs/2409.13788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Algorithms.Lean.TSP.Walk
import CslibFrontier.Computability.Complexity.Problems.TSP.Symmetric
import Papers.arxiv_2409_13788.Defs
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith

/-!
# TSP Formulation, Complexity, Repair, Crossover, and Elite Selection (`arXiv:2409.13788`)

Formalizes the traveling salesman problem complexity background (§3.2.1–§3.2.2), cyclic tour
fitness invariants and bridge to `Cslib.Algorithms.Lean.TSP.cycleCost`, duplicate-city repair
correctness (§3.1.3), order-preserving decimal crossover (§3.1.5), elite selection monotonicity
(§3.1.4), and elitist generation convergence bounds (§3.1.8) from
`paper.md`.

## Main results

* `tsp_reduces_from_hamCycle`, `tsp_npHard`, `tsp_npComplete`, `symTSP_reduces_from_hamCycle`,
  `symTSP_npHard`, `symTSP_npComplete`: recalled 1:1 from
  `CslibFrontier.Computability.Complexity.Problems.TSP` and `TSP.Symmetric` (§3.2.1–§3.2.2).
* `tourCost_nat_eq_cycleCost`: bridges `tourCost` to `Cslib.Algorithms.Lean.TSP.cycleCost`.
* `tourCost_rotate`, `tourCost_reverse_of_symm`, `exists_optimalTour`: cyclic invariance,
  symmetric reversal invariance, and global optimum existence.
* `repairTour_preserves_first_valid`, `repairTour_idempotent`, `repairTour_missing_placed_at_bad`:
  correctness of duplicate-city repair (§3.1.3).
* `orderCrossover_preserves_segment`, `orderCrossover_idempotent_self`, `orderCrossover_nodup`:
  legality and segment preservation of decimal crossover (§3.1.5).
* `eliteReplace_length`, `eliteReplace_sum_le`, `eliteReplace_best_eq`: population-size
  preservation, total-fitness non-increase, and best-individual retention of elite selection
  (§3.1.4).
* `bestTourAt_antitone`, `optimalTour_le_bestTourAt`, `bestTourAt_eq_optimal_once_found`:
  monotonicity and optimality persistence across generations (§3.1.8).
-/

namespace Papers.arxiv_2409_13788

open scoped BigOperators
open Cslib.Complexity

private theorem list_sum_eq_fin_sum {R : Type*} [AddCommMonoid R] (l : List R) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ, ih]
    rfl

/-! ### §3.2.1–§3.2.2 TSP as an extension of Hamiltonian cycle and NP-hardness -/

/-- Hamiltonian cycle reduces in polynomial time to TSP (`paper.md`, §3.2.1 L219), recalled from
`Cslib.Complexity.polyTimeReducible_HamCycle_TSP`. -/
theorem tsp_reduces_from_hamCycle :
    PolyTimeReducible encGraph encTSP HamCycle TSP :=
  polyTimeReducible_HamCycle_TSP

/-- General TSP is NP-hard (`paper.md`, §3.2.1 L221), recalled from
`Cslib.Complexity.TSP_npHard`. -/
theorem tsp_npHard : NPHard encTSP TSP :=
  TSP_npHard

/-- General TSP is NP-complete, recalled from `Cslib.Complexity.TSP_npComplete`. -/
theorem tsp_npComplete : NPComplete encTSP TSP :=
  TSP_npComplete

/-- Hamiltonian cycle reduces in polynomial time to symmetric TSP (`paper.md`, §3.2.2 L225),
recalled from `Cslib.Complexity.polyTimeReducible_HamCycle_SymTSP`. -/
theorem symTSP_reduces_from_hamCycle :
    PolyTimeReducible encGraph encSymTSP HamCycle SymTSP :=
  polyTimeReducible_HamCycle_SymTSP

/-- Symmetric TSP is NP-hard (`paper.md`, §3.2.1–§3.2.2), recalled from
`Cslib.Complexity.SymTSP_npHard`. -/
theorem symTSP_npHard : NPHard encSymTSP SymTSP :=
  SymTSP_npHard

/-- Symmetric TSP is NP-complete, recalled from `Cslib.Complexity.SymTSP_npComplete`. -/
theorem symTSP_npComplete : NPComplete encSymTSP SymTSP :=
  SymTSP_npComplete

/-! ### Tour cost bridge to `Cslib.Algorithms.Lean.TSP.cycleCost` and symmetries -/

/-- Bridge to `Cslib.Algorithms.Lean.TSP.cycleCost`: on any natural-valued distance matrix `δ`,
`tourCost` equals the cast of `cycleCost δ ((List.finRange n).map π)`. -/
theorem tourCost_nat_eq_cycleCost {n : ℕ} (δ : Fin n → Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    tourCost (fun i j => (δ i j : ℝ)) π =
      (Cslib.Algorithms.Lean.TSP.cycleCost δ ((List.finRange n).map π) : ℝ) := by
  rw [tourCost_eq, Cslib.Algorithms.Lean.TSP.cycleCost]
  norm_cast
  let z := List.zipWith δ ((List.finRange n).map π) (((List.finRange n).map π).rotate 1)
  have hlen : z.length = n := by simp [z]
  change ∑ k : Fin n, δ (π k) (π (nextFin k)) = z.sum
  rw [list_sum_eq_fin_sum z]
  refine (Equiv.sum_comp (finCongr hlen) (fun i : Fin n => δ (π i) (π (nextFin i)))).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hget : z[k.val] = δ (((List.finRange n).map π)[k.val]'(by simp; omega))
      ((((List.finRange n).map π).rotate 1)[k.val]'(by simp; omega)) :=
    List.getElem_zipWith
  rw [hget]
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_rotate, List.length_map,
    List.length_finRange, finCongr_apply]
  exact congrArg₂ δ (congrArg π (Fin.ext rfl)) (congrArg π (Fin.ext (by simp [nextFin_val])))

/-- Starting a tour at the next city leaves `tourCost` invariant (`paper.md`, §3.2.1 L219). -/
theorem tourCost_rotate_one {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    tourCost d ((nextFinPerm n).trans π) = tourCost d π := by
  rw [tourCost_eq, tourCost_eq]
  simp only [Equiv.trans_apply, nextFinPerm_apply]
  simpa only [nextFinPerm_apply] using
    Equiv.sum_comp (nextFinPerm n) (fun k : Fin n => d (π k) (π (nextFin k)))

/-- Any cyclic rotation `r` of a tour has the same `tourCost`. -/
theorem tourCost_rotate {n : ℕ} (d : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) (r : ℕ) :
    tourCost d (((nextFinPerm n) ^ r).trans π) = tourCost d π := by
  induction r generalizing π with
  | zero =>
    exact congrArg (tourCost d) (Equiv.refl_trans π)
  | succ r ih =>
    have hcomp : (((nextFinPerm n) ^ (r + 1)).trans π) =
        (((nextFinPerm n) ^ r).trans ((nextFinPerm n).trans π)) := by
      ext k
      simp [pow_succ']
    rw [hcomp, ih ((nextFinPerm n).trans π), tourCost_rotate_one]

private theorem fin_rev_nextFin {n : ℕ} (k : Fin n) :
    Fin.rev (nextFin k) = prevFin (Fin.rev k) := by
  ext
  simp only [Fin.val_rev, nextFin_val, prevFin_val]
  have hk := k.isLt
  by_cases h : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : n - (k.val + 1) + n - 1 = (n - (k.val + 2)) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have h1 : k.val + 1 = n := by omega
    rw [h1, Nat.mod_self]
    have h2 : n - n + n - 1 = n - 1 := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]

/-- For any symmetric TSP instance (`∀ i j, d i j = d j i`, `paper.md`, §3.2.2 L225), reversing
a tour leaves `tourCost` unchanged. -/
theorem tourCost_reverse_of_symm {n : ℕ} {d : Fin n → Fin n → ℝ}
    (hsymm : ∀ i j : Fin n, d i j = d j i) (π : Equiv.Perm (Fin n)) :
    tourCost d (Fin.revPerm.trans π) = tourCost d π := by
  rw [tourCost_eq, tourCost_eq]
  let e : Equiv.Perm (Fin n) := Fin.revPerm.trans (nextFinPerm n).symm
  have hterm :
      ∀ k : Fin n,
        d ((Fin.revPerm.trans π) k) ((Fin.revPerm.trans π) (nextFin k)) =
          d (π (e k)) (π (nextFin (e k))) := by
    intro k
    have hek : e k = prevFin (Fin.rev k) := by simp [e]
    have hnext : nextFin (e k) = Fin.rev k := by rw [hek, nextFin_prevFin]
    have hrev : Fin.rev (nextFin k) = e k := by rw [hek]; exact fin_rev_nextFin k
    simp only [Equiv.trans_apply, Fin.revPerm_apply, hrev, hnext]
    exact hsymm _ _
  simp_rw [hterm]
  exact Equiv.sum_comp e (fun k : Fin n => d (π k) (π (nextFin k)))

/-- Every finite TSP instance admits a globally optimal tour (`paper.md`, §3.2.1 L219). -/
theorem exists_optimalTour {n : ℕ} (d : Fin n → Fin n → ℝ) :
    ∃ π : Equiv.Perm (Fin n), IsOptimalTour d π := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨π, _, hmin⟩ := Finset.exists_min_image Finset.univ (tourCost d) hne
  exact ⟨π, (isOptimalTour_iff d π).mpr fun σ => hmin σ (Finset.mem_univ σ)⟩

/-! ### §3.1.3 Duplicate-city repair operator correctness -/

/-- Duplicate-city repair preserves every first valid occurrence of a city in place
(`paper.md`, §3.1.3 L151). -/
theorem repairTour_preserves_first_valid {n : ℕ} (raw : Fin n → ℕ) {i : Fin n}
    (hlt : raw i < n) (hfirst : ∀ j : Fin n, j < i → raw j ≠ raw i) :
    (repairTour raw i).val = raw i := by
  apply repairTour_apply_of_firstValid
  exact (isFirstValid_eq_true_iff raw i).mpr ⟨hlt, hfirst⟩

/-- Duplicate-city repair is the identity on every already-legitimate TSP tour
(`paper.md`, §3.1.3 L151). -/
theorem repairTour_idempotent {n : ℕ} (π : Equiv.Perm (Fin n)) :
    repairTour (fun i => (π i).val) = π := by
  refine Equiv.ext fun i => Fin.ext ?_
  refine repairTour_preserves_first_valid (fun j => (π j).val) (π i).isLt ?_
  intro j hji hval
  have heq : j = i := π.injective (Fin.ext hval)
  exact ne_of_lt hji heq

/-- Every city missing from `raw` is placed by `repairTour` into a duplicate or out-of-range
position (`paper.md`, §3.1.3 L151). -/
theorem repairTour_missing_placed_at_bad {n : ℕ} (raw : Fin n → ℕ) {c : Fin n}
    (hc : ∀ j : Fin n, raw j ≠ c.val) :
    ∃ i : Fin n, repairTour raw i = c ∧ (n ≤ raw i ∨ ∃ j : Fin n, j < i ∧ raw j = raw i) := by
  refine ⟨(repairTour raw).symm c, Equiv.apply_symm_apply _ c, ?_⟩
  have hnot := repairTour_apply_not_valid_of_missing raw hc
  rw [ne_eq, isFirstValid_eq_true_iff] at hnot
  by_cases hlt : raw ((repairTour raw).symm c) < n
  · right
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hlt, hnone⟩
  · left
    omega

/-! ### §3.1.5 Order-preserving decimal crossover correctness -/

/-- Order crossover preserves parent 1's cities verbatim on the crossover segment `[lo, hi)`
(`paper.md`, §3.1.5 L161–162). -/
theorem orderCrossover_preserves_segment {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ)
    {i : Fin n} (hlo : lo ≤ i.val) (hhi : i.val < hi) :
    orderCrossover p1 p2 lo hi i = p1 i :=
  orderCrossover_apply_inSeg p1 p2 lo hi hlo hhi

/-- Crossing a tour with itself returns the exact same tour. -/
theorem orderCrossover_idempotent_self {n : ℕ} (p : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    orderCrossover p p lo hi = p :=
  orderCrossover_self p lo hi

/-- The city sequence produced by `orderCrossover` has no duplicate cities and visits all `n`
cities (`paper.md`, §3.1.5 L161–162). -/
theorem orderCrossover_nodup {n : ℕ} (p1 p2 : Equiv.Perm (Fin n)) (lo hi : ℕ) :
    ((List.finRange n).map (orderCrossover p1 p2 lo hi)).Nodup ∧
      ∀ c : Fin n, c ∈ (List.finRange n).map (orderCrossover p1 p2 lo hi) := by
  refine ⟨(List.nodup_finRange n).map (orderCrossover p1 p2 lo hi).injective, fun c => ?_⟩
  exact List.mem_map.mpr ⟨(orderCrossover p1 p2 lo hi).symm c, List.mem_finRange _,
    Equiv.apply_symm_apply _ c⟩

/-! ### §3.1.4 Elite selection and §3.1.8 elitist generation monotonicity -/

/-- Elite replacement preserves population size (`paper.md`, §3.1.4 L157). -/
theorem eliteReplace_length {α : Type*} (fitness : α → ℝ) (k : ℕ) (pop : List α) :
    (eliteReplace fitness k pop).length = pop.length := by
  rw [eliteReplace_eq, List.length_append, List.length_take, List.length_take, sortByFitness_length]
  omega

private theorem sum_take_le_sum_drop_of_pairwise {α : Type*} (f : α → ℝ) {s : List α}
    (hs : s.Pairwise fun a b => f a ≤ f b) {m : ℕ} (hm : m ≤ s.length) :
    ((s.take m).map f).sum ≤ ((s.drop (s.length - m)).map f).sum := by
  have hl1 : ((s.take m).map f).length = m := by simp [hm]
  have hl2 : ((s.drop (s.length - m)).map f).length = m := by simp; omega
  rw [list_sum_eq_fin_sum, list_sum_eq_fin_sum]
  rw [← Equiv.sum_comp (finCongr hl1).symm, ← Equiv.sum_comp (finCongr hl2).symm]
  refine Finset.sum_le_sum fun i _ => ?_
  have his : i.val < s.length := lt_of_lt_of_le i.isLt hm
  have hjs : s.length - m + i.val < s.length := by omega
  have hle : i.val ≤ s.length - m + i.val := by omega
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast, List.getElem_map, List.getElem_take,
    List.getElem_drop]
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsm : s.length - m = 0 := by omega
    simp only [hsm, zero_add, le_rfl]
  · exact List.pairwise_iff_getElem.mp hs i.val (s.length - m + i.val) his hjs hlt

/-- Elite selection never increases total (and hence average) population fitness
(`paper.md`, §3.1.4 L157). -/
theorem eliteReplace_sum_le {α : Type*} (fitness : α → ℝ) (k : ℕ) (pop : List α) :
    ((eliteReplace fitness k pop).map fitness).sum ≤ (pop.map fitness).sum := by
  rw [eliteReplace_eq, List.map_append, List.sum_append]
  set s := sortByFitness fitness pop
  set m := min k s.length
  have hm : m ≤ s.length := Nat.min_le_right k s.length
  have hperm : (s.map fitness).sum = (pop.map fitness).sum :=
    ((sortByFitness_perm fitness pop).map fitness).sum_eq
  rw [← hperm]
  have hsplit : s = s.take (s.length - m) ++ s.drop (s.length - m) :=
    (List.take_append_drop (s.length - m) s).symm
  conv_rhs => rw [hsplit, List.map_append, List.sum_append]
  have hcmp := sum_take_le_sum_drop_of_pairwise fitness (sortByFitness_pairwise fitness pop) hm
  linarith

/-- Elite selection preserves the minimum fitness value in any nonempty population
(`paper.md`, §3.1.4 L157). -/
theorem eliteReplace_best_eq {α : Type*} (fitness : α → ℝ) (k : ℕ) (pop : List α)
    (hne : pop ≠ []) :
    fitness (bestOfList fitness (eliteReplace fitness k pop) (by
      intro hnil
      have hlen := eliteReplace_length fitness k pop
      rw [hnil, List.length_nil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm))) =
      fitness (bestOfList fitness pop hne) := by
  have hel_ne : eliteReplace fitness k pop ≠ [] := by
    intro hnil
    have hlen := eliteReplace_length fitness k pop
    rw [hnil, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hs_ne : sortByFitness fitness pop ≠ [] := by
    intro hnil
    have hlen := sortByFitness_length fitness pop
    rw [hnil, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hs_pos : 0 < (sortByFitness fitness pop).length := List.length_pos_of_ne_nil hs_ne
  have hsub : ∀ x ∈ eliteReplace fitness k pop, x ∈ pop := by
    intro x hx
    rw [eliteReplace_eq] at hx
    have hxs : x ∈ sortByFitness fitness pop := by
      rcases List.mem_append.mp hx with h1 | h2
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_take h2
    exact (sortByFitness_perm fitness pop).subset hxs
  have hhead_mem_el : (sortByFitness fitness pop)[0]'hs_pos ∈ eliteReplace fitness k pop := by
    rw [eliteReplace_eq]
    by_cases hk : k = 0
    · apply List.mem_append_right
      have hmin : min k (sortByFitness fitness pop).length = 0 := by simp [hk]
      rw [hmin, Nat.sub_zero, List.take_length]
      exact List.getElem_mem hs_pos
    · apply List.mem_append_left
      have hm_pos : 0 < min k (sortByFitness fitness pop).length :=
        Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero hk, hs_pos⟩
      have htake_len : 0 < ((sortByFitness fitness pop).take
          (min k (sortByFitness fitness pop).length)).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨hm_pos, hs_pos⟩
      have hget : ((sortByFitness fitness pop).take
          (min k (sortByFitness fitness pop).length))[0]'htake_len =
          (sortByFitness fitness pop)[0]'hs_pos := by simp
      rw [← hget]
      exact List.getElem_mem htake_len
  have hhead_le_all : ∀ x ∈ pop, fitness ((sortByFitness fitness pop)[0]'hs_pos) ≤ fitness x := by
    intro x hx
    have hxs : x ∈ sortByFitness fitness pop := (sortByFitness_perm fitness pop).symm.subset hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxs
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (sortByFitness_pairwise fitness pop) 0 j hs_pos hj hjpos
  apply le_antisymm
  · exact le_trans (bestOfList_le fitness _ hel_ne hhead_mem_el)
      (hhead_le_all _ (bestOfList_mem fitness pop hne))
  · exact bestOfList_le fitness pop hne (hsub _ (bestOfList_mem fitness _ hel_ne))

/-- Best tour cost recorded across generations is monotonically non-increasing
(`paper.md`, §3.1.8 L212). -/
theorem bestTourAt_antitone {n : ℕ} (d : Fin n → Fin n → ℝ)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ []) :
    Antitone fun t => tourCost d (bestTourAt d pops hne t) :=
  antitone_nat_of_succ_le (bestTourAt_succ_le d pops hne)

/-- Every generation's recorded best tour cost is bounded below by the global TSP optimum. -/
theorem optimalTour_le_bestTourAt {n : ℕ} {d : Fin n → Fin n → ℝ}
    {πStar : Equiv.Perm (Fin n)} (hopt : IsOptimalTour d πStar)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ []) (t : ℕ) :
    tourCost d πStar ≤ tourCost d (bestTourAt d pops hne t) :=
  (isOptimalTour_iff d πStar).mp hopt (bestTourAt d pops hne t)

/-- Once an optimal tour appears in generation `t₀`, every subsequent generation retains the
optimal tour cost (`paper.md`, §3.1.8 L212). -/
theorem bestTourAt_eq_optimal_once_found {n : ℕ} {d : Fin n → Fin n → ℝ}
    {πStar : Equiv.Perm (Fin n)} (hopt : IsOptimalTour d πStar)
    (pops : ℕ → List (Equiv.Perm (Fin n))) (hne : ∀ t, pops t ≠ [])
    {t₀ t : ℕ} (hmem : πStar ∈ pops t₀) (hle : t₀ ≤ t) :
    tourCost d (bestTourAt d pops hne t) = tourCost d πStar := by
  apply le_antisymm
  · exact le_trans (bestTourAt_antitone d pops hne hle) (bestTourAt_le_mem d pops hne t₀ hmem)
  · exact optimalTour_le_bestTourAt hopt pops hne t

end Papers.arxiv_2409_13788
