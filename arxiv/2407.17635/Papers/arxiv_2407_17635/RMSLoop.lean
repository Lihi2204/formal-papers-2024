module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17635.RandomizedMultiStart

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase I Randomized Multi-Start Single-Vehicle Loop (`arXiv:2407.17635v1`)

Multi-step loading consistency invariants (`IsConsistentLoading`), strictly decreasing loop
potential (`rmsPotential`), candidate selection (`selectNextCandidate`), and unconditional
termination of the inner `WHILE |F| ≠ ∅` construction loop (`rmsVehicleLoop`) for Algorithm 2 in
Section `\label{sec:Randomized_Multi-Start_Algorithm}` of Julio-Mario Daza-Escorcia and David
Álvarez-Martínez (`arXiv:2407.17635v1`, `MIC2024-JMD.tex`).

## Main declarations

- **Loading-instruction invariants & potential**:
  `Papers.arxiv_2407_17635.RMSState.listNodeSum`,
  `Papers.arxiv_2407_17635.RMSState.depotPrefixSum`,
  `Papers.arxiv_2407_17635.RMSState.IsConsistentLoading`,
  `Papers.arxiv_2407_17635.RMSState.isConsistentLoading_init`,
  `Papers.arxiv_2407_17635.RMSState.rmsPotential`,
  `Papers.arxiv_2407_17635.RMSState.rmsPotential_stepDepot_lt`,
  `Papers.arxiv_2407_17635.RMSState.rmsPotential_stepStation_lt`.
- **Candidate selection & terminating `WHILE |F| ≠ ∅` loop**:
  `Papers.arxiv_2407_17635.RMSState.selectNextCandidate`,
  `Papers.arxiv_2407_17635.RMSState.selectNextCandidate_mem_filtered`,
  `Papers.arxiv_2407_17635.RMSState.selectNextCandidate_mem_rclCandidates`,
  `Papers.arxiv_2407_17635.RMSState.rmsVehicleLoop`,
  `Papers.arxiv_2407_17635.RMSState.rmsVehicleLoop_isConsistentLoading`,
  `Papers.arxiv_2407_17635.RMSState.startInstance_sampleInstance_rclCandidates_nonempty`.

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Randomized_Multi-Start_Algorithm}`, Algorithm `\label{alg.RMS}`:
inner `WHILE |F| ≠ ∅` loop, RCL selection (`\epsilon \rho_{\max} \le \rho_v \le \rho_{\max}`),
retroactive depot withdrawal updates (line 241), and loop termination.

## Formalization Notes

None (uses the capacity-safe damaged move `moveDam` from
`Papers.arxiv_2407_17635.RandomizedMultiStart`; see `README.md#formalization-notes` Item 1).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

namespace RMSState

variable {V L : Type*} {I : SSBRPInstance V L}

/-! ### Full Algorithm 2: Loading Invariants, Termination, and Fleet Loop -/

/-- Sum of movement entries `moves` at all stop indices where `stops[i] = u`. -/
noncomputable def listNodeSum {V : Type*} (stops : List (Option V)) (moves : List ℤ)
    (u : Option V) : ℤ := by
  classical exact ∑ i : Fin stops.length, if stops[i] = u then moves.getD i.1 0 else 0

/-- Definitional formula for `listNodeSum`. -/
theorem listNodeSum_def {V : Type*} [DecidableEq V] (stops : List (Option V)) (moves : List ℤ)
    (u : Option V) :
    listNodeSum stops moves u =
      ∑ i : Fin stops.length, if stops[i] = u then moves.getD i.1 0 else 0 := by
  simp only [listNodeSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs <;> rfl

/-- Sum of depot (`none`) movement entries strictly preceding stop index `j`. -/
def depotPrefixSum {V : Type*} (stops : List (Option V)) (moves : List ℤ) (j : ℕ) : ℤ :=
  ∑ i : Fin stops.length, if i.1 < j ∧ stops[i] = none then moves.getD i.1 0 else 0

/-- Definitional formula for `depotPrefixSum`. -/
theorem depotPrefixSum_def {V : Type*} (stops : List (Option V)) (moves : List ℤ) (j : ℕ) :
    depotPrefixSum stops moves j =
      ∑ i : Fin stops.length, if i.1 < j ∧ stops[i] = none then moves.getD i.1 0 else 0 := rfl

/-- Complete single-vehicle invariant linking `RMSState` partial loading instructions
`(partialOper, partialDam, lastDepotIdx, depotUsed)` to the vehicle's starting residuals
`(startImb, startDam, startDepot)`. -/
def IsConsistentLoading (startImb : V → ℤ) (startDam : V → ℕ) (startDepot : ℕ)
    (s : RMSState I) : Prop :=
  s.IsValidState ∧ s.partialOper.length = s.partialStops.length ∧
  s.partialDam.length = s.partialStops.length ∧ s.lastDepotIdx < s.partialStops.length ∧
  s.partialStops[s.lastDepotIdx]? = some none ∧
  (∀ j : ℕ, j < s.partialStops.length →
    let op := (s.partialOper.take (j + 1)).sum; let dm := (s.partialDam.take (j + 1)).sum
    0 ≤ op ∧ 0 ≤ dm ∧ op + dm ≤ I.vehicleCap s.vehicle ∧
    (s.lastDepotIdx ≤ j → op + dm + (s.minFreeSinceDepot : ℤ) ≤ I.vehicleCap s.vehicle) ∧
    (s.partialStops[j]? = some none →
      dm = 0 ∧ s.partialDam.getD j 0 ≤ 0 ∧
      depotPrefixSum s.partialStops s.partialOper j + s.partialOper.getD j 0 ≤ (s.depotUsed : ℤ))) ∧
  depotPrefixSum s.partialStops s.partialOper s.lastDepotIdx +
    s.partialOper.getD s.lastDepotIdx 0 = (s.depotUsed : ℤ) ∧
  (∀ i : ℕ, s.lastDepotIdx < i → i < s.partialStops.length → s.partialStops[i]? ≠ some none) ∧
  s.partialOper.sum = (s.vehOper : ℤ) ∧ s.partialDam.sum = (s.vehDam : ℤ) ∧
  s.depotUsed + s.remDepotOper = startDepot ∧
  (∀ v : V,
    s.remImbalance v = startImb v - listNodeSum s.partialStops s.partialOper (some v) ∧
    (s.remDamaged v : ℤ) = (startDam v : ℤ) - listNodeSum s.partialStops s.partialDam (some v)) ∧
  (∀ i : ℕ, ∀ v : V, i < s.partialStops.length → s.partialStops[i]? = some (some v) →
    (0 < I.initImbalance v → 0 ≤ s.partialOper.getD i 0) ∧
    (I.initImbalance v = 0 → s.partialOper.getD i 0 = 0) ∧
    (I.initImbalance v < 0 → s.partialOper.getD i 0 ≤ 0) ∧
    (0 < I.stationInitDam v → 0 ≤ s.partialDam.getD i 0) ∧
    (I.stationInitDam v = 0 → s.partialDam.getD i 0 = 0)) ∧
  (∀ v : V,
    (0 < I.initImbalance v → 0 ≤ s.remImbalance v ∧ s.remImbalance v ≤ I.initImbalance v) ∧
    (I.initImbalance v = 0 → s.remImbalance v = 0) ∧
    (I.initImbalance v < 0 → I.initImbalance v ≤ s.remImbalance v ∧ s.remImbalance v ≤ 0) ∧
    s.remDamaged v ≤ I.stationInitDam v ∧ 0 ≤ s.remImbalance v + (I.stationTarget v : ℤ))

@[simp, grind =]
theorem isConsistentLoading_iff (startImb : V → ℤ) (startDam : V → ℕ) (startDepot : ℕ)
    (s : RMSState I) :
    IsConsistentLoading startImb startDam startDepot s ↔
      s.IsValidState ∧ s.partialOper.length = s.partialStops.length ∧
      s.partialDam.length = s.partialStops.length ∧ s.lastDepotIdx < s.partialStops.length ∧
      s.partialStops[s.lastDepotIdx]? = some none ∧
      (∀ j : ℕ, j < s.partialStops.length →
        let op := (s.partialOper.take (j + 1)).sum; let dm := (s.partialDam.take (j + 1)).sum
        0 ≤ op ∧ 0 ≤ dm ∧ op + dm ≤ I.vehicleCap s.vehicle ∧
        (s.lastDepotIdx ≤ j → op + dm + (s.minFreeSinceDepot : ℤ) ≤ I.vehicleCap s.vehicle) ∧
        (s.partialStops[j]? = some none →
          dm = 0 ∧ s.partialDam.getD j 0 ≤ 0 ∧
          depotPrefixSum s.partialStops s.partialOper j + s.partialOper.getD j 0 ≤
            (s.depotUsed : ℤ))) ∧
      depotPrefixSum s.partialStops s.partialOper s.lastDepotIdx +
        s.partialOper.getD s.lastDepotIdx 0 = (s.depotUsed : ℤ) ∧
      (∀ i : ℕ, s.lastDepotIdx < i → i < s.partialStops.length → s.partialStops[i]? ≠ some none) ∧
      s.partialOper.sum = (s.vehOper : ℤ) ∧ s.partialDam.sum = (s.vehDam : ℤ) ∧
      s.depotUsed + s.remDepotOper = startDepot ∧
      (∀ v : V,
        s.remImbalance v = startImb v - listNodeSum s.partialStops s.partialOper (some v) ∧
        (s.remDamaged v : ℤ) =
          (startDam v : ℤ) - listNodeSum s.partialStops s.partialDam (some v)) ∧
      (∀ i : ℕ, ∀ v : V, i < s.partialStops.length → s.partialStops[i]? = some (some v) →
        (0 < I.initImbalance v → 0 ≤ s.partialOper.getD i 0) ∧
        (I.initImbalance v = 0 → s.partialOper.getD i 0 = 0) ∧
        (I.initImbalance v < 0 → s.partialOper.getD i 0 ≤ 0) ∧
        (0 < I.stationInitDam v → 0 ≤ s.partialDam.getD i 0) ∧
        (I.stationInitDam v = 0 → s.partialDam.getD i 0 = 0)) ∧
      (∀ v : V,
        (0 < I.initImbalance v → 0 ≤ s.remImbalance v ∧ s.remImbalance v ≤ I.initImbalance v) ∧
        (I.initImbalance v = 0 → s.remImbalance v = 0) ∧
        (I.initImbalance v < 0 → I.initImbalance v ≤ s.remImbalance v ∧ s.remImbalance v ≤ 0) ∧
        s.remDamaged v ≤ I.stationInitDam v ∧
        0 ≤ s.remImbalance v + (I.stationTarget v : ℤ)) := Iff.rfl

private lemma list_take_set_sum_of_lt (xs : List ℤ) {idx k : ℕ} (hk : k ≤ idx) (val : ℤ) :
    ((xs.set idx val).take k).sum = (xs.take k).sum := by
  congr 1; apply List.ext_getElem (by simp); intro i hi1 hi2
  simp only [List.getElem_take]; rw [List.getElem_set_ne]; simp only [List.length_take] at hi2
  omega

private lemma list_take_set_sum_of_gt (xs : List ℤ) {idx k : ℕ} (hidx : idx < xs.length)
    (hk : idx < k) (val : ℤ) :
    ((xs.set idx val).take k).sum = (xs.take k).sum - xs[idx] + val := by
  have hk_take : idx < (xs.take k).length := by simp [hidx, hk]
  have hset_take : (xs.set idx val).take k = (xs.take k).set idx val := by
    apply List.ext_getElem (by simp); intro i hi1 hi2
    simp only [List.getElem_take]
    by_cases heq : idx = i
    · subst heq; simp [List.getElem_set_self]
    · simp [List.getElem_set_ne heq]
  rw [hset_take]
  have hsplit1 : xs.take k = (xs.take k).take idx ++ xs[idx] :: (xs.take k).drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx (xs.take k)]
    rw [List.drop_eq_getElem_cons hk_take]; simp
  have hsplit2 : (xs.take k).set idx val =
      (xs.take k).take idx ++ val :: (xs.take k).drop (idx + 1) := by
    have hlen_tk : ((xs.take k).take idx).length = idx := by simp only [List.length_take]; omega
    conv_lhs => rw [hsplit1, List.set_append_right _ _ (by omega)]
    simp [hlen_tk]
  have hs1 := congrArg List.sum hsplit1; have hs2 := congrArg List.sum hsplit2
  simp only [List.sum_append, List.sum_cons] at hs1 hs2; linarith

private lemma list_set_sum (xs : List ℤ) {idx : ℕ} (hidx : idx < xs.length) (val : ℤ) :
    (xs.set idx val).sum = xs.sum - xs[idx] + val := by
  have h := list_take_set_sum_of_gt xs hidx (by omega : idx < xs.length + 1) val
  rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h

/-- Appending stop `x` and move `m` increments `listNodeSum` by `m` when `x = u` and `0`
otherwise. -/
theorem listNodeSum_append {V : Type*} [DecidableEq V] (stops : List (Option V)) (moves : List ℤ)
    (hm : moves.length = stops.length) (x : Option V) (m : ℤ) (u : Option V) :
    listNodeSum (stops ++ [x]) (moves ++ [m]) u =
      listNodeSum stops moves u + (if x = u then m else 0) := by
  rw [listNodeSum_def, listNodeSum_def]; let n := stops.length
  have hlen : (stops ++ [x]).length = n + 1 := by simp [n]
  have hbij : (∑ i : Fin (stops ++ [x]).length,
      if (stops ++ [x])[i] = u then (moves ++ [m]).getD i.1 0 else 0) =
      ∑ b : Fin (n + 1),
        if (stops ++ [x])[Fin.cast hlen.symm b] = u then
          (moves ++ [m]).getD (Fin.cast hlen.symm b).1 0 else 0 :=
    Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hij ↦ Fin.ext (by simpa [Fin.ext_iff] using hij))
      (fun b _ ↦ ⟨Fin.cast hlen.symm b, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ by simp)
  rw [hbij, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_st : i.1 < stops.length := i.isLt; have hi_mv : i.1 < moves.length := by omega
    simp [Fin.val_cast, Fin.val_castSucc, List.getElem_append_left hi_st,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hi_mv]
  · simp [n, hm, List.getD_eq_getElem?_getD]

private lemma listNodeSum_set_depot {V : Type*} (stops : List (Option V)) (moves : List ℤ)
    {idx : ℕ} (hidx : stops[idx]? = some none) (val : ℤ) (v : V) :
    listNodeSum stops (moves.set idx val) (some v) = listNodeSum stops moves (some v) := by
  classical
  simp only [listNodeSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hst
  · have hne : i.1 ≠ idx := fun heq ↦ by
      subst heq; rw [List.getElem?_eq_getElem i.isLt] at hidx
      have hnone : stops[i] = none := Option.some.inj hidx
      rw [hnone] at hst; cases hst
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]
  · rfl

/-- Appending a stop after index `j` leaves `depotPrefixSum` at `j` unchanged. -/
theorem depotPrefixSum_append {V : Type*} (stops : List (Option V)) (moves : List ℤ)
    (hm : moves.length = stops.length) (x : Option V) (m : ℤ) {j : ℕ} (hj : j ≤ stops.length) :
    depotPrefixSum (stops ++ [x]) (moves ++ [m]) j = depotPrefixSum stops moves j := by
  simp only [depotPrefixSum]; let n := stops.length
  have hlen : (stops ++ [x]).length = n + 1 := by simp [n]
  have hbij : (∑ i : Fin (stops ++ [x]).length,
      if i.1 < j ∧ (stops ++ [x])[i] = none then (moves ++ [m]).getD i.1 0 else 0) =
      ∑ b : Fin (n + 1),
        if (Fin.cast hlen.symm b).1 < j ∧ (stops ++ [x])[Fin.cast hlen.symm b] = none then
          (moves ++ [m]).getD (Fin.cast hlen.symm b).1 0 else 0 :=
    Finset.sum_bij (fun i _ ↦ Fin.cast hlen i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hij ↦ Fin.ext (by simpa [Fin.ext_iff] using hij))
      (fun b _ ↦ ⟨Fin.cast hlen.symm b, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ by simp)
  rw [hbij, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.cast hlen.symm (Fin.last n)).1 < j ∧
      (stops ++ [x])[Fin.cast hlen.symm (Fin.last n)] = none) := by
    simp only [Fin.val_cast, Fin.val_last, not_and]; intro hlt; omega
  simp only [hlast, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_st : i.1 < stops.length := i.isLt; have hi_mv : i.1 < moves.length := by omega
  simp [Fin.val_cast, Fin.val_castSucc, List.getElem_append_left hi_st,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hi_mv]

private lemma depotPrefixSum_set_of_le {V : Type*} (stops : List (Option V)) (moves : List ℤ)
    {idx j : ℕ} (hj : j ≤ idx) (val : ℤ) :
    depotPrefixSum stops (moves.set idx val) j = depotPrefixSum stops moves j := by
  simp only [depotPrefixSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hc
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : idx ≠ i.1)]
  · rfl

/-- When `idx` is the last depot stop in `stops`, `depotPrefixSum` over all of `stops` equals
`depotPrefixSum stops moves idx + moves.getD idx 0`. -/
theorem depotPrefixSum_eq_sum_upto {V : Type*} (stops : List (Option V)) (moves : List ℤ)
    {idx : ℕ} (hidx : idx < stops.length) (hst : stops[idx]? = some none)
    (hno_after : ∀ i, idx < i → i < stops.length → stops[i]? ≠ some none) :
    depotPrefixSum stops moves stops.length =
      depotPrefixSum stops moves idx + moves.getD idx 0 := by
  simp only [depotPrefixSum]; let idxFin : Fin stops.length := ⟨idx, hidx⟩
  have h1 := (Finset.sum_erase_add Finset.univ
    (fun i : Fin stops.length ↦ if i.1 < stops.length ∧ stops[i] = none then moves.getD i.1 0
      else 0) (Finset.mem_univ idxFin)).symm
  have h2 : (∑ i : Fin stops.length, if i.1 < idx ∧ stops[i] = none then moves.getD i.1 0 else 0) =
      ∑ i ∈ Finset.univ.erase idxFin,
        if i.1 < idx ∧ stops[i] = none then moves.getD i.1 0 else 0 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idxFin)]; simp [idxFin]
  rw [h1, h2]; congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ idx := by simpa [Fin.ext_iff, idxFin] using (Finset.mem_erase.mp hi).1
    by_cases hlt : i.1 < idx
    · simp [hlt, i.isLt]
    · have hnot := hno_after i.1 (by omega) i.isLt
      rw [List.getElem?_eq_getElem i.isLt] at hnot
      have hne_none : stops[i] ≠ none := fun h ↦ hnot (congrArg some h)
      simp only [hlt, ↓reduceIte, hne_none, and_false]
  · rw [List.getElem?_eq_getElem hidx] at hst
    simp [idxFin, hidx, Option.some.inj hst]

/-- `init` satisfies `IsConsistentLoading` whenever the starting station residuals respect initial
imbalance signs, damaged counts, and nonnegativity. -/
theorem isConsistentLoading_init (hI : I.IsWellPosed) (l : L)
    (startImb : V → ℤ) (startDam : V → ℕ) (startDepot : ℕ)
    (hstat : ∀ v : V,
      (0 < I.initImbalance v → 0 ≤ startImb v ∧ startImb v ≤ I.initImbalance v) ∧
      (I.initImbalance v = 0 → startImb v = 0) ∧
      (I.initImbalance v < 0 → I.initImbalance v ≤ startImb v ∧ startImb v ≤ 0) ∧
      startDam v ≤ I.stationInitDam v ∧
      0 ≤ startImb v + (I.stationTarget v : ℤ)) :
    IsConsistentLoading startImb startDam startDepot
      (init I l startImb startDam startDepot) := by
  refine ⟨isValidState_init hI l startImb startDam startDepot,
    rfl, rfl, by rw [init_def]; simp, rfl, ?_, by rw [init_def]; simp [depotPrefixSum],
    fun i _ hi2 ↦ by rw [init_def] at hi2; simp at hi2; omega,
    by rw [init_def]; simp, by rw [init_def]; simp,
    by rw [init_def]; simp, fun _ ↦ by rw [init_def]; simp [listNodeSum], ?_, hstat⟩
  · intro j hj; have hj0 : j = 0 := by rw [init_def] at hj; simp at hj; omega
    subst hj0; rw [init_def]; simp [depotPrefixSum]
  · intro i _ hi hst; have hi0 : i = 0 := by rw [init_def] at hi; simp at hi; omega
    subst hi0; rw [init_def] at hst; simp at hst

private lemma stepDepot_isConsistentLoading (hI : I.IsWellPosed)
    {startImb : V → ℤ} {startDam : V → ℕ} {startDepot : ℕ} {s : RMSState I}
    (hs : IsConsistentLoading startImb startDam startDepot s) :
    IsConsistentLoading startImb startDam startDepot s.stepDepot := by
  classical
  rcases hs with ⟨hval, hlen_op, hlen_dm, hlast_lt, hlast_st, hpref, hdep_eq, hno_after,
    hsum_op, hsum_dm, hdep_tot, hrem_eq, hsigns, hstat⟩
  have hcap_veh : (s.vehOper : ℤ) ≤ I.vehicleCap s.vehicle := by
    have := hval.2.2.2.2.1; omega
  let n := s.partialStops.length
  refine ⟨stepDepot_isValidState hI hval,
    by rw [stepDepot_def]; simp [hlen_op], by rw [stepDepot_def]; simp [hlen_dm],
    by rw [stepDepot_def]; simp, by rw [stepDepot_def]; simp, ?_, ?_, ?_,
    by rw [stepDepot_def]; simp [hsum_op], by rw [stepDepot_def]; simp [hsum_dm],
    hdep_tot, ?_, ?_, hstat⟩
  · intro j hj
    rw [stepDepot_def] at hj; simp only [List.length_append, List.length_singleton] at hj
    by_cases hjn : j < n
    · have htake_op : ((s.partialOper ++ [0]).take (j + 1)).sum =
          (s.partialOper.take (j + 1)).sum := by
        rw [List.take_append_of_le_length (by omega : j + 1 ≤ s.partialOper.length)]
      have htake_dm : ((s.partialDam ++ [-(s.vehDam : ℤ)]).take (j + 1)).sum =
          (s.partialDam.take (j + 1)).sum := by
        rw [List.take_append_of_le_length (by omega : j + 1 ≤ s.partialDam.length)]
      have hp := hpref j hjn
      rw [stepDepot_def]; simp only [htake_op, htake_dm]
      refine ⟨hp.1, hp.2.1, hp.2.2.1, fun hge ↦ by omega, fun hst_j ↦ ?_⟩
      rw [List.getElem?_append_left hjn] at hst_j; have hdep_j := hp.2.2.2.2 hst_j
      have hget_op : (s.partialOper ++ [0]).getD j 0 = s.partialOper.getD j 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : j < s.partialOper.length)]
      have hget_dm : (s.partialDam ++ [-(s.vehDam : ℤ)]).getD j 0 = s.partialDam.getD j 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : j < s.partialDam.length)]
      rw [depotPrefixSum_append _ _ hlen_op _ _ (le_of_lt hjn), hget_op, hget_dm]
      exact hdep_j
    · have hjeq : j = n := by omega
      subst hjeq
      have htake_op : ((s.partialOper ++ [0]).take (n + 1)).sum = (s.vehOper : ℤ) := by
        rw [List.take_of_length_le (by simp [hlen_op, n]), List.sum_append,
          List.sum_singleton, hsum_op, add_zero]
      have htake_dm : ((s.partialDam ++ [-(s.vehDam : ℤ)]).take (n + 1)).sum = 0 := by
        rw [List.take_of_length_le (by simp [hlen_dm, n]), List.sum_append,
          List.sum_singleton, hsum_dm, add_neg_cancel]
      rw [stepDepot_def]; simp only [htake_op, htake_dm]
      refine ⟨Int.natCast_nonneg _, le_rfl, by omega, fun _ ↦ ?_, fun _ ↦ ?_⟩
      · have : (I.vehicleCap s.vehicle - s.vehOper : ℕ) =
            (I.vehicleCap s.vehicle : ℤ) - s.vehOper := by omega
        omega
      · refine ⟨trivial, by simp [n, hlen_dm, List.getD_eq_getElem?_getD], ?_⟩
        rw [depotPrefixSum_append _ _ hlen_op _ _ (le_rfl : n ≤ s.partialStops.length)]
        have hget0 : (s.partialOper ++ [0]).getD n 0 = 0 := by
          simp [n, hlen_op, List.getD_eq_getElem?_getD]
        rw [hget0, add_zero]
        have hd_all := depotPrefixSum_eq_sum_upto s.partialStops s.partialOper
          hlast_lt hlast_st hno_after
        linarith
  · rw [stepDepot_def]; simp only; rw [depotPrefixSum_append _ _ hlen_op _ _ le_rfl]
    have hget0 : (s.partialOper ++ [0]).getD s.partialStops.length 0 = 0 := by
      simp [hlen_op, List.getD_eq_getElem?_getD]
    rw [hget0, add_zero, depotPrefixSum_eq_sum_upto s.partialStops s.partialOper
      hlast_lt hlast_st hno_after]
    exact hdep_eq
  · intro i hi1 hi2; rw [stepDepot_def] at hi1 hi2; simp at hi1 hi2; omega
  · intro v; rw [stepDepot_def]; simp only
    rw [listNodeSum_append _ _ hlen_op, listNodeSum_append _ _ hlen_dm]; simp [hrem_eq v]
  · intro i v hi hst_i
    rw [stepDepot_def] at hi; simp only [List.length_append, List.length_singleton] at hi
    by_cases hin : i < n
    · rw [stepDepot_def] at hst_i; simp only [List.getElem?_append_left hin] at hst_i
      have hget_op : s.stepDepot.partialOper.getD i 0 = s.partialOper.getD i 0 := by
        rw [stepDepot_def]; simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < s.partialOper.length)]
      have hget_dm : s.stepDepot.partialDam.getD i 0 = s.partialDam.getD i 0 := by
        rw [stepDepot_def]; simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < s.partialDam.length)]
      rw [hget_op, hget_dm]; exact hsigns i v hin hst_i
    · have hieq : i = n := by omega
      subst hieq; rw [stepDepot_def] at hst_i; simp [n] at hst_i

private lemma stepStation_station_invariants {s : RMSState I} {v : V}
    (hstat : ∀ w : V,
      (0 < I.initImbalance w → 0 ≤ s.remImbalance w ∧ s.remImbalance w ≤ I.initImbalance w) ∧
      (I.initImbalance w = 0 → s.remImbalance w = 0) ∧
      (I.initImbalance w < 0 → I.initImbalance w ≤ s.remImbalance w ∧ s.remImbalance w ≤ 0) ∧
      s.remDamaged w ≤ I.stationInitDam w ∧
      0 ≤ s.remImbalance w + (I.stationTarget w : ℤ)) (w : V) :
    (0 < I.initImbalance w →
      0 ≤ (s.stepStation v).remImbalance w ∧
        (s.stepStation v).remImbalance w ≤ I.initImbalance w) ∧
    (I.initImbalance w = 0 → (s.stepStation v).remImbalance w = 0) ∧
    (I.initImbalance w < 0 →
      I.initImbalance w ≤ (s.stepStation v).remImbalance w ∧
        (s.stepStation v).remImbalance w ≤ 0) ∧
    (s.stepStation v).remDamaged w ≤ I.stationInitDam w ∧
    0 ≤ (s.stepStation v).remImbalance w + (I.stationTarget w : ℤ) := by
  classical
  by_cases hwv : w = v
  · subst hwv; have hw := hstat w
    have hbeta_pos : 0 ≤ s.remImbalance w → (s.moveOper w : ℤ) ≤ s.remImbalance w := by
      intro hnn; simp only [moveOper_def, hnn, ↓reduceIte]; omega
    have hbeta_neg : s.remImbalance w < 0 → (s.moveOper w : ℤ) ≤ -s.remImbalance w := by
      intro hneg; simp only [moveOper_def, not_le.mpr hneg, ↓reduceIte]; omega
    have halpha : s.moveDam w ≤ s.remDamaged w := by
      simp only [moveDam_def]; split_ifs <;> exact min_le_right _ _
    simp only [stepStation_remImbalance, stepStation_remDamaged, ↓reduceIte]; split_ifs with hnn
    · exact ⟨fun hp ↦ ⟨by have := hbeta_pos hnn; omega, by have := (hw.1 hp).2; omega⟩,
        fun hz ↦ by have h0 := hw.2.1 hz; have := hbeta_pos hnn; omega,
        fun hn ↦ by have h0 := (hw.2.2.1 hn).2; have := hbeta_pos hnn; omega,
        by omega, by have := hbeta_pos hnn; omega⟩
    · have hneg : s.remImbalance w < 0 := not_le.mp hnn
      have hb := hbeta_neg hneg
      exact ⟨fun hp ↦ absurd hneg (not_lt.mpr (hw.1 hp).1),
        fun hz ↦ absurd (hw.2.1 hz) (ne_of_lt hneg),
        fun hn ↦ ⟨by have := (hw.2.2.1 hn).1; omega, by omega⟩,
        by omega, by have := hw.2.2.2.2; omega⟩
  · simp only [stepStation_remImbalance, stepStation_remDamaged, hwv, ↓reduceIte]; exact hstat w

private lemma stepStation_prefix_and_depot [Fintype V]
    {startImb : V → ℤ} {startDam : V → ℕ} {startDepot : ℕ} {s : RMSState I}
    (hs : IsConsistentLoading startImb startDam startDepot s)
    {v : V} (hv : v ∈ s.rawStationCandidates) :
    (∀ j : ℕ, j < (s.stepStation v).partialStops.length →
      let op := ((s.stepStation v).partialOper.take (j + 1)).sum
      let dm := ((s.stepStation v).partialDam.take (j + 1)).sum
      0 ≤ op ∧ 0 ≤ dm ∧ op + dm ≤ I.vehicleCap (s.stepStation v).vehicle ∧
      ((s.stepStation v).lastDepotIdx ≤ j →
        op + dm + ((s.stepStation v).minFreeSinceDepot : ℤ) ≤
          I.vehicleCap (s.stepStation v).vehicle) ∧
      ((s.stepStation v).partialStops[j]? = some none →
        dm = 0 ∧ (s.stepStation v).partialDam.getD j 0 ≤ 0 ∧
        depotPrefixSum (s.stepStation v).partialStops (s.stepStation v).partialOper j +
          (s.stepStation v).partialOper.getD j 0 ≤ ((s.stepStation v).depotUsed : ℤ))) ∧
    depotPrefixSum (s.stepStation v).partialStops (s.stepStation v).partialOper
      (s.stepStation v).lastDepotIdx +
      (s.stepStation v).partialOper.getD (s.stepStation v).lastDepotIdx 0 =
        ((s.stepStation v).depotUsed : ℤ) := by
  classical
  rcases hs with ⟨hval, hlen_op, hlen_dm, hlast_lt, hlast_st, hpref, hdep_eq, hno_after,
    hsum_op, hsum_dm, _, _, _, _⟩
  have hval' := stepStation_isValidState hval hv
  let n := s.partialStops.length; let beta := s.moveOper v; let alpha := s.moveDam v
  let extra := if 0 ≤ s.remImbalance v then 0 else beta - s.vehOper
  have hextra_le : extra ≤ min s.remDepotOper s.minFreeSinceDepot := by
    dsimp [extra, beta]; rw [moveOper_def]; split_ifs <;> omega
  have hextra_mf : extra ≤ s.minFreeSinceDepot := le_trans hextra_le (min_le_right _ _)
  have hlast_op_lt : s.lastDepotIdx < s.partialOper.length := hlen_op ▸ hlast_lt
  have hgetD_last : s.partialOper.getD s.lastDepotIdx 0 = s.partialOper[s.lastDepotIdx] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_op_lt]
  let baseOper := if 0 ≤ s.remImbalance v then s.partialOper
    else s.partialOper.set s.lastDepotIdx (s.partialOper.getD s.lastDepotIdx 0 + (extra : ℤ))
  have hlen_base : baseOper.length = n := by dsimp [baseOper]; split_ifs <;> simp [hlen_op, n]
  have hbase_take : ∀ j < n, (baseOper.take (j + 1)).sum =
      (s.partialOper.take (j + 1)).sum + (if s.lastDepotIdx ≤ j then (extra : ℤ) else 0) := by
    intro j hj; dsimp [baseOper]; by_cases hnn : 0 ≤ s.remImbalance v
    · simp [hnn, extra]
    · simp only [hnn, ↓reduceIte]; by_cases hle : s.lastDepotIdx ≤ j
      · rw [list_take_set_sum_of_gt s.partialOper hlast_op_lt (by omega), hgetD_last]
        simp [hle]; ring
      · rw [list_take_set_sum_of_lt s.partialOper (by omega)]; simp [hle]
  have hbase_sum : baseOper.sum = (s.vehOper : ℤ) + extra := by
    dsimp [baseOper]; by_cases hnn : 0 ≤ s.remImbalance v
    · simp [hnn, extra, hsum_op]
    · simp only [hnn, ↓reduceIte]
      rw [list_set_sum s.partialOper hlast_op_lt, hgetD_last, hsum_op]; ring
  have hdep_eq' : depotPrefixSum (s.partialStops ++ [some v])
      (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]) s.lastDepotIdx +
      (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD
        s.lastDepotIdx 0 = (s.depotUsed + extra : ℤ) := by
    rw [depotPrefixSum_append _ _ hlen_base _ _ (le_of_lt hlast_lt)]
    have hdp_base : depotPrefixSum s.partialStops baseOper s.lastDepotIdx =
        depotPrefixSum s.partialStops s.partialOper s.lastDepotIdx := by
      dsimp [baseOper]; split_ifs
      · rfl
      · exact depotPrefixSum_set_of_le _ _ le_rfl _
    have hget_base : (baseOper ++
        [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD s.lastDepotIdx 0 =
        s.partialOper.getD s.lastDepotIdx 0 + (extra : ℤ) := by
      have h1 : (baseOper ++
          [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD s.lastDepotIdx 0 =
          baseOper.getD s.lastDepotIdx 0 := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : s.lastDepotIdx < baseOper.length)]
      rw [h1]; dsimp [baseOper]; by_cases hnn : 0 ≤ s.remImbalance v
      · simp [hnn, extra]
      · simp [hnn, List.getD_eq_getElem?_getD, List.getElem?_set_self hlast_op_lt]
    rw [hdp_base, hget_base]; omega
  refine ⟨fun j hj ↦ ?_, hdep_eq'⟩
  have hlen_step : (s.stepStation v).partialStops.length = n + 1 := by simp [n]
  rw [hlen_step] at hj
  by_cases hjn : j < n
  · have hp := hpref j hjn
    have htake_op : ((s.stepStation v).partialOper.take (j + 1)).sum =
        (s.partialOper.take (j + 1)).sum + (if s.lastDepotIdx ≤ j then (extra : ℤ) else 0) := by
      rw [stepStation_def]; dsimp only
      change ((baseOper ++ [_]).take (j + 1)).sum = _
      rw [List.take_append_of_le_length (by omega), hbase_take j hjn]
    have htake_dm : ((s.stepStation v).partialDam.take (j + 1)).sum =
        (s.partialDam.take (j + 1)).sum := by
      rw [stepStation_def]; dsimp only
      rw [List.take_append_of_le_length (by omega)]
    have hmf_le : (s.stepStation v).minFreeSinceDepot + extra ≤ s.minFreeSinceDepot := by
      rw [stepStation_minFreeSinceDepot]; dsimp [extra, beta]; by_cases hnn : 0 ≤ s.remImbalance v
      · simp only [hnn, ↓reduceIte, add_zero]; exact min_le_left _ _
      · simp only [hnn, ↓reduceIte]
        have h1 := min_le_left (s.minFreeSinceDepot - (s.moveOper v - s.vehOper))
          (I.vehicleCap s.vehicle -
            (s.vehOper - min s.vehOper (s.moveOper v) + (s.vehDam + s.moveDam v)))
        have hex : s.moveOper v - s.vehOper ≤ s.minFreeSinceDepot := by
          simpa [extra, beta, hnn] using hextra_mf
        omega
    refine ⟨?_, ?_, ?_, fun hge ↦ ?_, fun hst_j ↦ ?_⟩
    · rw [htake_op]; split_ifs <;> linarith [hp.1]
    · rw [htake_dm]; exact hp.2.1
    · rw [htake_op, htake_dm]; by_cases hge : s.lastDepotIdx ≤ j
      · have hmf_j := hp.2.2.2.1 hge; simp only [hge, ↓reduceIte]
        have : (extra : ℤ) ≤ s.minFreeSinceDepot := by exact_mod_cast hextra_mf
        change _ ≤ (I.vehicleCap s.vehicle : ℤ); linarith
      · simp only [hge, ↓reduceIte, add_zero]; exact hp.2.2.1
    · rw [htake_op, htake_dm]; have hge' : s.lastDepotIdx ≤ j := hge
      have hmf_j := hp.2.2.2.1 hge'; simp only [hge', ↓reduceIte]
      have : ((s.stepStation v).minFreeSinceDepot : ℤ) + extra ≤ s.minFreeSinceDepot := by
        exact_mod_cast hmf_le
      change _ ≤ (I.vehicleCap s.vehicle : ℤ); linarith
    · rw [stepStation_partialStops, List.getElem?_append_left hjn] at hst_j
      have hdep_j := hp.2.2.2.2 hst_j
      have hget_dm : (s.stepStation v).partialDam.getD j 0 = s.partialDam.getD j 0 := by
        rw [stepStation_def]; dsimp only
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : j < s.partialDam.length)]
      refine ⟨htake_dm.trans hdep_j.1, hget_dm.trans_le hdep_j.2.1, ?_⟩
      have hle_last : j ≤ s.lastDepotIdx := by
        by_contra hgt; exact hno_after j (by omega) hjn hst_j
      by_cases hjeq : j = s.lastDepotIdx
      · subst hjeq; exact le_of_eq hdep_eq'
      · have hjlt : j < s.lastDepotIdx := by omega
        have hdp_eq : depotPrefixSum (s.stepStation v).partialStops
            (s.stepStation v).partialOper j = depotPrefixSum s.partialStops s.partialOper j := by
          rw [stepStation_def]; dsimp only
          change depotPrefixSum (s.partialStops ++ [_]) (baseOper ++ [_]) j = _
          rw [depotPrefixSum_append _ _ hlen_base _ _ (le_of_lt hjn)]
          dsimp [baseOper]; split_ifs
          · rfl
          · exact depotPrefixSum_set_of_le _ _ (le_of_lt hjlt) _
        have hget_op : (s.stepStation v).partialOper.getD j 0 = s.partialOper.getD j 0 := by
          rw [stepStation_def]; dsimp only
          change (baseOper ++ [_]).getD j 0 = _
          have h1 : (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD
              j 0 = baseOper.getD j 0 := by
            simp [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j < baseOper.length)]
          rw [h1]; dsimp [baseOper]; split_ifs
          · rfl
          · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : s.lastDepotIdx ≠ j)]
        rw [hdp_eq, hget_op]
        have : (s.depotUsed : ℤ) ≤ ((s.stepStation v).depotUsed : ℤ) := by
          rw [stepStation_def]; dsimp only
          change (s.depotUsed : ℤ) ≤ (s.depotUsed + extra : ℤ); omega
        linarith [hdep_j.2.2]
  · have hjeq : j = n := by omega
    subst hjeq
    have htake_op : ((s.stepStation v).partialOper.take (n + 1)).sum =
        ((s.stepStation v).vehOper : ℤ) := by
      rw [stepStation_def]; dsimp only
      change ((baseOper ++ [_]).take (n + 1)).sum = _
      rw [List.take_of_length_le (by simp [hlen_base]), List.sum_append, List.sum_singleton,
        hbase_sum]; dsimp [extra, beta]; split_ifs <;> omega
    have htake_dm : ((s.stepStation v).partialDam.take (n + 1)).sum =
        ((s.stepStation v).vehDam : ℤ) := by
      rw [stepStation_def]; dsimp only
      rw [List.take_of_length_le (by simp [hlen_dm, n]), List.sum_append, List.sum_singleton,
        hsum_dm]; push_cast; rfl
    have hcap1 := hval'.2.2.2.2.1; have hcap2 := hval'.2.2.2.2.2
    refine ⟨by rw [htake_op]; exact Int.natCast_nonneg _,
      by rw [htake_dm]; exact Int.natCast_nonneg _,
      by rw [htake_op, htake_dm]; exact_mod_cast hcap1,
      fun _ ↦ by rw [htake_op, htake_dm]; omega,
      fun hst_n ↦ by simp [n] at hst_n⟩

private lemma stepStation_isConsistentLoading [Fintype V]
    {startImb : V → ℤ} {startDam : V → ℕ} {startDepot : ℕ} {s : RMSState I}
    (hs : IsConsistentLoading startImb startDam startDepot s)
    {v : V} (hv : v ∈ s.rawStationCandidates) :
    IsConsistentLoading startImb startDam startDepot (s.stepStation v) := by
  classical
  obtain ⟨hpref', hdep_eq'⟩ := stepStation_prefix_and_depot hs hv
  rcases hs with ⟨hval, hlen_op, hlen_dm, hlast_lt, hlast_st, _, _, hno_after,
    hsum_op, hsum_dm, hdep_tot, hrem_eq, hsigns, hstat⟩
  let n := s.partialStops.length; let beta := s.moveOper v; let alpha := s.moveDam v
  let extra := if 0 ≤ s.remImbalance v then 0 else beta - s.vehOper
  have hextra_dep : extra ≤ s.remDepotOper := by
    dsimp [extra, beta]; rw [moveOper_def]; split_ifs <;> omega
  have hlast_op_lt : s.lastDepotIdx < s.partialOper.length := hlen_op ▸ hlast_lt
  have hgetD_last : s.partialOper.getD s.lastDepotIdx 0 = s.partialOper[s.lastDepotIdx] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_op_lt]
  let baseOper := if 0 ≤ s.remImbalance v then s.partialOper
    else s.partialOper.set s.lastDepotIdx (s.partialOper.getD s.lastDepotIdx 0 + (extra : ℤ))
  have hlen_base : baseOper.length = n := by dsimp [baseOper]; split_ifs <;> simp [hlen_op, n]
  refine ⟨stepStation_isValidState hval hv,
    by rw [stepStation_def]; dsimp only
       change (baseOper ++ [_]).length = (s.partialStops ++ [_]).length; simp [hlen_base, n],
    by rw [stepStation_def]; simp [hlen_dm], by rw [stepStation_def]; simp; omega,
    by rw [stepStation_def]; simp [List.getElem?_append_left hlast_lt, hlast_st],
    hpref', hdep_eq', ?_, ?_, ?_, ?_, ?_, ?_, stepStation_station_invariants hstat⟩
  · intro i hi1 hi2
    simp only [stepStation_partialStops, List.length_append, List.length_singleton] at hi1 hi2
    by_cases hin : i < n
    · simp only [stepStation_partialStops, List.getElem?_append_left hin]; exact hno_after i hi1 hin
    · have hieq : i = n := by omega
      subst hieq; simp [n]
  · rw [stepStation_def]; dsimp only
    change (baseOper ++ [_]).sum = _; rw [List.sum_append, List.sum_singleton]
    have hbase_sum : baseOper.sum = (s.vehOper : ℤ) + extra := by
      dsimp [baseOper]; split_ifs with hnn
      · simp [hnn, extra, hsum_op]
      · rw [list_set_sum s.partialOper hlast_op_lt, hgetD_last, hsum_op]; ring
    rw [hbase_sum]; dsimp [extra, beta]; split_ifs <;> omega
  · rw [stepStation_def]; simp [hsum_dm]
  · rw [stepStation_def]; dsimp only
    change (s.depotUsed + extra) + (s.remDepotOper - extra) = startDepot; omega
  · intro w
    have hbase_node : listNodeSum s.partialStops baseOper (some w) =
        listNodeSum s.partialStops s.partialOper (some w) := by
      dsimp [baseOper]; split_ifs
      · rfl
      · exact listNodeSum_set_depot _ _ hlast_st _ w
    constructor
    · rw [stepStation_def]; dsimp only
      change (if w = v then if 0 ≤ s.remImbalance v then s.remImbalance v - (beta : ℤ)
          else s.remImbalance v + (beta : ℤ) else s.remImbalance w) =
        startImb w - listNodeSum (s.partialStops ++ [some v])
          (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]) (some w)
      rw [listNodeSum_append _ _ hlen_base, hbase_node]
      by_cases hwv : w = v
      · subst hwv; simp only [↓reduceIte]; rw [(hrem_eq w).1]; split_ifs <;> ring
      · simp [hwv, ne_comm.mp hwv, (hrem_eq w).1]
    · rw [stepStation_def]; dsimp only
      change ((if w = v then s.remDamaged v - alpha else s.remDamaged w : ℕ) : ℤ) =
        (startDam w : ℤ) - listNodeSum (s.partialStops ++ [some v])
          (s.partialDam ++ [(alpha : ℤ)]) (some w)
      rw [listNodeSum_append _ _ hlen_dm]
      have hrem_d := (hrem_eq w).2
      have halpha_le : alpha ≤ s.remDamaged v := by
        dsimp [alpha]; rw [moveDam_def]; split_ifs <;> exact min_le_right _ _
      by_cases hwv : w = v
      · subst hwv; simp only [↓reduceIte]; omega
      · simp only [hwv, Option.some.injEq, ne_comm.mp hwv, ↓reduceIte, add_zero]; exact hrem_d
  · intro i w hi hst_i
    simp only [stepStation_partialStops, List.length_append, List.length_singleton] at hi
    by_cases hin : i < n
    · rw [stepStation_partialStops, List.getElem?_append_left hin] at hst_i
      have hne_last : i ≠ s.lastDepotIdx := fun heq ↦ by
        subst heq; rw [hlast_st] at hst_i; cases hst_i
      have hget_op : (s.stepStation v).partialOper.getD i 0 = s.partialOper.getD i 0 := by
        rw [stepStation_def]; dsimp only
        change (baseOper ++ [_]).getD i 0 = _
        have h1 : (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD
            i 0 = baseOper.getD i 0 := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : i < baseOper.length)]
        rw [h1]; dsimp [baseOper]; split_ifs
        · rfl
        · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_last.symm]
      have hget_dm : (s.stepStation v).partialDam.getD i 0 = s.partialDam.getD i 0 := by
        rw [stepStation_def]; dsimp only
        change (s.partialDam ++ [(alpha : ℤ)]).getD i 0 = _
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < s.partialDam.length)]
      rw [hget_op, hget_dm]; exact hsigns i w hin hst_i
    · have hieq : i = n := by omega
      subst hieq; simp only [stepStation_partialStops, n, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hst_i; subst hst_i
      have hget_op : (s.stepStation v).partialOper.getD n 0 =
          if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ) := by
        rw [stepStation_def]; dsimp only
        change (baseOper ++ [if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)]).getD n 0 = _
        simp [hlen_base, List.getD_eq_getElem?_getD]
      have hget_dm : (s.stepStation v).partialDam.getD n 0 = (alpha : ℤ) := by
        rw [stepStation_def]; dsimp only
        change (s.partialDam ++ [(alpha : ℤ)]).getD n 0 = _
        simp [n, hlen_dm, List.getD_eq_getElem?_getD]
      rw [hget_op, hget_dm]; have hw := hstat v
      refine ⟨fun hp ↦ by simp [(hw.1 hp).1], fun hz ↦ by simp [hw.2.1 hz, beta, moveOper_def],
        fun hn ↦ ?_, fun _ ↦ Int.natCast_nonneg _, fun _ ↦ ?_⟩
      · by_cases hnn : 0 ≤ s.remImbalance v
        · have h0 : s.remImbalance v = 0 := by have := (hw.2.2.1 hn).2; omega
          simp [h0, beta, moveOper_def]
        · simp [hnn]
      · have hr0 : s.remDamaged v = 0 := by have := hw.2.2.2.1; omega
        simp [alpha, moveDam_def, hr0]

/-- Strictly decreasing integer potential governing Algorithm 2's inner `WHILE |F| ≠ ∅` loop:
$$2 \sum_{v \in V} (|\bar{d}_v| + \bar{a}_v) + \mathbf{1}_{\bar{a}^l > 0}.$$ -/
noncomputable def rmsPotential [Fintype V] (s : RMSState I) : ℕ :=
  2 * (∑ v : V, ((s.remImbalance v).natAbs + s.remDamaged v)) + (if 0 < s.vehDam then 1 else 0)

/-- Definitional formula for `rmsPotential`. -/
theorem rmsPotential_def [Fintype V] (s : RMSState I) :
    s.rmsPotential =
      2 * (∑ v : V, ((s.remImbalance v).natAbs + s.remDamaged v)) +
        (if 0 < s.vehDam then 1 else 0) := rfl
/-- `stepDepot` strictly decreases `rmsPotential` whenever `none ∈ s.filteredCandidates`. -/
theorem rmsPotential_stepDepot_lt [Fintype V] {s : RMSState I}
    (hmem : none ∈ s.filteredCandidates) : s.stepDepot.rmsPotential < s.rmsPotential := by
  rw [mem_filteredCandidates_iff, mem_rawCandidates_iff] at hmem
  have hd_pos : 0 < s.vehDam := hmem.1.2
  rw [rmsPotential_def, rmsPotential_def, stepDepot_def]
  simp only [hd_pos, ↓reduceIte, lt_self_iff_false, add_zero]; omega

/-- `stepStation v` strictly decreases `rmsPotential` whenever `some v ∈ s.filteredCandidates`. -/
theorem rmsPotential_stepStation_lt [Fintype V] {s : RMSState I} {v : V}
    (hmem : some v ∈ s.filteredCandidates) :
    (s.stepStation v).rmsPotential < s.rmsPotential := by
  classical
  rw [mem_filteredCandidates_iff, mem_rawCandidates_iff] at hmem
  have hpos : 0 < s.moveOper v + s.moveDam v := hmem.2
  have hbeta_pos : 0 ≤ s.remImbalance v → (s.moveOper v : ℤ) ≤ s.remImbalance v := by
    intro hnn; simp only [moveOper_def, hnn, ↓reduceIte]; omega
  have hbeta_neg : s.remImbalance v < 0 → (s.moveOper v : ℤ) ≤ -s.remImbalance v := by
    intro hneg; simp only [moveOper_def, not_le.mpr hneg, ↓reduceIte]; omega
  have halpha : s.moveDam v ≤ s.remDamaged v := by
    simp only [moveDam_def]; split_ifs <;> exact min_le_right _ _
  have hv_lt : ((s.stepStation v).remImbalance v).natAbs + (s.stepStation v).remDamaged v +
      (s.moveOper v + s.moveDam v) = (s.remImbalance v).natAbs + s.remDamaged v := by
    simp only [stepStation_remImbalance, stepStation_remDamaged, ↓reduceIte]; split_ifs with hnn
    · have := hbeta_pos hnn; omega
    · have := hbeta_neg (not_le.mp hnn); omega
  have hsum_eq : (∑ w : V, (((s.stepStation v).remImbalance w).natAbs +
        (s.stepStation v).remDamaged w)) + (s.moveOper v + s.moveDam v) =
      ∑ w : V, ((s.remImbalance w).natAbs + s.remDamaged w) := by
    have h1 := (Finset.add_sum_erase Finset.univ
      (fun w ↦ (((s.stepStation v).remImbalance w).natAbs + (s.stepStation v).remDamaged w))
      (Finset.mem_univ v)).symm
    have h2 := (Finset.add_sum_erase Finset.univ
      (fun w ↦ ((s.remImbalance w).natAbs + s.remDamaged w)) (Finset.mem_univ v)).symm
    have herase : (∑ w ∈ Finset.univ.erase v,
        (((s.stepStation v).remImbalance w).natAbs + (s.stepStation v).remDamaged w)) =
        ∑ w ∈ Finset.univ.erase v, ((s.remImbalance w).natAbs + s.remDamaged w) :=
      Finset.sum_congr rfl fun w hw ↦ by
        simp [stepStation_remImbalance, stepStation_remDamaged, (Finset.mem_erase.mp hw).1]
    rw [h1, h2, herase]; omega
  simp only [rmsPotential_def]
  have hind1 : (if 0 < (s.stepStation v).vehDam then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Select the next node $v^* \in F$ in Algorithm 2: chooses `choice` if `choice` belongs to
`rclCandidates` (when nonempty, or `filteredCandidates` as fallback), else chooses a canonical
member of that set. -/
noncomputable def selectNextCandidate [Fintype V] (s : RMSState I) (theta mu eps : ℝ)
    (choice : Option V) (hne : s.filteredCandidates.Nonempty) : Option V := by
  classical
  let cands := if (s.rclCandidates theta mu eps hne).Nonempty then
    s.rclCandidates theta mu eps hne else s.filteredCandidates
  have hcands : cands.Nonempty := by
    dsimp [cands]; split_ifs with hrcl
    · exact hrcl
    · exact hne
  exact if choice ∈ cands then choice else Classical.choose hcands

/-- `selectNextCandidate` always belongs to `filteredCandidates`. -/
theorem selectNextCandidate_mem_filtered [Fintype V] (s : RMSState I) (theta mu eps : ℝ)
    (choice : Option V) (hne : s.filteredCandidates.Nonempty) :
    s.selectNextCandidate theta mu eps choice hne ∈ s.filteredCandidates := by
  classical
  unfold selectNextCandidate; dsimp only; split_ifs with hrcl hch hch2
  · exact ((mem_rclCandidates_iff _ _ _ _ _ _).mp hch).1
  · exact ((mem_rclCandidates_iff _ _ _ _ _ _).mp (Classical.choose_spec hrcl)).1
  · exact hch2
  · exact Classical.choose_spec hne

/-- Whenever `rclCandidates` is nonempty, `selectNextCandidate` belongs to `rclCandidates` (and
equals `choice` if `choice ∈ rclCandidates`). -/
theorem selectNextCandidate_mem_rclCandidates [Fintype V] (s : RMSState I) (theta mu eps : ℝ)
    (choice : Option V) (hne : s.filteredCandidates.Nonempty)
    (hrcl : (s.rclCandidates theta mu eps hne).Nonempty) :
    s.selectNextCandidate theta mu eps choice hne ∈ s.rclCandidates theta mu eps hne ∧
    (choice ∈ s.rclCandidates theta mu eps hne →
      s.selectNextCandidate theta mu eps choice hne = choice) := by
  classical
  unfold selectNextCandidate; dsimp only; simp only [hrcl, ↓reduceIte]
  split_ifs with hch
  · exact ⟨hch, fun _ ↦ rfl⟩
  · exact ⟨Classical.choose_spec hrcl, fun h ↦ absurd h hch⟩

/-- Terminating inner `WHILE |F| ≠ ∅` loop of Algorithm 2 for a single vehicle: repeatedly selects
a candidate via `selectNextCandidate` and applies `stepStation` or `stepDepot` until
`filteredCandidates = ∅`. -/
noncomputable def rmsVehicleLoop [Fintype V] (theta mu : ℝ) (eps : ℕ → ℝ)
    (choices : ℕ → Option V) (step : ℕ) (s : RMSState I) : RMSState I :=
  if hne : s.filteredCandidates.Nonempty then
    match hsel : s.selectNextCandidate theta mu (eps step) (choices step) hne with
    | none =>
        have hmem : none ∈ s.filteredCandidates :=
          hsel ▸ s.selectNextCandidate_mem_filtered theta mu (eps step) (choices step) hne
        have _ := rmsPotential_stepDepot_lt hmem
        rmsVehicleLoop theta mu eps choices (step + 1) s.stepDepot
    | some v =>
        have hmem : some v ∈ s.filteredCandidates :=
          hsel ▸ s.selectNextCandidate_mem_filtered theta mu (eps step) (choices step) hne
        have _ := rmsPotential_stepStation_lt hmem
        rmsVehicleLoop theta mu eps choices (step + 1) (s.stepStation v)
  else s
termination_by s.rmsPotential

/-- When `filteredCandidates` is empty, `rmsVehicleLoop` returns `s` immediately. -/
theorem rmsVehicleLoop_of_eq_empty [Fintype V] (theta mu : ℝ) (eps : ℕ → ℝ)
    (choices : ℕ → Option V) (step : ℕ) {s : RMSState I} (h : s.filteredCandidates = ∅) :
    rmsVehicleLoop theta mu eps choices step s = s := by
  rw [rmsVehicleLoop]; simp [h]

/-- One-step unfolding equation for `rmsVehicleLoop` when `filteredCandidates` is nonempty. -/
theorem rmsVehicleLoop_of_nonempty [Fintype V] (theta mu : ℝ) (eps : ℕ → ℝ)
    (choices : ℕ → Option V) (step : ℕ) {s : RMSState I} (hne : s.filteredCandidates.Nonempty) :
    rmsVehicleLoop theta mu eps choices step s =
      match s.selectNextCandidate theta mu (eps step) (choices step) hne with
      | none => rmsVehicleLoop theta mu eps choices (step + 1) s.stepDepot
      | some v => rmsVehicleLoop theta mu eps choices (step + 1) (s.stepStation v) := by
  conv_lhs => rw [rmsVehicleLoop]
  simp only [hne, ↓reduceDIte]
  split
  · rename_i hsel; rw [hsel]
  · rename_i v hsel; rw [hsel]

/-- `rmsVehicleLoop` preserves `vehicle`, `IsConsistentLoading`, and terminates with
`filteredCandidates = ∅`. -/
theorem rmsVehicleLoop_isConsistentLoading [Fintype V] (hI : I.IsWellPosed)
    (theta mu : ℝ) (eps : ℕ → ℝ) (choices : ℕ → Option V)
    {startImb : V → ℤ} {startDam : V → ℕ} {startDepot : ℕ}
    (step : ℕ) {s : RMSState I} (hs : IsConsistentLoading startImb startDam startDepot s) :
    (rmsVehicleLoop theta mu eps choices step s).vehicle = s.vehicle ∧
    IsConsistentLoading startImb startDam startDepot (rmsVehicleLoop theta mu eps choices step s) ∧
    (rmsVehicleLoop theta mu eps choices step s).filteredCandidates = ∅ := by
  have main : ∀ n : ℕ, ∀ (step : ℕ) (s : RMSState I), s.rmsPotential ≤ n →
      IsConsistentLoading startImb startDam startDepot s →
      (rmsVehicleLoop theta mu eps choices step s).vehicle = s.vehicle ∧
      IsConsistentLoading startImb startDam startDepot
        (rmsVehicleLoop theta mu eps choices step s) ∧
      (rmsVehicleLoop theta mu eps choices step s).filteredCandidates = ∅ := by
    intro n; induction n with
    | zero =>
      intro step s hpot hs'; rw [rmsVehicleLoop]; split_ifs with hne
      · obtain ⟨u, hu⟩ := hne; cases u with
        | none => exact absurd (rmsPotential_stepDepot_lt hu) (by omega)
        | some v => exact absurd (rmsPotential_stepStation_lt hu) (by omega)
      · exact ⟨rfl, hs', Finset.not_nonempty_iff_eq_empty.mp hne⟩
    | succ n ih =>
      intro step s hpot hs'; rw [rmsVehicleLoop]; split_ifs with hne
      · split
        · rename_i hsel
          have hmem := hsel ▸ s.selectNextCandidate_mem_filtered theta mu (eps step)
            (choices step) hne
          have _ := rmsPotential_stepDepot_lt hmem
          exact ih (step + 1) s.stepDepot (by omega) (stepDepot_isConsistentLoading hI hs')
        · rename_i v hsel
          have hmem := hsel ▸ s.selectNextCandidate_mem_filtered theta mu (eps step)
            (choices step) hne
          have _ := rmsPotential_stepStation_lt hmem
          have hv_raw : v ∈ s.rawStationCandidates :=
            ((mem_rawCandidates_iff s (some v)).mp
              ((mem_filteredCandidates_iff s (some v)).mp hmem).1)
          exact ih (step + 1) (s.stepStation v) (by omega)
            (stepStation_isConsistentLoading hs' hv_raw)
      · exact ⟨rfl, hs', Finset.not_nonempty_iff_eq_empty.mp hne⟩
  exact main s.rmsPotential step s le_rfl hs

/-- On `sampleInstance`, the initial Phase I state for vehicle `0` is valid and has nonempty
`filteredCandidates` and `rclCandidates` for `(θ, μ, ε) = (1/2, 1, 1/2)`. -/
theorem startInstance_sampleInstance_rclCandidates_nonempty :
    let s := startInstance sampleInstance 0
    ∃ hne : s.filteredCandidates.Nonempty,
      s.IsValidState ∧ (s.rclCandidates (1 / 2) 1 (1 / 2) hne).Nonempty := by
  intro s; have hI := sampleInstance_isWellPosed
  have hs : s.IsValidState := isValidState_init hI 0 _ _ _
  have hmem0 : some (0 : Fin 3) ∈ s.filteredCandidates := by
    rw [mem_filteredCandidates_iff, mem_rawCandidates_iff]; dsimp only
    rw [mem_rawStationCandidates_iff]
    refine ⟨⟨by dsimp only [s]; rw [startInstance_def, init_def]; simp, Or.inr (Or.inl ?_), ?_⟩, ?_⟩
    · rw [mem_remSurplusStations_iff]
      dsimp only [s]; rw [startInstance_def, init_def]; simp [SSBRPInstance.initImbalance_def]
    · dsimp only [s]; rw [startInstance_def, init_def]; simp; norm_num
    · simp only [s, startInstance_def, init_def, moveOper_def, moveDam_def,
        SSBRPInstance.initImbalance_def]
      decide
  exact ⟨⟨some 0, hmem0⟩, hs, rclCandidates_nonempty_of_filtered_nonempty hI
    (fun _ _ h ↦ sampleInstance_travelTime_pos h) (by norm_num) (by norm_num) ⟨some 0, hmem0⟩⟩

end RMSState

end Papers.arxiv_2407_17635
