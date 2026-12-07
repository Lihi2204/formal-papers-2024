module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00419.CostModel
public import Papers.arxiv_2401_00419.PolyIMS
import Cslib.Algorithms.Lean.Sort.Insertion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Step-Counted `LPT` Schedule Construction (`Steps 2–3`)

This module implements Steps 2 and 3 of `Bot-approx` (`main.tex:303-350,364-440`) as genuine
step-counted algorithms in `Cslib.Algorithms.Lean.TimeM ℕ`:

* `packingVolumeM`, `polyIMSItemsM`: construct a permutation of the block items `I(π)` in
  `O(K P T)` operations.
* `sortBlockItemsM`: sort `I(π)` by descending block size via `Cslib`'s `List.insertionSortM` in
  `O(|I(π)|²)` operations.
* `listScheduleBlockItemsM`, `buildScheduleM`, `makespanOfLoadsM`, `lptScheduleOfPackingM`: assign
  sorted block items greedily to minimum-load periods (`O(|I(π)| · T)`), reconstruct the
  `Multi_Bot` schedule (`O(P K T + |I(π)|)`), and compute its makespan (`O(T)`).

## Main results

* `lptScheduleOfPackingM_spec`: `(lptScheduleOfPackingM inst π).ret` computes the makespan of a
  schedule `scheduleOfBlockList inst items σ` for a descending-sorted permutation `items` of
  `polyIMSItems inst π` and a list schedule `σ`.
* `lptScheduleOfPackingM_time_le`: `(lptScheduleOfPackingM inst π).time ≤ 520 · K² P² T²`.
-/

public section

namespace Papers.arxiv_2401_00419

open Cslib.Algorithms.Lean Finset

/-! ### Executable `TimeM ℕ` Steps 2 & 3 (`polyIMSItemsM`, `sortBlockItemsM`, list scheduling) -/

/-- Step-counted volume computation `vol(π) = ∑_k ∑_p (p + 1) · π_{p,k}` in `TimeM ℕ`. -/
def packingVolumeM (inst : MultiBotInstance) (π : Packing inst.P inst.K) : TimeM ℕ ℕ :=
  forNatM inst.K 0 fun k accK ↦
    if hk : k < inst.K then
      forNatM inst.P accK fun p accP ↦
        if hp : p < inst.P then do
          let sz ← addM p 1
          let term ← mulM sz (π ⟨p, hp⟩ ⟨k, hk⟩)
          addM accP term
        else pure accP
    else pure accK

private theorem packingVolumeM_ret (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    (packingVolumeM inst π).ret = packingVolume π := by
  dsimp only [packingVolumeM]
  have hInv := forNatM_ret_spec inst.K 0
    (fun k accK ↦
      if hk : k < inst.K then
        forNatM inst.P accK fun p accP ↦
          if hp : p < inst.P then do
            let sz ← addM p 1
            let term ← mulM sz (π ⟨p, hp⟩ ⟨k, hk⟩)
            addM accP term
          else pure accP
      else pure accK)
    (fun m acc ↦ acc = ∑ k : Fin inst.K with k.val < m,
      ∑ p : Fin inst.P, (p.val + 1) * π p k)
    (by simp)
    fun m hm acc hacc ↦ by
      simp only [hm, ↓reduceDIte]
      have hInner := forNatM_ret_spec inst.P acc
        (fun p accP ↦
          if hp : p < inst.P then do
            let sz ← addM p 1
            let term ← mulM sz (π ⟨p, hp⟩ ⟨m, hm⟩)
            addM accP term
          else pure accP)
        (fun n accP ↦ accP = acc + ∑ p : Fin inst.P with p.val < n,
          (p.val + 1) * π p ⟨m, hm⟩)
        (by simp)
        fun p hp accP haccP ↦ by
          simp only [hp, ↓reduceDIte, TimeM.ret_bind, addM_ret, mulM_ret]
          rw [haccP, add_assoc]
          congr 1
          have hsub : (Finset.univ.filter fun q : Fin inst.P ↦ q.val < p + 1) =
              insert ⟨p, hp⟩ (Finset.univ.filter fun q : Fin inst.P ↦ q.val < p) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hsub, Finset.sum_insert (by simp), add_comm]
      rw [hInner, hacc]
      have hsubK : (Finset.univ.filter fun k : Fin inst.K ↦ k.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun k : Fin inst.K ↦ k.val < m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hsubK, Finset.sum_insert (by simp), add_comm]
      congr 1
      refine Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
  rw [hInv]
  change (∑ k : Fin inst.K with k.val < inst.K, _) =
    ∑ k : Fin inst.K, ∑ p : Fin inst.P, (p.val + 1) * π p k
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ rfl

private theorem packingVolumeM_time_le (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    (packingVolumeM inst π).time ≤ 7 * (inst.K * inst.P) := by
  dsimp only [packingVolumeM]
  have hloop := forNatM_time_le_const inst.K 0
    (fun k accK ↦
      if hk : k < inst.K then
        forNatM inst.P accK fun p accP ↦
          if hp : p < inst.P then do
            let sz ← addM p 1
            let term ← mulM sz (π ⟨p, hp⟩ ⟨k, hk⟩)
            addM accP term
          else pure accP
      else pure accK)
    (1 + 4 * inst.P)
    fun k hk accK ↦ by
      by_cases hk' : k < inst.K
      · simp only [hk', ↓reduceDIte]
        have hIn := forNatM_time_le_const inst.P accK
          (fun p accP ↦
            if hp : p < inst.P then do
              let sz ← addM p 1
              let term ← mulM sz (π ⟨p, hp⟩ ⟨k, hk'⟩)
              addM accP term
            else pure accP)
          3
          fun p _ accP ↦ by
            by_cases hp' : p < inst.P
            · simp only [hp', ↓reduceDIte, TimeM.time_bind]
              have ha : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
              have hm : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
              rw [ha, hm, ha]
            · simp [hp', TimeM.time_pure]
        omega
      · simp [hk', TimeM.time_pure]
  have hK := inst.hK
  have hP := inst.hP
  have hKP : 1 ≤ inst.K * inst.P := Nat.mul_pos hK hP
  have hK_le : inst.K ≤ inst.K * inst.P := Nat.le_mul_of_pos_right _ hP
  calc _ ≤ 1 + inst.K * (1 + 4 * inst.P + 1) := hloop
    _ = 1 + 2 * inst.K + 4 * (inst.K * inst.P) := by ring
    _ ≤ 7 * (inst.K * inst.P) := by omega

/-- Prepend `n` copies of `x` to `acc` in `TimeM ℕ`. -/
def replicateAccM {α : Type*} (n : ℕ) (x : α) (acc : List α) : TimeM ℕ (List α) :=
  forNatM n acc fun _ l ↦ do
    TimeM.tick 1
    pure (x :: l)

private theorem replicateAccM_ret {α : Type*} (n : ℕ) (x : α) (acc : List α) :
    (replicateAccM n x acc).ret = List.replicate n x ++ acc := by
  dsimp only [replicateAccM]
  exact forNatM_ret_spec n acc _ (fun m l ↦ l = List.replicate m x ++ acc) rfl
    fun m _ l hl ↦ by simp [hl, List.replicate_succ]

private theorem replicateAccM_time_le {α : Type*} (n : ℕ) (x : α) (acc : List α) :
    (replicateAccM n x acc).time ≤ 1 + 2 * n := by
  refine (forNatM_time_le_const n acc _ 1 fun _ _ _ ↦ by
    simp [TimeM.time_tick]).trans_eq (by ring)

/-- Prepend the grouped block items of `(p, k)` (`pairBlockItems inst π p k`) to `acc` in
`TimeM ℕ`. -/
def pairBlockItemsAccM (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (vol threePT : ℕ) (p : Fin inst.P) (k : Fin inst.K)
    (acc : List (BlockItem inst.P inst.K)) :
    TimeM ℕ (List (BlockItem inst.P inst.K)) := do
  let small ← leM vol threePT
  if small then
    replicateAccM (π p k) ⟨p, k, 1⟩ acc
  else
    let p1 ← addM p.val 1
    let tp1 ← mulM 3 p1
    let den ← mulM tp1 inst.T
    let α ← divM vol den
    let q ← divM (π p k) α
    let qα ← mulM q α
    let r ← subM (π p k) qα
    let hasR ← ltM 0 r
    let tail ←
      if hasR then do
        TimeM.tick 1
        pure (⟨p, k, r⟩ :: acc)
      else pure acc
    replicateAccM q ⟨p, k, α⟩ tail

private theorem pairBlockItems_eq_of_le (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) (hle : packingVolume π ≤ 3 * inst.P * inst.T) :
    pairBlockItems inst π p k = List.replicate (π p k) ⟨p, k, 1⟩ := by
  change (if packingVolume π ≤ 3 * inst.P * inst.T then _ else _) = _
  simp [hle]

private theorem pairBlockItems_eq_of_gt (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (k : Fin inst.K) (hgt : ¬ packingVolume π ≤ 3 * inst.P * inst.T) :
    pairBlockItems inst π p k =
      List.replicate (π p k / blockAlpha inst π p) ⟨p, k, blockAlpha inst π p⟩ ++
        if 0 < π p k % blockAlpha inst π p then [⟨p, k, π p k % blockAlpha inst π p⟩]
        else [] := by
  change (if packingVolume π ≤ 3 * inst.P * inst.T then _ else _) = _
  simp [hgt]

private theorem pairBlockItemsAccM_ret (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (vol threePT : ℕ) (hvol : vol = packingVolume π) (h3 : threePT = 3 * inst.P * inst.T)
    (p : Fin inst.P) (k : Fin inst.K) (acc : List (BlockItem inst.P inst.K)) :
    (pairBlockItemsAccM inst π vol threePT p k acc).ret =
      pairBlockItems inst π p k ++ acc := by
  subst hvol h3
  dsimp only [pairBlockItemsAccM]
  simp only [TimeM.ret_bind, leM_ret]
  by_cases hle : packingVolume π ≤ 3 * inst.P * inst.T
  · simp only [hle, decide_true, ↓reduceIte, replicateAccM_ret]
    rw [pairBlockItems_eq_of_le inst π p k hle]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [TimeM.ret_bind, addM_ret, mulM_ret, divM_ret, subM_ret, ltM_ret]
    have hα : packingVolume π / (3 * (p.val + 1) * inst.T) = blockAlpha inst π p := rfl
    have hr : π p k - π p k / blockAlpha inst π p * blockAlpha inst π p =
        π p k % blockAlpha inst π p := by
      rw [mul_comm, ← Nat.mod_eq_sub_mul_div]
    rw [hα, hr, pairBlockItems_eq_of_gt inst π p k hle, List.append_assoc]
    by_cases hrpos : 0 < π p k % blockAlpha inst π p
    · simp [hrpos, replicateAccM_ret]
    · simp [hrpos, replicateAccM_ret]

private theorem pairBlockItemsAccM_time_le (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (vol threePT : ℕ) (hvol : vol = packingVolume π) (h3 : threePT = 3 * inst.P * inst.T)
    (p : Fin inst.P) (k : Fin inst.K) (acc : List (BlockItem inst.P inst.K)) :
    (pairBlockItemsAccM inst π vol threePT p k acc).time ≤
      11 + 2 * (pairBlockItems inst π p k).length := by
  subst hvol h3
  dsimp only [pairBlockItemsAccM]
  simp only [TimeM.time_bind, leM_ret]
  have hleM : ∀ a b, (leM a b).time = 1 := fun _ _ ↦ rfl
  by_cases hle : packingVolume π ≤ 3 * inst.P * inst.T
  · simp only [hle, decide_true, ↓reduceIte, hleM]
    have hrep := replicateAccM_time_le (π p k) ⟨p, k, 1⟩ acc
    have hlen : (pairBlockItems inst π p k).length = π p k := by
      rw [pairBlockItems_eq_of_le inst π p k hle, List.length_replicate]
    omega
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hleM]
    simp only [TimeM.time_bind, addM_ret, mulM_ret, divM_ret, subM_ret, ltM_ret]
    have ha : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
    have hm : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
    have hd : ∀ a b, (divM a b).time = 1 := fun _ _ ↦ rfl
    have hs : ∀ a b, (subM a b).time = 1 := fun _ _ ↦ rfl
    have hl : ∀ a b, (ltM a b).time = 1 := fun _ _ ↦ rfl
    rw [ha, hm, hm, hd, hd, hm, hs, hl]
    have hα : packingVolume π / (3 * (p.val + 1) * inst.T) = blockAlpha inst π p := rfl
    have hlen : (pairBlockItems inst π p k).length =
        π p k / blockAlpha inst π p +
          if 0 < π p k % blockAlpha inst π p then 1 else 0 := by
      rw [pairBlockItems_eq_of_gt inst π p k hle, List.length_append, List.length_replicate]
      split_ifs <;> simp
    have hrep := fun tail ↦
      replicateAccM_time_le (π p k / blockAlpha inst π p)
        (⟨p, k, blockAlpha inst π p⟩ : BlockItem inst.P inst.K) tail
    rw [hα]
    by_cases hr : 0 < π p k - π p k / blockAlpha inst π p * blockAlpha inst π p
    · have hr' : 0 < π p k % blockAlpha inst π p := by
        simpa [Nat.mod_eq_sub_mul_div, mul_comm] using hr
      simp only [hr, decide_true, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, TimeM.time_tick,
        TimeM.ret_pure]
      simp only [hr', ↓reduceIte] at hlen
      have := hrep ((⟨p, k, π p k - π p k / blockAlpha inst π p * blockAlpha inst π p⟩ :
        BlockItem inst.P inst.K) :: acc)
      omega
    · have hr' : ¬ 0 < π p k % blockAlpha inst π p := by
        simpa [Nat.mod_eq_sub_mul_div, mul_comm] using hr
      simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte,
        TimeM.time_bind, TimeM.time_pure, TimeM.ret_pure]
      simp only [hr', ↓reduceIte] at hlen
      have := hrep acc
      omega

private def polyIMSItemsCellM (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (vol threePT : ℕ) (p : Fin inst.P) (k : ℕ)
    (accK : List (BlockItem inst.P inst.K)) :
    TimeM ℕ (List (BlockItem inst.P inst.K)) :=
  if hk : k < inst.K then pairBlockItemsAccM inst π vol threePT p ⟨k, hk⟩ accK
  else pure accK

private def polyIMSItemsRowM (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (vol threePT : ℕ) (p : ℕ) (accP : List (BlockItem inst.P inst.K)) :
    TimeM ℕ (List (BlockItem inst.P inst.K)) :=
  if hp : p < inst.P then
    forNatM inst.K accP (polyIMSItemsCellM inst π vol threePT ⟨p, hp⟩)
  else pure accP

/-- Step-counted `TimeM ℕ` construction of a permutation of `polyIMSItems inst π` in
`O(P K T)` operations. -/
def polyIMSItemsM (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    TimeM ℕ (List (BlockItem inst.P inst.K)) := do
  let vol ← packingVolumeM inst π
  let tp ← mulM 3 inst.P
  let threePT ← mulM tp inst.T
  forNatM inst.P ([] : List (BlockItem inst.P inst.K)) (polyIMSItemsRowM inst π vol threePT)

private theorem polyIMSItemsM_inner_perm (inst : MultiBotInstance) (π : Packing inst.P inst.K)
    (p : Fin inst.P) (acc : List (BlockItem inst.P inst.K)) :
    (forNatM inst.K acc
        (polyIMSItemsCellM inst π (packingVolume π) (3 * inst.P * inst.T) p)).ret.Perm
      (acc ++ (List.finRange inst.K).flatMap fun k ↦ pairBlockItems inst π p k) := by
  have hIn := forNatM_ret_spec inst.K acc
    (polyIMSItemsCellM inst π (packingVolume π) (3 * inst.P * inst.T) p)
    (fun n accK ↦ accK.Perm (acc ++ ((List.finRange inst.K).take n).flatMap fun k ↦
      pairBlockItems inst π p k))
    (by simp)
    fun n hn accK haccK ↦ by
      dsimp only [polyIMSItemsCellM]
      simp only [hn, ↓reduceDIte, pairBlockItemsAccM_ret _ _ _ _ rfl rfl]
      have htake : (List.finRange inst.K).take (n + 1) =
          (List.finRange inst.K).take n ++ [⟨n, hn⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hn])]; simp
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      let tail := ((List.finRange inst.K).take n).flatMap fun k ↦ pairBlockItems inst π p k
      have h1 : (pairBlockItems inst π p ⟨n, hn⟩ ++ accK).Perm
          (pairBlockItems inst π p ⟨n, hn⟩ ++ (acc ++ tail)) :=
        List.Perm.append_left _ haccK
      have h2 : (pairBlockItems inst π p ⟨n, hn⟩ ++ (acc ++ tail)).Perm
          ((acc ++ tail) ++ pairBlockItems inst π p ⟨n, hn⟩) :=
        List.perm_append_comm
      rw [List.append_assoc] at h2
      exact h1.trans h2
  rw [List.take_of_length_le (by simp)] at hIn
  exact hIn

private theorem polyIMSItemsM_ret_eq (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    (polyIMSItemsM inst π).ret =
      (forNatM inst.P ([] : List (BlockItem inst.P inst.K))
        (polyIMSItemsRowM inst π (packingVolume π) (3 * inst.P * inst.T))).ret := by
  dsimp only [polyIMSItemsM]
  rw [TimeM.ret_bind, packingVolumeM_ret, TimeM.ret_bind, mulM_ret, TimeM.ret_bind, mulM_ret]

private theorem polyIMSItemsM_perm (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    ((polyIMSItemsM inst π).ret).Perm (polyIMSItems inst π) := by
  rw [polyIMSItemsM_ret_eq]
  have hInv := forNatM_ret_spec inst.P ([] : List (BlockItem inst.P inst.K))
    (polyIMSItemsRowM inst π (packingVolume π) (3 * inst.P * inst.T))
    (fun m acc ↦ acc.Perm (((List.finRange inst.P).take m).flatMap fun p ↦
      (List.finRange inst.K).flatMap fun k ↦ pairBlockItems inst π p k))
    (by simp)
    fun m hm acc hacc ↦ by
      dsimp only [polyIMSItemsRowM]
      simp only [hm, ↓reduceDIte]
      have hIn := polyIMSItemsM_inner_perm inst π ⟨m, hm⟩ acc
      have htakeP : (List.finRange inst.P).take (m + 1) =
          (List.finRange inst.P).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm])]; simp
      rw [htakeP, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hIn.trans (List.Perm.append_right _ hacc)
  rw [List.take_of_length_le (by simp)] at hInv
  exact hInv

private theorem polyIMSItemsM_time_le (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    (polyIMSItemsM inst π).time ≤ 45 * (inst.K * inst.P * inst.T) := by
  dsimp only [polyIMSItemsM]
  rw [TimeM.time_bind, packingVolumeM_ret, TimeM.time_bind, mulM_ret, TimeM.time_bind, mulM_ret]
  have hvol := packingVolumeM_time_le inst π
  have hm1 : (mulM 3 inst.P).time = 1 := rfl
  have hm2 : (mulM (3 * inst.P) inst.T).time = 1 := rfl
  let B : ℕ → ℕ := fun p ↦
    if hp : p < inst.P then
      1 + ∑ k ∈ Finset.range inst.K,
        if hk : k < inst.K then 12 + 2 * (pairBlockItems inst π ⟨p, hp⟩ ⟨k, hk⟩).length else 0
    else 0
  have hOuter := (forNatM_spec inst.P ([] : List (BlockItem inst.P inst.K))
    (polyIMSItemsRowM inst π (packingVolume π) (3 * inst.P * inst.T))
    (fun _ _ ↦ True) B trivial
    fun p hp accP _ ↦ by
      refine ⟨trivial, ?_⟩
      dsimp only [polyIMSItemsRowM]
      simp only [hp, ↓reduceDIte]
      let Bk : ℕ → ℕ := fun k ↦
        if hk : k < inst.K then 11 + 2 * (pairBlockItems inst π ⟨p, hp⟩ ⟨k, hk⟩).length else 0
      have hIn := (forNatM_spec inst.K accP
        (polyIMSItemsCellM inst π (packingVolume π) (3 * inst.P * inst.T) ⟨p, hp⟩)
        (fun _ _ ↦ True) Bk trivial
        fun k hk accK _ ↦ ⟨trivial, by
          dsimp only [polyIMSItemsCellM, Bk]
          simp only [hk, ↓reduceDIte]
          exact pairBlockItemsAccM_time_le inst π _ _ rfl rfl ⟨p, hp⟩ ⟨k, hk⟩ accK⟩).2
      refine hIn.trans (le_of_eq ?_)
      simp only [B, hp, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      dsimp only [Bk]
      simp only [hk', ↓reduceDIte]
      omega).2
  have hsumB : ∑ p ∈ Finset.range inst.P, (B p + 1) ≤
      14 * (inst.K * inst.P) + 2 * (polyIMSItems inst π).length := by
    have h1 : ∑ p ∈ Finset.range inst.P, (B p + 1) =
        2 * inst.P + 12 * (inst.P * inst.K) +
          2 * ∑ p : Fin inst.P, ∑ k : Fin inst.K, (pairBlockItems inst π p k).length := by
      have hrP : ∑ p ∈ Finset.range inst.P, (B p + 1) =
          ∑ p : Fin inst.P, (B p.val + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hrP]
      have hterm : ∀ p : Fin inst.P, B p.val + 1 =
          2 + 12 * inst.K + 2 * ∑ k : Fin inst.K, (pairBlockItems inst π p k).length := by
        intro p
        have hKeq : ∑ k ∈ Finset.range inst.K,
            (if hk : k < inst.K then 12 + 2 * (pairBlockItems inst π p ⟨k, hk⟩).length else 0) =
            12 * inst.K + 2 * ∑ k : Fin inst.K, (pairBlockItems inst π p k).length := by
          rw [← Fin.sum_univ_eq_sum_range]
          simp only [Fin.isLt, ↓reduceDIte, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, mul_comm inst.K 12]
        simp only [B, p.isLt, ↓reduceDIte]
        rw [hKeq]
        omega
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.mul_sum]
      ring
    have hlen : ∑ p : Fin inst.P, ∑ k : Fin inst.K, (pairBlockItems inst π p k).length =
        (polyIMSItems inst π).length := by
      have hpoly : polyIMSItems inst π =
          (List.finRange inst.P).flatMap fun p ↦
            (List.finRange inst.K).flatMap fun k ↦ pairBlockItems inst π p k := rfl
      rw [hpoly, List.length_flatMap, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [List.length_flatMap, ← Fin.sum_univ_def]
    rw [h1, hlen]
    have hK := inst.hK
    have hP := inst.hP
    have hP_le : inst.P ≤ inst.K * inst.P := Nat.le_mul_of_pos_left _ hK
    have hcomm : inst.P * inst.K = inst.K * inst.P := mul_comm _ _
    omega
  have hN : (polyIMSItems inst π).length ≤ inst.P * inst.K * (6 * inst.T + 1) :=
    polyIMS_card_le inst π
  have hN7 : (polyIMSItems inst π).length ≤ 7 * (inst.K * inst.P * inst.T) := by
    have h1 : 6 * inst.T + 1 ≤ 7 * inst.T := by have := inst.hT; omega
    calc (polyIMSItems inst π).length
        ≤ inst.P * inst.K * (6 * inst.T + 1) := hN
      _ ≤ inst.P * inst.K * (7 * inst.T) := Nat.mul_le_mul_left _ h1
      _ = 7 * (inst.K * inst.P * inst.T) := by ring
  have hKP_le : inst.K * inst.P ≤ inst.K * inst.P * inst.T :=
    Nat.le_mul_of_pos_right _ inst.hT
  have h1le : 1 ≤ inst.K * inst.P * inst.T :=
    Nat.mul_pos (Nat.mul_pos inst.hK inst.hP) inst.hT
  rw [hm1, hm2]
  omega

/-- Step-counted descending-size comparator `b.size ≤ a.size` on `BlockItem P K` (`5` ops). -/
def blockSizeCmpM {P K : ℕ} (a b : BlockItem P K) : TimeM ℕ Bool := do
  let sa ← addM a.config.val 1
  let sb ← addM b.config.val 1
  let sizeA ← mulM sa a.mult
  let sizeB ← mulM sb b.mult
  leM sizeB sizeA

private theorem blockSizeCmpM_ret {P K : ℕ} (a b : BlockItem P K) :
    (blockSizeCmpM a b).ret = decide (b.size ≤ a.size) := by
  dsimp only [blockSizeCmpM]
  simp only [TimeM.ret_bind, addM_ret, mulM_ret, leM_ret]
  rfl

private theorem blockSizeCmpM_time {P K : ℕ} (a b : BlockItem P K) :
    (blockSizeCmpM a b).time = 5 := by
  dsimp only [blockSizeCmpM]
  simp only [TimeM.time_bind]
  have ha : ∀ x y, (addM x y).time = 1 := fun _ _ ↦ rfl
  have hm : ∀ x y, (mulM x y).time = 1 := fun _ _ ↦ rfl
  have hl : ∀ x y, (leM x y).time = 1 := fun _ _ ↦ rfl
  rw [ha, ha, hm, hm, hl]

private theorem orderedInsertM_time_spec {α : Type} (rM : α → α → TimeM ℕ Bool)
    (r : α → α → Prop) [DecidableRel r]
    (hret : ∀ a b, (rM a b).ret = decide (r a b))
    (htime : ∀ a b, (rM a b).time ≤ 5) (a : α) (xs : List α) :
    (List.orderedInsertM rM a xs).ret = List.orderedInsert r a xs ∧
    (List.orderedInsertM rM a xs).time ≤ 5 * (xs.length + 1) := by
  induction xs with
  | nil =>
    simp [List.orderedInsertM_nil, TimeM.ret_pure, TimeM.time_pure]
  | cons b l ih =>
    rw [List.orderedInsertM_cons, List.orderedInsert_cons]
    simp only [TimeM.ret_bind, TimeM.time_bind, hret]
    by_cases h : r a b
    · simp only [h, decide_true, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨trivial, (htime a b).trans (by omega)⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        TimeM.time_bind, TimeM.time_pure, add_zero, ih.1]
      exact ⟨trivial, by have := htime a b; have := ih.2; simp only [List.length_cons]; omega⟩

private theorem insertionSortM_time_spec {α : Type} (rM : α → α → TimeM ℕ Bool)
    (r : α → α → Prop) [DecidableRel r]
    (hret : ∀ a b, (rM a b).ret = decide (r a b))
    (htime : ∀ a b, (rM a b).time ≤ 5) (xs : List α) :
    (List.insertionSortM rM xs).ret = List.insertionSort r xs ∧
    (List.insertionSortM rM xs).time ≤ 5 * xs.length * (xs.length + 1) := by
  induction xs with
  | nil =>
    simp [List.insertionSortM_nil, TimeM.ret_pure, TimeM.time_pure]
  | cons b l ih =>
    rw [List.insertionSortM_cons, List.insertionSort_cons]
    simp only [TimeM.ret_bind, TimeM.time_bind, ih.1]
    have hins := orderedInsertM_time_spec rM r hret htime b (List.insertionSort r l)
    have hlen : (List.insertionSort r l).length = l.length := List.length_insertionSort r l
    refine ⟨hins.1, ?_⟩
    calc (List.insertionSortM rM l).time +
          (List.orderedInsertM rM b (List.insertionSort r l)).time
        ≤ 5 * l.length * (l.length + 1) + 5 * (l.length + 1) := by
          have := hins.2; rw [hlen] at this; exact Nat.add_le_add ih.2 this
      _ = 5 * (l.length + 1) * (l.length + 1) := by ring
      _ ≤ 5 * (l.length + 1) * (l.length + 2) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Step-counted descending-size sorting of `BlockItem`s using `Cslib`'s `List.insertionSortM`
(`O(N²)`). -/
def sortBlockItemsM {P K : ℕ} (items : List (BlockItem P K)) :
    TimeM ℕ (List (BlockItem P K)) :=
  List.insertionSortM blockSizeCmpM items

private theorem sortBlockItemsM_spec {P K : ℕ} (items : List (BlockItem P K)) :
    (sortBlockItemsM items).ret.Perm items ∧
    ((sortBlockItemsM items).ret.Pairwise fun a b : BlockItem P K ↦ b.size ≤ a.size) ∧
    (sortBlockItemsM items).time ≤ 5 * items.length * (items.length + 1) := by
  let r : BlockItem P K → BlockItem P K → Prop := fun a b ↦ b.size ≤ a.size
  have hspec := insertionSortM_time_spec (rM := blockSizeCmpM (P := P) (K := K)) r
    blockSizeCmpM_ret (fun a b ↦ (blockSizeCmpM_time a b).le) items
  dsimp only [sortBlockItemsM]
  rw [hspec.1]
  exact ⟨List.perm_insertionSort r items,
    @List.pairwise_insertionSort _ r _ ⟨fun a b ↦ Nat.le_total b.size a.size⟩
      ⟨fun _ _ _ h1 h2 ↦ h2.trans h1⟩ items,
    hspec.2⟩

/-- Single period-scan step for `findMinLoadM`. -/
def findMinLoadStepM (loads : Array ℕ) (t : ℕ) (acc : ℕ × ℕ) : TimeM ℕ (ℕ × ℕ) := do
  let v ← arrGetM loads t
  if t = 0 then pure (0, v)
  else
    let better ← ltM v acc.2
    pure (if better then (t, v) else acc)

/-- Find a minimum-load period in `Fin T` by scanning `loads` (`O(T)`). -/
def findMinLoadM (T : ℕ) (hT : 0 < T) (loads : Array ℕ) : TimeM ℕ (Fin T) := do
  let res ← forNatM T (0, 0) (findMinLoadStepM loads)
  pure (if h : res.1 < T then ⟨res.1, h⟩ else ⟨0, hT⟩)

private theorem findMinLoadM_spec (T : ℕ) (hT : 0 < T) (loads : Array ℕ) :
    (∀ t : Fin T, (arrGetM loads (findMinLoadM T hT loads).ret.val).ret ≤
      (arrGetM loads t.val).ret) ∧
    (findMinLoadM T hT loads).time ≤ 1 + 3 * T := by
  dsimp only [findMinLoadM]
  have hInv := forNatM_ret_spec T (0, 0) (findMinLoadStepM loads)
    (fun m acc ↦
      (m = 0 → acc = (0, 0)) ∧
      (0 < m → acc.1 < m ∧ acc.1 < T ∧ acc.2 = (arrGetM loads acc.1).ret ∧
        ∀ t < m, acc.2 ≤ (arrGetM loads t).ret))
    ⟨fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun t ht acc ⟨_, hpos⟩ ↦ by
      dsimp only [findMinLoadStepM]
      simp only [TimeM.ret_bind]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte, TimeM.ret_pure]
        refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero 0), fun _ ↦ ⟨Nat.one_pos, ht, trivial, ?_⟩⟩
        intro t' ht'
        have : t' = 0 := Nat.lt_one_iff.mp ht'
        subst this; exact le_rfl
      · simp only [ht0, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, ltM_ret]
        obtain ⟨hacclt, haccT, haccEq, haccMin⟩ := hpos (Nat.pos_of_ne_zero ht0)
        refine ⟨fun h ↦ absurd h (Nat.succ_ne_zero _), fun _ ↦ ?_⟩
        by_cases hlt : (arrGetM loads t).ret < acc.2
        · simp only [hlt, decide_true, ↓reduceIte]
          refine ⟨Nat.lt_succ_self t, ht, trivial, fun t' ht' ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | rfl
          · exact hlt.le.trans (haccMin t' hlt')
          · exact le_rfl
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Nat.lt_succ_of_lt hacclt, haccT, haccEq, fun t' ht' ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | rfl
          · exact haccMin t' hlt'
          · exact not_lt.mp hlt
  obtain ⟨_, hresT, hresEq, hresMin⟩ := hInv.2 hT
  have htime := forNatM_time_le_const T (0, 0) (findMinLoadStepM loads) 2 fun t _ acc ↦ by
    dsimp only [findMinLoadStepM]
    simp only [TimeM.time_bind]
    have hg : (arrGetM loads t).time = 1 := rfl
    have hl : ∀ a b, (ltM a b).time = 1 := fun _ _ ↦ rfl
    split_ifs <;> simp [TimeM.time_pure, hg, hl]
  refine ⟨?_, htime.trans_eq (by ring)⟩
  · intro t
    simp only [TimeM.ret_bind, TimeM.ret_pure, hresT, ↓reduceDIte]
    rw [← hresEq]
    exact hresMin t.val t.isLt

/-- Reverse a list in `TimeM ℕ`. -/
def reverseListM {α : Type*} (l : List α) : TimeM ℕ (List α) :=
  foldlTimeM l [] fun acc x ↦ do
    TimeM.tick 1
    pure (x :: acc)

private theorem reverseListM_spec {α : Type*} (l : List α) :
    (reverseListM l).ret = l.reverse ∧ (reverseListM l).time ≤ 1 + 2 * l.length := by
  dsimp only [reverseListM]
  have h := foldlTimeM_spec l [] (fun acc x ↦ do TimeM.tick 1; pure (x :: acc))
    (fun pref acc ↦ acc = pref.reverse) (fun _ ↦ 1) rfl
    fun pref a s hs ↦ by
      refine ⟨by simp [hs], ?_⟩
      simp [TimeM.time_tick]
  refine ⟨h.1, h.2.trans_eq ?_⟩
  simp [mul_comm]

/-- Zip two lists in `TimeM ℕ`. -/
def zipTimeM {α β : Type*} : List α → List β → TimeM ℕ (List (α × β))
  | [], _ => ⟨[], 1⟩
  | _, [] => ⟨[], 1⟩
  | a :: as, b :: bs => do
    let tail ← zipTimeM as bs
    TimeM.tick 1
    pure ((a, b) :: tail)

private theorem zipTimeM_spec {α β : Type*} (xs : List α) (ys : List β) :
    (zipTimeM xs ys).ret = xs.zip ys ∧ (zipTimeM xs ys).time ≤ 1 + 2 * xs.length := by
  induction xs generalizing ys with
  | nil => simp [zipTimeM]
  | cons a as ih =>
    cases ys with
    | nil => simp [zipTimeM]
    | cons b bs =>
      have hdef : zipTimeM (a :: as) (b :: bs) = (do
          let tail ← zipTimeM as bs
          TimeM.tick 1
          pure ((a, b) :: tail)) := rfl
      obtain ⟨hret, htm⟩ := ih bs
      rw [hdef]
      simp [hret]
      omega

private def listScheduleStepM (inst : MultiBotInstance)
    (st : Array ℕ × List (Fin inst.T)) (b : BlockItem inst.P inst.K) :
    TimeM ℕ (Array ℕ × List (Fin inst.T)) := do
  let tMin ← findMinLoadM inst.T inst.hT st.1
  let s1 ← addM b.config.val 1
  let sz ← mulM s1 b.mult
  let cur ← arrGetM st.1 tMin.val
  let nxt ← addM cur sz
  let loads' ← arrSetM st.1 tMin.val nxt
  pure (loads', tMin :: st.2)

/-- Step-counted greedy list scheduling of `items` on `inst.T` periods (`O(T + |items| · T)`),
returning the period-load array and the list of period assignments. -/
def listScheduleBlockItemsM (inst : MultiBotInstance) (items : List (BlockItem inst.P inst.K)) :
    TimeM ℕ (Array ℕ × List (Fin inst.T)) := do
  let loads0 ← mkArrayM inst.T 0
  let st ← foldlTimeM items (loads0, ([] : List (Fin inst.T))) (listScheduleStepM inst)
  let assign ← reverseListM st.2
  pure (st.1, assign)

private theorem listScheduleBlockItemsM_spec (inst : MultiBotInstance)
    (items : List (BlockItem inst.P inst.K)) :
    let res := (listScheduleBlockItemsM inst items).ret
    let σ : Fin items.length → Fin inst.T := fun i ↦ res.2[i.val]?.getD ⟨0, inst.hT⟩
    res.1.size = inst.T ∧
    res.2.length = items.length ∧
    Cslib.Algorithms.Lean.Scheduling.IsListSchedule
      (fun i : Fin items.length ↦ items[i].size) σ ∧
    (∀ t : Fin inst.T, (arrGetM res.1 t.val).ret =
      Cslib.Algorithms.Lean.Scheduling.load
        (fun i : Fin items.length ↦ items[i].size) σ t) ∧
    (listScheduleBlockItemsM inst items).time ≤
      inst.T + 3 + items.length * (10 + 3 * inst.T) := by
  dsimp only [listScheduleBlockItemsM]
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hFold := foldlTimeM_spec items ((mkArrayM inst.T 0).ret, ([] : List (Fin inst.T)))
    (listScheduleStepM inst)
    (fun pref st ↦
      st.1.size = inst.T ∧
      st.2.length = pref.length ∧
      (∀ t : Fin inst.T, (arrGetM st.1 t.val).ret =
        ∑ j : Fin pref.length,
          if st.2.reverse[j.val]?.getD ⟨0, inst.hT⟩ = t then pref[j].size else 0) ∧
      Cslib.Algorithms.Lean.Scheduling.IsListSchedule
        (fun j : Fin pref.length ↦ pref[j].size)
        (fun j : Fin pref.length ↦ st.2.reverse[j.val]?.getD ⟨0, inst.hT⟩))
    (fun _ ↦ 6 + 3 * inst.T)
    ⟨mkArrayM_size _ _, rfl,
      fun t ↦ by
        rw [arrGetM_ret _ (by simp [mkArrayM_size, t.isLt]),
          mkArrayM_get inst.T 0 t.isLt]
        simp,
      (Cslib.Algorithms.Lean.Scheduling.isListSchedule_iff _ _).mpr fun j ↦ Fin.elim0 j⟩
    fun pref b (loads, revA) ⟨hsz, hlen, hloads, hls⟩ ↦ by
      dsimp only at hsz hlen hloads hls
      have hmin := findMinLoadM_spec inst.T inst.hT loads
      let tMin := (findMinLoadM inst.T inst.hT loads).ret
      have hszb : (b.config.val + 1) * b.mult = b.size := rfl
      have hret : (listScheduleStepM inst (loads, revA) b).ret =
          ((arrSetM loads tMin.val ((arrGetM loads tMin.val).ret + b.size)).ret,
            tMin :: revA) := by
        dsimp only [listScheduleStepM]
        simp only [TimeM.ret_bind, TimeM.ret_pure, addM_ret, mulM_ret, hszb]
        rfl
      have hsz' : (arrSetM loads tMin.val ((arrGetM loads tMin.val).ret + b.size)).ret.size =
          inst.T := (arrSetM_size _ _ _).trans hsz
      have hrev_app : (tMin :: revA).reverse = revA.reverse ++ [tMin] := by simp
      have hrev_len' : revA.reverse.length = pref.length := by simp [hlen]
      have hget_lt : ∀ j (hj : j < pref.length),
          (revA.reverse ++ [tMin])[j]?.getD ⟨0, inst.hT⟩ =
            revA.reverse[j]?.getD ⟨0, inst.hT⟩ := by
        intro j hj
        rw [List.getElem?_append_left (by omega)]
      have hget_last :
          (revA.reverse ++ [tMin])[pref.length]?.getD ⟨0, inst.hT⟩ = tMin := by
        rw [List.getElem?_append_right hrev_len'.le]
        simp [hrev_len']
      refine ⟨?_, ?_⟩
      · rw [hret]
        refine ⟨hsz', by simp [hlen], fun t ↦ ?_,
            (Cslib.Algorithms.Lean.Scheduling.isListSchedule_iff _ _).mpr fun j i ↦ ?_⟩
        · rw [arrGetM_ret _ (hsz'.symm ▸ t.isLt)]
          have hsum_split :
              (∑ j : Fin (pref ++ [b]).length,
                if (tMin :: revA).reverse[j.val]?.getD ⟨0, inst.hT⟩ = t
                then (pref ++ [b])[j].size else 0) =
              (∑ j : Fin pref.length,
                if revA.reverse[j.val]?.getD ⟨0, inst.hT⟩ = t
                then pref[j].size else 0) +
                (if tMin = t then b.size else 0) := by
            have hlen1 : pref.length + 1 = (pref ++ [b]).length := by simp
            rw [← (finCongr hlen1).sum_comp, Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [hrev_app, hget_lt j.val j.isLt, List.getElem_append_left j.isLt]
            · simp [hrev_app, hget_last]
          rw [hsum_split]
          by_cases ht : tMin = t
          · subst ht
            rw [arrSetM_get_eq loads (hsz.symm ▸ tMin.isLt), hloads tMin]
            simp
          · have hne : tMin.val ≠ t.val := fun h ↦ ht (Fin.ext h)
            rw [arrSetM_get_ne loads (hsz.symm ▸ t.isLt) hne,
              ← arrGetM_ret loads (hsz.symm ▸ t.isLt), hloads t]
            simp [ht]
        · have hpref_eq : ∀ k : Fin inst.T,
              Cslib.Algorithms.Lean.Scheduling.prefixLoad
                (fun x : Fin (pref ++ [b]).length ↦ (pref ++ [b])[x].size)
                (fun x : Fin (pref ++ [b]).length ↦
                  (tMin :: revA).reverse[x.val]?.getD ⟨0, inst.hT⟩) j.val k =
              if hj : j.val < pref.length then
                Cslib.Algorithms.Lean.Scheduling.prefixLoad
                  (fun x : Fin pref.length ↦ pref[x].size)
                  (fun x : Fin pref.length ↦ revA.reverse[x.val]?.getD ⟨0, inst.hT⟩)
                  j.val k
              else
                ∑ x : Fin pref.length,
                  if revA.reverse[x.val]?.getD ⟨0, inst.hT⟩ = k then pref[x].size else 0 := by
            intro k
            simp only [Cslib.Algorithms.Lean.Scheduling.prefixLoad_def]
            by_cases hj : j.val < pref.length
            · simp only [hj, ↓reduceDIte]
              refine Finset.sum_bij (fun x hx ↦ ⟨x.val, by
                  have := (Finset.mem_filter.mp hx).2.1; omega⟩)
                (fun x hx ↦ by
                  have := Finset.mem_filter.mp hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨this.2.1, by simpa [hget_lt x.val (by omega)] using this.2.2⟩)
                (fun x₁ _ x₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun x hx ↦ by
                  have hx' := Finset.mem_filter.mp hx
                  refine ⟨⟨x.val, Nat.lt_trans x.isLt (by simp)⟩, ?_, Fin.ext rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hx'.2.1, by simpa [hrev_app, hget_lt x.val x.isLt] using hx'.2.2⟩)
                (fun x hx ↦ by
                  have hx' := (Finset.mem_filter.mp hx).2.1
                  simp [List.getElem_append_left (by omega : x.val < pref.length)])
            · simp only [hj, ↓reduceDIte]
              have hj_eq : j.val = pref.length := by
                have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun x hx ↦ ⟨x.val, by
                  have := (Finset.mem_filter.mp hx).2.1; omega⟩)
                (fun x hx ↦ by
                  have := Finset.mem_filter.mp hx
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [hget_lt x.val (by omega)] using this.2.2)
                (fun x₁ _ x₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                (fun x hx ↦ by
                  have hx' := Finset.mem_filter.mp hx
                  refine ⟨⟨x.val, Nat.lt_trans x.isLt (by simp)⟩, ?_, Fin.ext rfl⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨by omega, by simpa [hget_lt x.val x.isLt] using hx'.2⟩)
                (fun x hx ↦ by
                  have hx' := (Finset.mem_filter.mp hx).2.1
                  simp [List.getElem_append_left (by omega : x.val < pref.length)])
          by_cases hj : j.val < pref.length
          · rw [hpref_eq _, hpref_eq _]
            simp only [hj, ↓reduceDIte, hrev_app, hget_lt j.val hj]
            exact hls.prefixLoad_le ⟨j.val, hj⟩ i
          · have hj_eq : j.val = pref.length := by
              have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
            rw [hpref_eq _, hpref_eq _]
            simp only [hj, ↓reduceDIte]
            have hj_asg :
                (tMin :: revA).reverse[j.val]?.getD ⟨0, inst.hT⟩ = tMin := by
              simp only [hj_eq, hrev_app]; exact hget_last
            rw [hj_asg, ← hloads tMin, ← hloads i]
            exact hmin.1 i
      · dsimp only [listScheduleStepM]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have ha : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
        have hm : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
        have hg : ∀ a x, (arrGetM (α := ℕ) a x).time = 1 := fun _ _ ↦ rfl
        have hs : ∀ (a : Array ℕ) x v, (arrSetM a x v).time = 1 := fun _ _ _ ↦ rfl
        rw [ha, hm, hg, ha, hs]
        have := hmin.2
        omega
  obtain ⟨hsz, hlen, hloads, hls⟩ := hFold.1
  let st := foldlTimeM items ((mkArrayM inst.T 0).ret, ([] : List (Fin inst.T)))
    (listScheduleStepM inst)
  have hrev := reverseListM_spec st.ret.2
  dsimp only [st] at hrev
  have hlen_rev : (reverseListM st.ret.2).ret.length = items.length := by
    dsimp only [st]; rw [hrev.1, List.length_reverse, hlen]
  refine ⟨hsz, hlen_rev, ?_, ?_, ?_⟩
  · simpa [hrev.1] using hls
  · intro t
    rw [hloads t, Cslib.Algorithms.Lean.Scheduling.load_def, Finset.sum_filter]
    congr 1; ext j
    simp [hrev.1]
  · have hmk : (mkArrayM inst.T 0).time = inst.T + 1 := rfl
    have hrev_tm : (reverseListM st.ret.2).time ≤ 1 + 2 * items.length := by
      have := hrev.2; rw [hlen] at this; exact this
    dsimp only [st] at hrev_tm
    have hfold_tm : st.time ≤ 1 + items.length * (7 + 3 * inst.T) := by
      have h2 := hFold.2
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
      have h67 : 6 + 3 * inst.T + 1 = 7 + 3 * inst.T := by omega
      rw [h67] at h2
      exact h2
    dsimp only [st] at hfold_tm
    have hsum_items : items.length * (7 + 3 * inst.T) + 2 * items.length ≤
        items.length * (10 + 3 * inst.T) := by
      have : items.length * (7 + 3 * inst.T) + 2 * items.length =
          items.length * (9 + 3 * inst.T) := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

private def buildScheduleStepM (inst : MultiBotInstance)
    (arr : Array ℕ) (bt : BlockItem inst.P inst.K × Fin inst.T) : TimeM ℕ (Array ℕ) := do
  let row ← mulM bt.1.config.val inst.K
  let idxPK ← addM row bt.1.job.val
  let idxBase ← mulM idxPK inst.T
  let idx ← addM idxBase bt.2.val
  let cur ← arrGetM arr idx
  let nxt ← addM cur bt.1.mult
  arrSetM arr idx nxt

/-- Reconstruct a `Multi_Bot` schedule from `items` and period assignments `assign` in
`O(P K T + |items|)` operations. -/
def buildScheduleM (inst : MultiBotInstance) (items : List (BlockItem inst.P inst.K))
    (assign : List (Fin inst.T)) : TimeM ℕ (Schedule inst.P inst.K inst.T) := do
  let pk ← mulM inst.P inst.K
  let pkT ← mulM pk inst.T
  let arr0 ← mkArrayM pkT 0
  let paired ← zipTimeM items assign
  let arrFin ← foldlTimeM paired arr0 (buildScheduleStepM inst)
  pure fun p k t ↦
    (arrGetM arrFin ((p.val * inst.K + k.val) * inst.T + t.val)).ret

private theorem flatIdx3_lt {P K T p k t : ℕ} (hp : p < P) (hk : k < K) (ht : t < T) :
    (p * K + k) * T + t < P * K * T := by
  have h1 : p * K + k < P * K := flatIdx_lt hp hk
  have h2 : (p * K + k) * T + t < (p * K + k) * T + T := Nat.add_lt_add_left ht _
  have h3 : (p * K + k) * T + T ≤ P * K * T := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right T h1
  omega

private theorem buildScheduleM_spec (inst : MultiBotInstance)
    (items : List (BlockItem inst.P inst.K)) (assign : List (Fin inst.T))
    (hlen : assign.length = items.length) :
    (buildScheduleM inst items assign).ret =
      scheduleOfBlockList inst items (fun i : Fin items.length ↦ assign[i.val]'(by omega)) ∧
    (buildScheduleM inst items assign).time ≤
      inst.P * inst.K * inst.T + 5 + 10 * items.length := by
  dsimp only [buildScheduleM]
  simp only [TimeM.ret_bind, TimeM.ret_pure, mulM_ret, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hzip := zipTimeM_spec items assign
  rw [hzip.1]
  let arr0 := (mkArrayM (inst.P * inst.K * inst.T) 0).ret
  have hFold := foldlTimeM_spec (items.zip assign) arr0 (buildScheduleStepM inst)
    (fun pref arr ↦
      arr.size = inst.P * inst.K * inst.T ∧
      ∀ (p : Fin inst.P) (k : Fin inst.K) (t : Fin inst.T),
        (arrGetM arr ((p.val * inst.K + k.val) * inst.T + t.val)).ret =
          ∑ j : Fin pref.length,
            if pref[j].2 = t ∧ pref[j].1.config = p ∧ pref[j].1.job = k then
              pref[j].1.mult
            else 0)
    (fun _ ↦ 7)
    ⟨mkArrayM_size _ _, fun p k t ↦ by
      rw [arrGetM_ret _ (by simp [arr0, mkArrayM_size, flatIdx3_lt p.isLt k.isLt t.isLt])]
      exact mkArrayM_get (inst.P * inst.K * inst.T) 0 (flatIdx3_lt p.isLt k.isLt t.isLt)⟩
    fun pref (b, t0) arr ⟨hsz, harr⟩ ↦ by
      have hidx0 : ((b.config.val * inst.K + b.job.val) * inst.T + t0.val) < arr.size :=
        hsz ▸ flatIdx3_lt b.config.isLt b.job.isLt t0.isLt
      have hret : (buildScheduleStepM inst arr (b, t0)).ret =
          (arrSetM arr ((b.config.val * inst.K + b.job.val) * inst.T + t0.val)
            ((arrGetM arr ((b.config.val * inst.K + b.job.val) * inst.T + t0.val)).ret +
              b.mult)).ret := by
        dsimp only [buildScheduleStepM]
        simp only [TimeM.ret_bind, mulM_ret, addM_ret]
      have hsz' : (buildScheduleStepM inst arr (b, t0)).ret.size = inst.P * inst.K * inst.T := by
        rw [hret]; exact (arrSetM_size _ _ _).trans hsz
      refine ⟨⟨hsz', fun p k t ↦ ?_⟩, ?_⟩
      · rw [hret, arrGetM_ret _ (((arrSetM_size _ _ _).trans hsz).symm ▸
          flatIdx3_lt p.isLt k.isLt t.isLt)]
        have hsum_split :
            (∑ j : Fin (pref ++ [(b, t0)]).length,
              if (pref ++ [(b, t0)])[j].2 = t ∧
                  (pref ++ [(b, t0)])[j].1.config = p ∧
                  (pref ++ [(b, t0)])[j].1.job = k then
                (pref ++ [(b, t0)])[j].1.mult else 0) =
            (∑ j : Fin pref.length,
              if pref[j].2 = t ∧ pref[j].1.config = p ∧ pref[j].1.job = k then
                pref[j].1.mult else 0) +
              if t0 = t ∧ b.config = p ∧ b.job = k then b.mult else 0 := by
          have hlen1 : pref.length + 1 = (pref ++ [(b, t0)]).length := by simp
          rw [← (finCongr hlen1).sum_comp, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [List.getElem_append_left j.isLt]
          · simp
        rw [hsum_split]
        by_cases hcond : t0 = t ∧ b.config = p ∧ b.job = k
        · obtain ⟨rfl, rfl, rfl⟩ := hcond
          rw [arrSetM_get_eq arr hidx0, harr b.config b.job t0]
          simp
        · have hne_idx :
              (b.config.val * inst.K + b.job.val) * inst.T + t0.val ≠
                (p.val * inst.K + k.val) * inst.T + t.val := by
            intro heq
            have hT : 0 < inst.T := inst.hT
            have hmodT : ((b.config.val * inst.K + b.job.val) * inst.T + t0.val) % inst.T =
                ((p.val * inst.K + k.val) * inst.T + t.val) % inst.T := congrArg (· % inst.T) heq
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt t0.isLt,
              Nat.mod_eq_of_lt t.isLt] at hmodT
            have hdivT : b.config.val * inst.K + b.job.val = p.val * inst.K + k.val := by
              have : (b.config.val * inst.K + b.job.val) * inst.T =
                  (p.val * inst.K + k.val) * inst.T := by omega
              exact Nat.eq_of_mul_eq_mul_right hT this
            have hmodK := congrArg (· % inst.K) hdivT
            simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.job.isLt,
              Nat.mod_eq_of_lt k.isLt] at hmodK
            have hdivK : b.config.val = p.val := by
              have : b.config.val * inst.K = p.val * inst.K := by omega
              exact Nat.eq_of_mul_eq_mul_right inst.hK this
            exact hcond ⟨Fin.ext hmodT, Fin.ext hdivK, Fin.ext hmodK⟩
          rw [arrSetM_get_ne arr (hsz ▸ flatIdx3_lt p.isLt k.isLt t.isLt) hne_idx,
            ← arrGetM_ret arr (hsz ▸ flatIdx3_lt p.isLt k.isLt t.isLt), harr p k t]
          simp [hcond]
      · dsimp only [buildScheduleStepM]
        simp only [TimeM.time_bind]
        have hm : ∀ a b, (mulM a b).time = 1 := fun _ _ ↦ rfl
        have ha : ∀ a b, (addM a b).time = 1 := fun _ _ ↦ rfl
        have hg : ∀ a i, (arrGetM (α := ℕ) a i).time = 1 := fun _ _ ↦ rfl
        have hs : ∀ (a : Array ℕ) i v, (arrSetM a i v).time = 1 := fun _ _ _ ↦ rfl
        rw [hm, ha, hm, ha, hg, ha, hs]
  refine ⟨?_, ?_⟩
  · ext p k t
    rw [hFold.1.2 p k t]
    change _ = ∑ i : Fin items.length with
      (assign[i.val]'(by omega)) = t ∧ items[i].config = p ∧ items[i].job = k, items[i].mult
    have hzip_len : (items.zip assign).length = items.length := by
      simp [List.length_zip, hlen]
    rw [Finset.sum_filter]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, hzip_len ▸ j.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, hzip_len.symm ▸ i.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ ?_
    simp [List.getElem_zip]
  · have hm1 : (mulM inst.P inst.K).time = 1 := rfl
    have hm2 : (mulM (inst.P * inst.K) inst.T).time = 1 := rfl
    have hmk : (mkArrayM (inst.P * inst.K * inst.T) 0).time = inst.P * inst.K * inst.T + 1 := rfl
    have hfold_tm :
        (foldlTimeM (items.zip assign) (mkArrayM (inst.P * inst.K * inst.T) 0).ret
          (buildScheduleStepM inst)).time ≤ 1 + 8 * items.length := by
      change (foldlTimeM (items.zip assign) arr0 (buildScheduleStepM inst)).time ≤ _
      have := hFold.2
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, List.length_zip, hlen,
        min_self] at this
      exact this.trans_eq (by ring)
    rw [hm1, hm2, hmk]
    have := hzip.2
    omega

/-- Single period-scan step for `makespanOfLoadsM`. -/
def makespanOfLoadsStepM (loads : Array ℕ) (t best : ℕ) : TimeM ℕ ℕ := do
  let v ← arrGetM loads t
  let better ← ltM best v
  pure (if better then v else best)

/-- Compute makespan as the maximum of `loads` over `0 .. T - 1` (`O(T)`). -/
def makespanOfLoadsM (T : ℕ) (loads : Array ℕ) : TimeM ℕ ℕ :=
  forNatM T 0 (makespanOfLoadsStepM loads)

private theorem makespanOfLoadsM_spec (inst : MultiBotInstance) (loads : Array ℕ)
    (sched : Schedule inst.P inst.K inst.T)
    (hloads : ∀ t : Fin inst.T, (arrGetM loads t.val).ret = periodLoad sched t) :
    (makespanOfLoadsM inst.T loads).ret = scheduleMakespan sched ∧
    (makespanOfLoadsM inst.T loads).time ≤ 1 + 3 * inst.T := by
  dsimp only [makespanOfLoadsM]
  have hInv := forNatM_ret_spec inst.T 0 (makespanOfLoadsStepM loads)
    (fun m best ↦
      (∀ t : Fin inst.T, t.val < m → (arrGetM loads t.val).ret ≤ best) ∧
      (m = 0 → best = 0) ∧
      (0 < m → ∃ t : Fin inst.T, t.val < m ∧ best = (arrGetM loads t.val).ret))
    ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    fun t ht best ⟨hle, hz, hpos⟩ ↦ by
      dsimp only [makespanOfLoadsStepM]
      simp only [TimeM.ret_bind, TimeM.ret_pure, ltM_ret]
      by_cases ht0 : t = 0
      · subst ht0
        have hb0 : best = 0 := hz rfl
        subst hb0
        by_cases hv : 0 < (arrGetM loads 0).ret
        · simp only [hv, decide_true, ↓reduceIte]
          refine ⟨fun t' ht' ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero _),
            fun _ ↦ ⟨⟨0, ht⟩, Nat.one_pos, rfl⟩⟩
          have ht0' : t' = ⟨0, ht⟩ := Fin.ext (Nat.lt_one_iff.mp ht')
          subst ht0'; exact le_rfl
        · have hv0 : (arrGetM loads 0).ret = 0 := Nat.eq_zero_of_not_pos hv
          simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun t' ht' ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero _),
            fun _ ↦ ⟨⟨0, ht⟩, Nat.one_pos, hv0.symm⟩⟩
          simp [Nat.lt_one_iff.mp ht', hv0]
      · by_cases hlt : best < (arrGetM loads t).ret
        · simp only [hlt, decide_true, ↓reduceIte]
          refine ⟨fun t' ht' ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero _),
            fun _ ↦ ⟨⟨t, ht⟩, Nat.lt_succ_self t, rfl⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | heq
          · exact (hle t' hlt').trans hlt.le
          · have : t' = ⟨t, ht⟩ := Fin.ext heq; subst this; exact le_rfl
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨t0, ht0_lt, ht0_eq⟩ := hpos (Nat.pos_of_ne_zero ht0)
          refine ⟨fun t' ht' ↦ ?_, fun h ↦ absurd h (Nat.succ_ne_zero _),
            fun _ ↦ ⟨t0, Nat.lt_succ_of_lt ht0_lt, ht0_eq⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt' | heq
          · exact hle t' hlt'
          · have : t' = ⟨t, ht⟩ := Fin.ext heq; subst this; exact not_lt.mp hlt
  have htime := forNatM_time_le_const inst.T 0 (makespanOfLoadsStepM loads) 2 fun t _ best ↦ by
    dsimp only [makespanOfLoadsStepM]
    simp only [TimeM.time_bind]
    have hg : (arrGetM loads t).time = 1 := rfl
    have hl : (ltM best (arrGetM loads t).ret).time = 1 := rfl
    simp [TimeM.time_pure, hg, hl]
  refine ⟨?_, htime.trans_eq (by ring)⟩
  obtain ⟨tMax, _, htMax_eq⟩ := hInv.2.2 inst.hT
  refine le_antisymm ?_ ?_
  · rw [htMax_eq, hloads tMax]
    exact periodLoad_le_scheduleMakespan sched tMax
  · obtain ⟨t, ht⟩ := exists_periodLoad_eq_scheduleMakespan inst.hT sched
    rw [← ht, ← hloads t]
    exact hInv.1 t t.isLt

/-- Executable `TimeM ℕ` implementation of Steps 2 & 3 on a packing `π`: constructs `I(π)`,
sorts by descending size with `List.insertionSortM`, applies greedy list scheduling on `T`
periods, reconstructs the `Multi_Bot` schedule, and computes its makespan (`O(K² P² T²)`). -/
def lptScheduleOfPackingM (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    TimeM ℕ (Schedule inst.P inst.K inst.T × ℕ) := do
  let items ← polyIMSItemsM inst π
  let sorted ← sortBlockItemsM items
  let ls ← listScheduleBlockItemsM inst sorted
  let sched ← buildScheduleM inst sorted ls.2
  let mk ← makespanOfLoadsM inst.T ls.1
  pure (sched, mk)

/-- Correctness specification of `lptScheduleOfPackingM`: returns `(sched, scheduleMakespan sched)`
where `sched = scheduleOfBlockList inst items σ` for a descending-sorted permutation `items` of
`polyIMSItems inst π` and a list schedule `σ`. -/
theorem lptScheduleOfPackingM_spec (inst : MultiBotInstance) (π : Packing inst.P inst.K) :
    let res := (lptScheduleOfPackingM inst π).ret
    res.2 = scheduleMakespan res.1 ∧
    ∃ (items : List (BlockItem inst.P inst.K)) (σ : Fin items.length → Fin inst.T),
      items.Perm (polyIMSItems inst π) ∧
      (items.Pairwise fun a b ↦ b.size ≤ a.size) ∧
      Cslib.Algorithms.Lean.Scheduling.IsListSchedule
        (fun i : Fin items.length ↦ items[i].size) σ ∧
      res.1 = scheduleOfBlockList inst items σ := by
  dsimp only [lptScheduleOfPackingM]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hitems := polyIMSItemsM_perm inst π
  have hsort := sortBlockItemsM_spec (polyIMSItemsM inst π).ret
  set sorted := (sortBlockItemsM (polyIMSItemsM inst π).ret).ret
  have hls := listScheduleBlockItemsM_spec inst sorted
  set ls := (listScheduleBlockItemsM inst sorted).ret
  let σ : Fin sorted.length → Fin inst.T := fun i ↦ ls.2[i.val]?.getD ⟨0, inst.hT⟩
  have hσeq : (fun i : Fin sorted.length ↦ ls.2[i.val]'(hls.2.1.symm ▸ i.isLt)) = σ :=
    funext fun i ↦ by
      dsimp only [σ]
      rw [List.getElem?_eq_getElem (hls.2.1.symm ▸ i.isLt), Option.getD_some]
  have hbs := buildScheduleM_spec inst sorted ls.2 hls.2.1
  have hbs_eq : (buildScheduleM inst sorted ls.2).ret = scheduleOfBlockList inst sorted σ :=
    hbs.1.trans (congrArg (scheduleOfBlockList inst sorted) hσeq)
  have hloads_eq : ∀ t : Fin inst.T,
      (arrGetM ls.1 t.val).ret = periodLoad (buildScheduleM inst sorted ls.2).ret t := by
    intro t
    rw [hbs_eq, periodLoad_scheduleOfBlockList, hls.2.2.2.1 t]
  have hmk := makespanOfLoadsM_spec inst ls.1 (buildScheduleM inst sorted ls.2).ret hloads_eq
  refine ⟨hmk.1, sorted, σ, hsort.1.trans hitems, hsort.2.1, hls.2.2.1, hbs_eq⟩

/-- Polynomial step bound for `lptScheduleOfPackingM`:
`(lptScheduleOfPackingM inst π).time ≤ 520 · K² P² T²`. -/
theorem lptScheduleOfPackingM_time_le (inst : MultiBotInstance)
    (π : Packing inst.P inst.K) :
    (lptScheduleOfPackingM inst π).time ≤
      520 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by
  dsimp only [lptScheduleOfPackingM]
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have hitems := polyIMSItemsM_time_le inst π
  have hperm := polyIMSItemsM_perm inst π
  have hsort := sortBlockItemsM_spec (polyIMSItemsM inst π).ret
  set sorted := (sortBlockItemsM (polyIMSItemsM inst π).ret).ret
  have hls := listScheduleBlockItemsM_spec inst sorted
  set ls := (listScheduleBlockItemsM inst sorted).ret
  let σ : Fin sorted.length → Fin inst.T := fun i ↦ ls.2[i.val]?.getD ⟨0, inst.hT⟩
  have hσeq : (fun i : Fin sorted.length ↦ ls.2[i.val]'(hls.2.1.symm ▸ i.isLt)) = σ :=
    funext fun i ↦ by
      dsimp only [σ]
      rw [List.getElem?_eq_getElem (hls.2.1.symm ▸ i.isLt), Option.getD_some]
  have hbs := buildScheduleM_spec inst sorted ls.2 hls.2.1
  have hbs_eq : (buildScheduleM inst sorted ls.2).ret = scheduleOfBlockList inst sorted σ :=
    hbs.1.trans (congrArg (scheduleOfBlockList inst sorted) hσeq)
  have hloads_eq : ∀ t : Fin inst.T,
      (arrGetM ls.1 t.val).ret = periodLoad (buildScheduleM inst sorted ls.2).ret t := by
    intro t
    rw [hbs_eq, periodLoad_scheduleOfBlockList, hls.2.2.2.1 t]
  have hmk := makespanOfLoadsM_spec inst ls.1 (buildScheduleM inst sorted ls.2).ret hloads_eq
  have hN_eq : sorted.length = (polyIMSItems inst π).length :=
    (hsort.1.trans hperm).length_eq
  have hitems_len : (polyIMSItemsM inst π).ret.length = (polyIMSItems inst π).length :=
    hperm.length_eq
  have hN : (polyIMSItems inst π).length ≤ 7 * (inst.K * inst.P * inst.T) := by
    have h1 : 6 * inst.T + 1 ≤ 7 * inst.T := by have := inst.hT; omega
    calc (polyIMSItems inst π).length
        ≤ inst.P * inst.K * (6 * inst.T + 1) := polyIMS_card_le inst π
      _ ≤ inst.P * inst.K * (7 * inst.T) := Nat.mul_le_mul_left _ h1
      _ = 7 * (inst.K * inst.P * inst.T) := by ring
  have hK := inst.hK
  have hP := inst.hP
  have hT := inst.hT
  have h1le : 1 ≤ inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hK) (Nat.pow_pos hP)) (Nat.pow_pos hT)
  have hKPT_le : inst.K * inst.P * inst.T ≤ inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2 := by
    have hK2 : inst.K ≤ inst.K ^ 2 := by nlinarith
    have hP2 : inst.P ≤ inst.P ^ 2 := by nlinarith
    have hT2 : inst.T ≤ inst.T ^ 2 := by nlinarith
    exact Nat.mul_le_mul (Nat.mul_le_mul hK2 hP2) hT2
  have hT_le : inst.T ≤ inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2 := by
    calc inst.T ≤ inst.K * inst.P * inst.T := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hP)
      _ ≤ inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2 := hKPT_le
  have hsort_bd : 5 * (polyIMSItemsM inst π).ret.length *
      ((polyIMSItemsM inst π).ret.length + 1) ≤
      280 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by
    rw [hitems_len]
    have hN1 : (polyIMSItems inst π).length + 1 ≤ 8 * (inst.K * inst.P * inst.T) := by
      have : 1 ≤ inst.K * inst.P * inst.T := Nat.mul_pos (Nat.mul_pos hK hP) hT
      omega
    calc 5 * (polyIMSItems inst π).length * ((polyIMSItems inst π).length + 1)
        ≤ 5 * (7 * (inst.K * inst.P * inst.T)) * (8 * (inst.K * inst.P * inst.T)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 5 hN) hN1
      _ = 280 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by ring
  have hls_bd : inst.T + 3 + sorted.length * (10 + 3 * inst.T) ≤
      100 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by
    rw [hN_eq]
    have hKPT2 : inst.K * inst.P * inst.T ^ 2 ≤ inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2 := by
      have hK2 : inst.K ≤ inst.K ^ 2 := by nlinarith
      have hP2 : inst.P ≤ inst.P ^ 2 := by nlinarith
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hK2 hP2)
    have h10T : 10 + 3 * inst.T ≤ 13 * inst.T := by omega
    calc inst.T + 3 + (polyIMSItems inst π).length * (10 + 3 * inst.T)
        ≤ inst.T + 3 + 7 * (inst.K * inst.P * inst.T) * (13 * inst.T) :=
          Nat.add_le_add_left (Nat.mul_le_mul hN h10T) _
      _ = inst.T + 3 + 91 * (inst.K * inst.P * inst.T ^ 2) := by ring
      _ ≤ 100 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by omega
  have hbs_bd : inst.P * inst.K * inst.T + 5 + 10 * sorted.length ≤
      80 * (inst.K ^ 2 * inst.P ^ 2 * inst.T ^ 2) := by
    rw [hN_eq]
    have hPKT : inst.P * inst.K * inst.T = inst.K * inst.P * inst.T := by ring
    omega
  omega

end Papers.arxiv_2401_00419
