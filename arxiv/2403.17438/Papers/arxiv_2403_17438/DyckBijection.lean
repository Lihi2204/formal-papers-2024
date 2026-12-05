module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2403_17438.ParkingOutcome

/-!
# Classical Bijection Between Non-Decreasing Parking Functions and Dyck Paths

This module formalizes the classical Dyck-path bijection, Catalan enumeration, lattice-square
area identity, and worked `Fin 5` example from Section 1.1 of Selig and Zhu (`arXiv:2403.17438`).

Conventions: a Dyck path from `(0, 0)` to `(n, n)` with East steps `E = (1, 0)` and North steps
`N = (0, 1)` staying weakly below `y = x` corresponds to `DyckWord` of semilength `n` with
`DyckStep.U` representing `E` and `DyckStep.D` representing `N`.

## Main declarations

* **Dyck path bijection and Catalan enumeration**:
  `Papers.arxiv_2403_17438.dyckEStepHeight`, `Papers.arxiv_2403_17438.dyckEStepHeight_def`,
  `Papers.arxiv_2403_17438.dyckEStepHeight_le`, `Papers.arxiv_2403_17438.dyckEStepHeight_mono`,
  `Papers.arxiv_2403_17438.incPFEquivDyckWord`,
  `Papers.arxiv_2403_17438.incPFEquivDyckWord_toList`,
  `Papers.arxiv_2403_17438.dyckEStepHeight_incPFEquivDyckWord`,
  `Papers.arxiv_2403_17438.incPFEquivDyckWord_symm_apply`,
  `Papers.arxiv_2403_17438.card_nonDecreasingParkingFunction`.
* **Lattice-square area and total displacement**:
  `Papers.arxiv_2403_17438.dyckSquareArea`, `Papers.arxiv_2403_17438.dyckSquareArea_def`,
  `Papers.arxiv_2403_17438.dyckSquareArea_eq_sum`,
  `Papers.arxiv_2403_17438.totalDisplacement_eq_dyckSquareArea`.
* **Worked example on `Fin 5`**:
  `Papers.arxiv_2403_17438.example2Pref`, `Papers.arxiv_2403_17438.example2Pref_def`,
  `Papers.arxiv_2403_17438.isParkingFunction_example2Pref`,
  `Papers.arxiv_2403_17438.monotone_example2Pref`,
  `Papers.arxiv_2403_17438.example2IncPF`, `Papers.arxiv_2403_17438.example2IncPF_def`,
  `Papers.arxiv_2403_17438.carDisplacement_example2Pref_apply`,
  `Papers.arxiv_2403_17438.totalDisplacement_example2Pref`,
  `Papers.arxiv_2403_17438.incPFEquivDyckWord_example2IncPF_toList`,
  `Papers.arxiv_2403_17438.dyckSquareArea_example2IncPF`.

## Source correspondence

*  (lines 266–271): `dyckEStepHeight`, `incPFEquivDyckWord`,
  `card_nonDecreasingParkingFunction`, `dyckSquareArea`, `totalDisplacement_eq_dyckSquareArea`.
* , : `example2Pref`, `example2IncPF`,
  `carDisplacement_example2Pref_apply`, `totalDisplacement_example2Pref`,
  `incPFEquivDyckWord_example2IncPF_toList`, `dyckSquareArea_example2IncPF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17438

open Combinatorics Finset

/-! ### 1. East-Step Heights and Dyck Word Bijection -/

private theorem count_U_replicate_D (m : ℕ) : (List.replicate m DyckStep.D).count .U = 0 := by
  simp [List.count_replicate]

private def uStepDCountsAux : ℕ → List DyckStep → List ℕ
  | _, [] => []
  | acc, .U :: xs => acc :: uStepDCountsAux acc xs
  | acc, .D :: xs => uStepDCountsAux (acc + 1) xs

private theorem length_uStepDCountsAux (acc : ℕ) (L : List DyckStep) :
    (uStepDCountsAux acc L).length = L.count .U := by
  induction L generalizing acc with
  | nil => simp [uStepDCountsAux]
  | cons s xs ih =>
    cases s with
    | U => simp [uStepDCountsAux, ih acc]
    | D => simp [uStepDCountsAux, ih (acc + 1)]

private theorem uStepDCountsAux_append (acc : ℕ) (L₁ L₂ : List DyckStep) :
    uStepDCountsAux acc (L₁ ++ L₂) =
      uStepDCountsAux acc L₁ ++ uStepDCountsAux (acc + L₁.count .D) L₂ := by
  induction L₁ generalizing acc with
  | nil => simp [uStepDCountsAux]
  | cons s xs ih =>
    cases s with
    | U => simp [uStepDCountsAux, ih acc]
    | D =>
      simp only [List.cons_append, uStepDCountsAux, List.count_cons_self]
      rw [ih (acc + 1), show acc + 1 + xs.count .D = acc + (xs.count .D + 1) by omega]

private theorem uStepDCountsAux_replicate_D (acc k : ℕ) :
    uStepDCountsAux acc (List.replicate k .D) = [] := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => exact ih (acc + 1)

private theorem forall_mem_uStepDCountsAux_ge (acc : ℕ) (L : List DyckStep) :
    ∀ h ∈ uStepDCountsAux acc L, acc ≤ h := by
  induction L generalizing acc with
  | nil => simp [uStepDCountsAux]
  | cons s xs ih =>
    cases s with
    | U =>
      intro h hh
      rcases List.mem_cons.mp hh with rfl | hmem
      · exact le_rfl
      · exact ih acc h hmem
    | D =>
      intro h hh
      exact Nat.le_of_succ_le (ih (acc + 1) h hh)

private theorem pairwise_le_uStepDCountsAux (acc : ℕ) (L : List DyckStep) :
    (uStepDCountsAux acc L).Pairwise (· ≤ ·) := by
  induction L generalizing acc with
  | nil => exact List.Pairwise.nil
  | cons s xs ih =>
    cases s with
    | U => exact List.Pairwise.cons (forall_mem_uStepDCountsAux_ge acc xs) (ih acc)
    | D => exact ih (acc + 1)

private theorem exists_take_of_lt_length_uStepDCountsAux (acc : ℕ) (L : List DyckStep) {j : ℕ}
    (hj : j < (uStepDCountsAux acc L).length) :
    ∃ k : ℕ, ∃ _ : k < L.length, L[k] = .U ∧ (L.take k).count .U = j ∧
      (uStepDCountsAux acc L)[j] = acc + (L.take k).count .D := by
  induction L generalizing acc j with
  | nil => simp [uStepDCountsAux] at hj
  | cons s xs ih =>
    cases s with
    | U =>
      cases j with
      | zero => exact ⟨0, Nat.zero_lt_succ _, rfl, rfl, by simp [uStepDCountsAux]⟩
      | succ j' =>
        have hj' : j' < (uStepDCountsAux acc xs).length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨k', hk', hUk', hcU, hcD⟩ := ih acc hj'
        refine ⟨k' + 1, Nat.succ_lt_succ hk', hUk', ?_, ?_⟩
        · simp [List.take_succ_cons, hcU]
        · simpa [uStepDCountsAux, List.take_succ_cons] using hcD
    | D =>
      obtain ⟨k', hk', hUk', hcU, hcD⟩ := ih (acc + 1) hj
      refine ⟨k' + 1, Nat.succ_lt_succ hk', hUk', ?_, ?_⟩
      · simp [List.take_succ_cons, hcU]
      · simp only [uStepDCountsAux, List.take_succ_cons, List.count_cons_self] at hcD ⊢
        omega

private def buildDyckAux (cur M : ℕ) : List ℕ → List DyckStep
  | [] => List.replicate (M - cur) .D
  | h :: hs => List.replicate (h - cur) .D ++ (.U :: buildDyckAux h M hs)

private theorem buildDyckAux_succ {acc M : ℕ} {hs : List ℕ} (hhs : ∀ h ∈ hs, acc + 1 ≤ h)
    (hM : acc + 1 ≤ M) :
    buildDyckAux acc M hs = .D :: buildDyckAux (acc + 1) M hs := by
  cases hs with
  | nil =>
    simp only [buildDyckAux]
    rw [show M - acc = (M - (acc + 1)) + 1 by omega, List.replicate_succ]
  | cons h hs' =>
    have hh : acc + 1 ≤ h := hhs h List.mem_cons_self
    simp only [buildDyckAux]
    rw [show h - acc = (h - (acc + 1)) + 1 by omega, List.replicate_succ, List.cons_append]

private theorem buildDyckAux_uStepDCountsAux (acc : ℕ) (L : List DyckStep) :
    buildDyckAux acc (acc + L.count .D) (uStepDCountsAux acc L) = L := by
  induction L generalizing acc with
  | nil => simp [uStepDCountsAux, buildDyckAux]
  | cons s xs ih =>
    cases s with
    | U => simp [uStepDCountsAux, buildDyckAux, ih acc]
    | D =>
      simp only [uStepDCountsAux, List.count_cons_self]
      rw [show acc + (xs.count .D + 1) = (acc + 1) + xs.count .D by omega,
        buildDyckAux_succ (forall_mem_uStepDCountsAux_ge (acc + 1) xs) (by omega), ih (acc + 1)]

private theorem uStepDCountsAux_buildDyckAux (cur M : ℕ) (hs : List ℕ)
    (hchain : List.IsChain (· ≤ ·) (cur :: hs)) :
    uStepDCountsAux cur (buildDyckAux cur M hs) = hs := by
  induction hs generalizing cur with
  | nil => exact uStepDCountsAux_replicate_D cur (M - cur)
  | cons h hs' ih =>
    have hle : cur ≤ h := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· ≤ ·) (h :: hs') := (List.isChain_cons_cons.mp hchain).2
    simp only [buildDyckAux]
    rw [uStepDCountsAux_append, uStepDCountsAux_replicate_D, List.nil_append,
      List.count_replicate_self, Nat.add_sub_of_le hle, uStepDCountsAux, ih h hchain']

private theorem count_U_buildDyckAux (cur M : ℕ) (hs : List ℕ) :
    (buildDyckAux cur M hs).count .U = hs.length := by
  induction hs generalizing cur with
  | nil => simp [buildDyckAux, count_U_replicate_D]
  | cons h hs' ih => simp [buildDyckAux, count_U_replicate_D, ih h]

private theorem count_D_buildDyckAux (cur M : ℕ) (hs : List ℕ)
    (hchain : List.IsChain (· ≤ ·) (cur :: hs)) (hM : cur ≤ M) (hleM : ∀ x ∈ hs, x ≤ M) :
    (buildDyckAux cur M hs).count .D = M - cur := by
  induction hs generalizing cur with
  | nil => simp [buildDyckAux]
  | cons h hs' ih =>
    have hle : cur ≤ h := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· ≤ ·) (h :: hs') := (List.isChain_cons_cons.mp hchain).2
    have hhM : h ≤ M := hleM h List.mem_cons_self
    have hleM' : ∀ x ∈ hs', x ≤ M := fun x hx ↦ hleM x (List.mem_cons_of_mem h hx)
    simp only [buildDyckAux, List.count_append, List.count_replicate_self]
    have hc : (DyckStep.U :: buildDyckAux h M hs').count .D = (buildDyckAux h M hs').count .D :=
      List.count_cons_of_ne (by decide)
    rw [hc, ih h hchain' hhM hleM']
    omega

private theorem count_D_take_le_count_U_buildDyckAux (uAcc dAcc M : ℕ) (hs : List ℕ)
    (hchain : List.IsChain (· ≤ ·) (dAcc :: hs)) (hdM : dAcc ≤ M)
    (hleM : ∀ x ∈ hs, x ≤ M) (hMu : M ≤ uAcc + hs.length)
    (hbound : ∀ j (hj : j < hs.length), hs[j] ≤ uAcc + j) (k : ℕ) :
    dAcc + ((buildDyckAux dAcc M hs).take k).count .D ≤
      uAcc + ((buildDyckAux dAcc M hs).take k).count .U := by
  induction hs generalizing uAcc dAcc k with
  | nil =>
    rw [buildDyckAux, List.take_replicate, List.count_replicate_self, count_U_replicate_D]
    simp only [List.length_nil] at hMu
    omega
  | cons h hs' ih =>
    have hd_le_h : dAcc ≤ h := (List.isChain_cons_cons.mp hchain).1
    have hchain' : List.IsChain (· ≤ ·) (h :: hs') := (List.isChain_cons_cons.mp hchain).2
    have hhM : h ≤ M := hleM h List.mem_cons_self
    have hleM' : ∀ x ∈ hs', x ≤ M := fun x hx ↦ hleM x (List.mem_cons_of_mem h hx)
    have hh_le_u : h ≤ uAcc := by simpa using hbound 0 (Nat.zero_lt_succ _)
    rw [buildDyckAux]
    by_cases hk : k ≤ h - dAcc
    · have hlen : k ≤ (List.replicate (h - dAcc) DyckStep.D).length := by simpa using hk
      rw [List.take_append_of_le_length hlen, List.take_replicate, min_eq_left hk,
        List.count_replicate_self, count_U_replicate_D]
      omega
    · push Not at hk
      set k' := k - (h - dAcc) - 1
      have hkeq : k = (h - dAcc) + (k' + 1) := by omega
      have htake1 : (List.replicate (h - dAcc) DyckStep.D).take ((h - dAcc) + (k' + 1)) =
          List.replicate (h - dAcc) DyckStep.D :=
        List.take_of_length_le (by simp)
      rw [hkeq, List.take_append, htake1, List.length_replicate, Nat.add_sub_cancel_left,
        List.take_succ_cons, List.count_append, List.count_append, List.count_replicate_self,
        count_U_replicate_D, List.count_cons_self, List.count_cons_of_ne (by decide)]
      have hMu' : M ≤ (uAcc + 1) + hs'.length := by
        simp only [List.length_cons] at hMu
        omega
      have hbound' : ∀ j (hj : j < hs'.length), hs'[j] ≤ (uAcc + 1) + j := by
        intro j hj
        have hb := hbound (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ] at hb
        omega
      have hih := ih (uAcc + 1) h hchain' hhM hleM' hMu' hbound' k'
      omega

private theorem flatMap_finRange_eq_buildDyckAux_pos :
    ∀ {m : ℕ} (hm : 0 < m) (M : ℕ) (g : Fin m → ℕ),
      (List.finRange m).flatMap
          (fun i ↦ DyckStep.U :: List.replicate
            ((if h : i.1 + 1 < m then g ⟨i.1 + 1, h⟩ else M) - g i) .D) =
        buildDyckAux (g ⟨0, hm⟩) M (List.ofFn g)
  | 0, hm, _, _ => absurd hm (Nat.not_lt_zero 0)
  | 1, _, M, g => by
    have hfr : List.finRange 1 = [0] := rfl
    have hof : List.ofFn g = [g 0] := rfl
    rw [hfr, hof]
    simp [buildDyckAux]
  | k + 2, _, M, g => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have h0 : (0 : Fin (k + 2)).1 + 1 < k + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ k)
    simp only [h0, dite_true]
    have htail :
        (List.finRange (k + 1)).flatMap
            (fun i : Fin (k + 1) ↦ DyckStep.U :: List.replicate
              ((if h : (i.succ).1 + 1 < k + 2 then g ⟨(i.succ).1 + 1, h⟩ else M) - g i.succ) .D) =
          (List.finRange (k + 1)).flatMap
            (fun i : Fin (k + 1) ↦ DyckStep.U :: List.replicate
              ((if h : i.1 + 1 < k + 1 then (g ∘ Fin.succ) ⟨i.1 + 1, h⟩ else M) -
                (g ∘ Fin.succ) i) .D) := by
      refine List.flatMap_congr fun i _ ↦ ?_
      congr 2
      by_cases hi : i.1 + 1 < k + 1
      · have hi' : (i.succ).1 + 1 < k + 2 := Nat.succ_lt_succ hi
        simp only [hi', hi, dite_true, Function.comp_apply]
        rfl
      · have hi' : ¬ ((i.succ).1 + 1 < k + 2) := fun hc ↦ hi (Nat.lt_of_succ_lt_succ hc)
        simp only [hi', hi, dite_false, Function.comp_apply]
    rw [htail, flatMap_finRange_eq_buildDyckAux_pos (Nat.zero_lt_succ k) M (g ∘ Fin.succ)]
    rw [List.ofFn_succ, List.ofFn_succ]
    simp [buildDyckAux, Function.comp_apply]

private theorem flatMap_finRange_eq_buildDyckAux {n : ℕ} (p : NonDecreasingParkingFunction n) :
    (List.finRange n).flatMap
        (fun i ↦ DyckStep.U :: List.replicate
          ((if h : i.1 + 1 < n then (p.1 ⟨i.1 + 1, h⟩ : ℕ) else n) - (p.1 i : ℕ)) .D) =
      buildDyckAux 0 n (List.ofFn fun i : Fin n ↦ (p.1 i : ℕ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [buildDyckAux]
  · have hp0 : (p.1 ⟨0, hn⟩ : ℕ) = 0 := by
      have hle := (isParkingFunction_of_monotone_iff p.2.2).mp p.2.1 ⟨0, hn⟩
      exact Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hle)
    rw [flatMap_finRange_eq_buildDyckAux_pos hn n (fun i ↦ (p.1 i : ℕ)), hp0]

private theorem isChain_zero_ofFn_incPF {n : ℕ} (p : NonDecreasingParkingFunction n) :
    List.IsChain (· ≤ ·) (0 :: List.ofFn fun i : Fin n ↦ (p.1 i : ℕ)) := by
  refine List.Pairwise.isChain (List.Pairwise.cons (fun x _ ↦ Nat.zero_le x) ?_)
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_ofFn] at hi hj
  simp only [List.getElem_ofFn]
  exact Fin.le_iff_val_le_val.mp (p.2.2 (Fin.mk_le_mk.mpr hij.le))

/-- The height (`y`-coordinate) of the `i`-th East (`DyckStep.U`) step of a Dyck word `d` of
semilength `n`, equal to the number of North (`DyckStep.D`) steps preceding that East step. -/
def dyckEStepHeight {n : ℕ} (d : { d : DyckWord // d.semilength = n }) (i : Fin n) : ℕ :=
  let pos := (List.range d.1.toList.length).findIdx fun k ↦
    i.1 + 1 ≤ (d.1.toList.take (k + 1)).count .U
  (d.1.toList.take pos).count .D

/-- Definitional unfolding of `dyckEStepHeight`. -/
theorem dyckEStepHeight_def {n : ℕ} (d : { d : DyckWord // d.semilength = n }) (i : Fin n) :
    dyckEStepHeight d i =
      (d.1.toList.take ((List.range d.1.toList.length).findIdx fun k ↦
        i.1 + 1 ≤ (d.1.toList.take (k + 1)).count .U)).count .D := by
  rfl

private theorem dyckEStepHeight_eq_uStepDCountsAux {n : ℕ}
    (d : { d : DyckWord // d.semilength = n }) (i : Fin n) :
    dyckEStepHeight d i = (uStepDCountsAux 0 d.1.toList)[i.1]'(by
      rw [length_uStepDCountsAux, ← DyckWord.semilength, d.2]
      exact i.2) := by
  set L := d.1.toList
  have hj : i.1 < (uStepDCountsAux 0 L).length := by
    rw [length_uStepDCountsAux, ← DyckWord.semilength, d.2]
    exact i.2
  obtain ⟨k, hk, hUk, hcU, hcD⟩ := exists_take_of_lt_length_uStepDCountsAux 0 L hj
  have hsplit : L = L.take k ++ (.U :: L.drop (k + 1)) := by
    rw [← hUk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hlen_take : (L.take k).length = k := List.length_take_of_le hk.le
  have hpos : ((List.range L.length).findIdx fun m ↦
      i.1 + 1 ≤ (L.take (m + 1)).count .U) = k := by
    rw [List.findIdx_eq (by rw [List.length_range]; exact hk)]
    simp only [List.getElem_range, decide_eq_true_eq, decide_eq_false_iff_not, not_le]
    refine ⟨?_, fun m hm ↦ ?_⟩
    · have htake_succ : L.take (k + 1) = L.take k ++ [.U] := by
        conv_lhs => rw [hsplit]
        rw [List.take_append, List.take_of_length_le (by omega), hlen_take,
          Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
      rw [htake_succ, List.count_append, List.count_singleton_self, hcU]
    · have hsub : L.take (m + 1) = (L.take k).take (m + 1) := by
        rw [List.take_take, min_eq_left (Nat.succ_le_of_lt hm)]
      have hle : ((L.take k).take (m + 1)).count .U ≤ (L.take k).count .U := by
        conv_rhs => rw [← List.take_append_drop (m + 1) (L.take k)]
        rw [List.count_append]
        exact Nat.le_add_right _ _
      rw [hsub]
      omega
  rw [dyckEStepHeight_def, hpos, hcD, Nat.zero_add]

/-- The height of the `i`-th East step of a Dyck word never exceeds `i`. -/
theorem dyckEStepHeight_le {n : ℕ} (d : { d : DyckWord // d.semilength = n }) (i : Fin n) :
    dyckEStepHeight d i ≤ i.1 := by
  have hj : i.1 < (uStepDCountsAux 0 d.1.toList).length := by
    rw [length_uStepDCountsAux, ← DyckWord.semilength, d.2]
    exact i.2
  obtain ⟨k, _, _, hcU, hcD⟩ := exists_take_of_lt_length_uStepDCountsAux 0 d.1.toList hj
  rw [dyckEStepHeight_eq_uStepDCountsAux, hcD, Nat.zero_add, ← hcU]
  exact d.1.count_D_le_count_U k

/-- East-step heights of a Dyck word are weakly increasing. -/
theorem dyckEStepHeight_mono {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    Monotone (dyckEStepHeight d) := by
  intro i j hij
  rw [dyckEStepHeight_eq_uStepDCountsAux, dyckEStepHeight_eq_uStepDCountsAux]
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact (List.pairwise_iff_getElem.mp (pairwise_le_uStepDCountsAux 0 d.1.toList))
      i.1 j.1 _ _ hlt
  · exact le_rfl

/-- Explicit bijection between non-decreasing parking functions of length `n` and Dyck words of
semilength `n`, sending `p` with height sequence `hᵢ = (p.1 i : ℕ)` to
`E N^{h₂ - h₁} E N^{h₃ - h₂} ⋯ E N^{n - hₙ}` (`DyckStep.U = E`, `DyckStep.D = N`). -/
def incPFEquivDyckWord (n : ℕ) :
    NonDecreasingParkingFunction n ≃ { d : DyckWord // d.semilength = n } where
  toFun p :=
    ⟨{ toList := (List.finRange n).flatMap fun i ↦
          DyckStep.U :: List.replicate
            ((if h : i.1 + 1 < n then (p.1 ⟨i.1 + 1, h⟩ : ℕ) else n) - (p.1 i : ℕ)) .D
       count_U_eq_count_D := by
         rw [flatMap_finRange_eq_buildDyckAux p, count_U_buildDyckAux,
           count_D_buildDyckAux 0 n _ (isChain_zero_ofFn_incPF p) (Nat.zero_le n)
             (fun x hx ↦ by
               obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
               exact (p.1 i).2.le),
           List.length_ofFn, Nat.sub_zero]
       count_D_le_count_U k := by
         rw [flatMap_finRange_eq_buildDyckAux p]
         simpa using count_D_take_le_count_U_buildDyckAux 0 0 n
           (List.ofFn fun i : Fin n ↦ (p.1 i : ℕ))
           (isChain_zero_ofFn_incPF p) (Nat.zero_le n)
           (fun x hx ↦ by
             obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
             exact (p.1 i).2.le)
           (by simp)
           (fun j hj ↦ by
             simp only [List.length_ofFn] at hj
             simp only [List.getElem_ofFn, Nat.zero_add]
             exact Fin.le_iff_val_le_val.mp
               ((isParkingFunction_of_monotone_iff p.2.2).mp p.2.1 ⟨j, hj⟩)) k },
      by
        simp only [DyckWord.semilength, flatMap_finRange_eq_buildDyckAux p,
          count_U_buildDyckAux, List.length_ofFn]⟩
  invFun d :=
    ⟨fun i ↦ ⟨dyckEStepHeight d i, (dyckEStepHeight_le d i).trans_lt i.2⟩,
      (isParkingFunction_of_monotone_iff (fun _ _ hij ↦ Fin.mk_le_mk.mpr
        (dyckEStepHeight_mono d hij))).mpr (fun i ↦ Fin.mk_le_mk.mpr (dyckEStepHeight_le d i)),
      fun _ _ hij ↦ Fin.mk_le_mk.mpr (dyckEStepHeight_mono d hij)⟩
  left_inv p := by
    ext i
    have heq := uStepDCountsAux_buildDyckAux 0 n
      (List.ofFn fun j : Fin n ↦ (p.1 j : ℕ)) (isChain_zero_ofFn_incPF p)
    simp only [dyckEStepHeight_eq_uStepDCountsAux, flatMap_finRange_eq_buildDyckAux p, heq,
      List.getElem_ofFn]
  right_inv d := by
    ext : 2
    change (List.finRange n).flatMap _ = d.1.toList
    rw [flatMap_finRange_eq_buildDyckAux]
    have hof : (List.ofFn fun i : Fin n ↦ dyckEStepHeight d i) = uStepDCountsAux 0 d.1.toList := by
      refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
      · rw [List.length_ofFn, length_uStepDCountsAux, ← DyckWord.semilength, d.2]
      · simp only [List.getElem_ofFn]
        exact dyckEStepHeight_eq_uStepDCountsAux d ⟨j, by simpa using hj₁⟩
    rw [hof]
    have hcD : d.1.toList.count .D = n := d.1.semilength_eq_count_D.symm.trans d.2
    simpa [hcD] using buildDyckAux_uStepDCountsAux 0 d.1.toList

/-- Explicit list representation `E N^{h₂ - h₁} ⋯ E N^{n - hₙ}` of `incPFEquivDyckWord n p`. -/
theorem incPFEquivDyckWord_toList {n : ℕ} (p : NonDecreasingParkingFunction n) :
    (incPFEquivDyckWord n p).1.toList =
      (List.finRange n).flatMap fun i ↦
        DyckStep.U :: List.replicate
          ((if h : i.1 + 1 < n then (p.1 ⟨i.1 + 1, h⟩ : ℕ) else n) - (p.1 i : ℕ)) .D := by
  rfl

/-- Under `incPFEquivDyckWord`, the `i`-th East step of the resulting Dyck word has height
`(p.1 i : ℕ)`. -/
@[simp, grind =]
theorem dyckEStepHeight_incPFEquivDyckWord {n : ℕ} (p : NonDecreasingParkingFunction n)
    (i : Fin n) :
    dyckEStepHeight (incPFEquivDyckWord n p) i = (p.1 i : ℕ) :=
  congrArg (fun q : NonDecreasingParkingFunction n ↦ (q.1 i : ℕ))
    ((incPFEquivDyckWord n).symm_apply_apply p)

/-- Pointwise evaluation of `(incPFEquivDyckWord n).symm` via East-step heights. -/
@[simp, grind =]
theorem incPFEquivDyckWord_symm_apply {n : ℕ} (d : { d : DyckWord // d.semilength = n })
    (i : Fin n) :
    (((incPFEquivDyckWord n).symm d).1 i : ℕ) = dyckEStepHeight d i := by
  rfl

/-- The number of non-decreasing parking functions of length `n` equals the `n`-th Catalan
number. -/
theorem card_nonDecreasingParkingFunction (n : ℕ) :
    Fintype.card (NonDecreasingParkingFunction n) = catalan n := by
  rw [Fintype.card_congr (incPFEquivDyckWord n), DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### 2. Lattice-Square Area and Total Displacement -/

/-- The area of a Dyck path `d` of semilength `n`, defined as the number of complete unit lattice
squares `[x, x + 1] × [y, y + 1]` lying above the path (`dyckEStepHeight d x ≤ y`) and below the
diagonal `y = x` (`y < x`). -/
def dyckSquareArea {n : ℕ} (d : { d : DyckWord // d.semilength = n }) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun sq : Fin n × Fin n ↦
    dyckEStepHeight d sq.1 ≤ (sq.2 : ℕ) ∧ (sq.2 : ℕ) < (sq.1 : ℕ)).card

/-- Definitional unfolding of `dyckSquareArea`. -/
theorem dyckSquareArea_def {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    dyckSquareArea d =
      ((Finset.univ ×ˢ Finset.univ).filter fun sq : Fin n × Fin n ↦
        dyckEStepHeight d sq.1 ≤ (sq.2 : ℕ) ∧ (sq.2 : ℕ) < (sq.1 : ℕ)).card := by
  rfl

/-- Column-by-column sum formula for `dyckSquareArea`. -/
theorem dyckSquareArea_eq_sum {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    dyckSquareArea d = ∑ i : Fin n, ((i : ℕ) - dyckEStepHeight d i) := by
  rw [dyckSquareArea_def, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Nat.card_Ico (dyckEStepHeight d i) i.1]
  refine Finset.card_bij (fun y _ ↦ y.1)
    (fun y hy ↦ by
      have h := (Finset.mem_filter.mp hy).2
      exact Finset.mem_Ico.mpr ⟨h.1, h.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ by
      have h := Finset.mem_Ico.mp hm
      exact ⟨⟨m, h.2.trans i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2⟩, rfl⟩)

/-- For any non-decreasing parking function `p`, its total displacement equals the lattice-square
area of the corresponding Dyck path `incPFEquivDyckWord n p`. -/
theorem totalDisplacement_eq_dyckSquareArea {n : ℕ} (p : NonDecreasingParkingFunction n) :
    totalDisplacement p.2.1 = dyckSquareArea (incPFEquivDyckWord n p) := by
  rw [totalDisplacement_def, dyckSquareArea_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dyckEStepHeight_incPFEquivDyckWord, carDisplacement_of_monotone p.2.1 p.2.2 i]

/-! ### 3. Worked Example on `Fin 5` -/

/-- Zero-indexed preference vector `![0, 0, 1, 3, 3]` for the 1-indexed non-decreasing parking
function `p = (1, 1, 2, 4, 4)` of length `5`. -/
@[expose] def example2Pref : Fin 5 → Fin 5 :=
  ![0, 0, 1, 3, 3]

/-- Definitional unfolding of `example2Pref`. -/
theorem example2Pref_def : example2Pref = ![0, 0, 1, 3, 3] :=
  rfl

/-- Verification that `![0, 0, 1, 3, 3]` is a parking function. -/
theorem isParkingFunction_example2Pref : IsParkingFunction example2Pref := by
  decide

/-- Verification that `![0, 0, 1, 3, 3]` is monotone. -/
theorem monotone_example2Pref : Monotone example2Pref := by
  decide

/-- Bundled non-decreasing parking function for `![0, 0, 1, 3, 3]`. -/
@[expose] def example2IncPF : NonDecreasingParkingFunction 5 :=
  ⟨example2Pref, isParkingFunction_example2Pref, monotone_example2Pref⟩

/-- Definitional unfolding of `example2IncPF`. -/
theorem example2IncPF_def :
    example2IncPF = ⟨example2Pref, isParkingFunction_example2Pref, monotone_example2Pref⟩ :=
  rfl

/-- Pointwise evaluation of the car displacement vector for `example2Pref`: `(0, 1, 1, 0, 1)`. -/
@[simp, grind =]
theorem carDisplacement_example2Pref_apply (i : Fin 5) :
    carDisplacement isParkingFunction_example2Pref i = (![0, 1, 1, 0, 1] : Fin 5 → ℕ) i := by
  rw [carDisplacement_of_monotone isParkingFunction_example2Pref monotone_example2Pref i]
  fin_cases i <;> decide

/-- Verification that the total displacement of `![0, 0, 1, 3, 3]` is `3`. -/
theorem totalDisplacement_example2Pref :
    totalDisplacement isParkingFunction_example2Pref = 3 := by
  rw [totalDisplacement_eq_sum_sub]
  decide

/-- Verification that `incPFEquivDyckWord` maps `![0, 0, 1, 3, 3]` to the Dyck word
`EENENNEENN` (`[U, U, D, U, D, D, U, U, D, D]`). -/
theorem incPFEquivDyckWord_example2IncPF_toList :
    (incPFEquivDyckWord 5 example2IncPF).1.toList =
      [.U, .U, .D, .U, .D, .D, .U, .U, .D, .D] := by
  decide

/-- Verification that the lattice-square area of the Dyck path for `![0, 0, 1, 3, 3]` is `3`. -/
theorem dyckSquareArea_example2IncPF :
    dyckSquareArea (incPFEquivDyckWord 5 example2IncPF) = 3 := by
  decide

end Papers.arxiv_2403_17438
