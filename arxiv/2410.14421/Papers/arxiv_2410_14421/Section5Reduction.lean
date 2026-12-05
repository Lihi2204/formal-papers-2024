module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PMR
public import Papers.arxiv_2410_14421.PSPACEInstance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD

/-!
# Section 5 Polynomial-Time Reduction from `PMR` to `EF1-Restoration` (Transfers + Exchanges)

This module defines the exact Section 5 reduction (`main.tex:568-636`) from Perfect Matching
Reconfiguration (`PMRInstance`) to monotone binary `EF1-Restoration` with transfers and exchanges
(`MonotoneBinaryInstance`), and proves unconditionally that the reduction is computable in
polynomial time (`ComputableInPolyTime pmrToEF1 encPMRInstance encMonotoneBinaryInstance`).

## Main definitions

* `buildSection5Inst`: the Section 5 monotone binary `EF1-Restoration` instance on `n + 3` agents
  and `3n + 4` items (`a_i = 3i`, `ā_i = 3i + 1`, `b_j = 3j + 2`, `r₁..r₄ = 3n..3n+3`), using
  unary loop bound `n := I.initial.length`.
* `noEF1ExchangeInst`: fixed NO-instance of `EF1RestorationExchangeLang` (4 agents, 6 items,
  near-EF1 with neither valid transfers nor valid exchanges).
* `pmrToEF1`: complete polynomial-time reduction `PMRInstance → MonotoneBinaryInstance`.

## Main results

* `computableInPolyTime_pmrToEF1`: `ComputableInPolyTime pmrToEF1 encPMRInstance
  encMonotoneBinaryInstance`.
* `buildSection5Inst_wellFormed`: structural well-formedness for valid `PMRInstance` inputs.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible
open Cslib.Complexity
open _root_.Turing.MultiTapeTM

/-! ### Fixed NO Gadget Instance for `EF1RestorationExchangeLang` -/

/-- Fixed NO-instance of `EF1RestorationExchangeLang`: 4 agents (`0, 1, 2, 3`), 6 items
(`0..5`), initial allocation `A_0 = ∅, A_1 = {0, 1}, A_2 = {2, 3}, A_3 = {4, 5}`. Agent `0`
values `{0}` and `{1}`, while agents `1, 2, 3` form a 3-cycle (`1` values `{0, 1}, {2}, {3}`,
`2` values `{2, 3}, {4}, {5}`, `3` values `{4, 5}, {0}, {1}`): near-EF1 with unhappy agent `0`,
and every single transfer or exchange causes some agent `1, 2, 3` to EF1-envy the next. -/
@[expose] def noEF1ExchangeInst : MonotoneBinaryInstance :=
  ⟨[[[0], [1]], [[0, 1], [2], [3]], [[2, 3], [4], [5]], [[4, 5], [0], [1]]],
   [1, 1, 2, 2, 3, 3], 0⟩

/-! ### Section 5 Item Indices and Generators (`main.tex:575-633`) -/

/-- Item index for `a_i` (`3 * i`). -/
@[expose] def sec5A (i : ℕ) : ℕ := 3 * i

/-- Item index for `ā_i` (`3 * i + 1`). -/
@[expose] def sec5ABar (i : ℕ) : ℕ := 3 * i + 1

/-- Item index for `b_j` (`3 * j + 2`). -/
@[expose] def sec5B (j : ℕ) : ℕ := 3 * j + 2

/-- Reserve item `r₁` (`3 * n`). -/
@[expose] def sec5R1 (n : ℕ) : ℕ := 3 * n

/-- Reserve item `r₂` (`3 * n + 1`). -/
@[expose] def sec5R2 (n : ℕ) : ℕ := 3 * n + 1

/-- Reserve item `r₃` (`3 * n + 2`). -/
@[expose] def sec5R3 (n : ℕ) : ℕ := 3 * n + 2

/-- Reserve item `r₄` (`3 * n + 3`). -/
@[expose] def sec5R4 (n : ℕ) : ℕ := 3 * n + 3

/-- Generator list for unhappy agent `0` (`main.tex:581-588`):
all triples `{a_i, ā_i, b_j}` (`i, j < n`), plus all size-2 subsets of `{a_i, ā_i, b_j}` when
`j ≠ I.target[i]`. -/
@[expose] def sec5Gen0 (I : PMRInstance) : List (List ℕ) :=
  let n := I.initial.length
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      let t := [[3 * i, 3 * i + 1, 3 * j + 2]]
      if j = I.target.getD i 0 then t
      else t ++ [[3 * i, 3 * i + 1], [3 * i, 3 * j + 2], [3 * i + 1, 3 * j + 2]]

/-- Generator list for matching agent `1 + i` (`i < n`, `main.tex:594-602`):
`{r₃}`, `{r₄}`, plus `{a_i, ā_i, b_j}` for each edge `(i, j) ∈ I.edges` with `j < n`. -/
@[expose] def sec5GenAgent (I : PMRInstance) (i : ℕ) : List (List ℕ) :=
  let n := I.initial.length
  [[3 * n + 2], [3 * n + 3]] ++
    I.edges.flatMap fun e =>
      if decide (e.1 = i) && decide (e.2 < n) then [[3 * i, 3 * i + 1, 3 * e.2 + 2]] else []

/-- Generator list for reserve agent `n + 1` (`main.tex:608-617`):
`{r₁, r₂}`, plus all size-2 subsets of `{a_i, ā_i, b_j}` with `j ≠ I.target[i]`. -/
@[expose] def sec5GenReserve1 (I : PMRInstance) : List (List ℕ) :=
  let n := I.initial.length
  [[3 * n, 3 * n + 1]] ++
    (List.range n).flatMap fun i =>
      (List.range n).flatMap fun j =>
        if j = I.target.getD i 0 then []
        else [[3 * i, 3 * i + 1], [3 * i, 3 * j + 2], [3 * i + 1, 3 * j + 2]]

/-- Generator list for reserve agent `n + 2` (`main.tex:623-631`):
`{r₃, r₄}`, `{r₁}`, `{r₂}`. -/
@[expose] def sec5GenReserve2 (n : ℕ) : List (List ℕ) :=
  [[3 * n + 2, 3 * n + 3], [3 * n], [3 * n + 1]]

/-- Initial owner of item `b_j`: agent `1 + i` where `I.initial[i] = j` (`1` fallback). -/
@[expose] def sec5OwnerOfB (I : PMRInstance) (j : ℕ) : ℕ :=
  1 + ((List.range I.initial.length).find? fun i => decide (I.initial.getD i 0 = j)).getD 0

/-- Initial ownership vector for the `3n + 4` items (`main.tex:577`):
`a_i, ā_i ↦ 1 + i`, `b_j ↦ 1 + m₀⁻¹(j)`, `r₁, r₂ ↦ n + 1`, `r₃, r₄ ↦ n + 2`. -/
@[expose] def sec5InitialOwner (I : PMRInstance) : List ℕ :=
  let n := I.initial.length
  ((List.range n).flatMap fun k => [1 + k, 1 + k, sec5OwnerOfB I k]) ++
    [n + 1, n + 1, n + 2, n + 2]

/-- Core Section 5 monotone binary `EF1-Restoration` instance (`main.tex:568-636`) constructed
from `I : PMRInstance` using unary bound `n := I.initial.length`. -/
@[expose] def buildSection5Inst (I : PMRInstance) : MonotoneBinaryInstance :=
  let n := I.initial.length
  { generators :=
      sec5Gen0 I :: (List.range n).map (sec5GenAgent I) ++
        [sec5GenReserve1 I, sec5GenReserve2 n]
    initial := sec5InitialOwner I
    unhappy := 0 }

/-- Complete Section 5 polynomial-time reduction `PMRInstance → MonotoneBinaryInstance`. -/
@[expose] def pmrToEF1 (I : PMRInstance) : MonotoneBinaryInstance :=
  if I.checkValid then buildSection5Inst I else noEF1ExchangeInst

/-! ### Basic Structural Properties of `buildSection5Inst` -/

theorem buildSection5Inst_numAgents (I : PMRInstance) :
    (buildSection5Inst I).numAgents = I.initial.length + 3 := by
  rw [MonotoneBinaryInstance.numAgents_eq]
  simp [buildSection5Inst]

/-- Initial ownership list length of `noEF1ExchangeInst`. -/
theorem noEF1ExchangeInst_initial_length : noEF1ExchangeInst.initial.length = 6 := rfl

/-- Item count of `noEF1ExchangeInst`. -/
theorem noEF1ExchangeInst_numItems : noEF1ExchangeInst.numItems = 6 := rfl

/-- Reduction output of `pmrToEF1` on valid inputs. -/
theorem pmrToEF1_of_checkValid {I : PMRInstance} (h : I.checkValid = true) :
    pmrToEF1 I = buildSection5Inst I := by
  unfold pmrToEF1; exact ite_eq_left h

/-- Reduction output of `pmrToEF1` on invalid inputs. -/
theorem pmrToEF1_of_not_checkValid {I : PMRInstance} (h : I.checkValid ≠ true) :
    pmrToEF1 I = noEF1ExchangeInst := by
  unfold pmrToEF1; exact ite_eq_right h

/-- Membership characterization for agent `0`'s generator list `sec5Gen0 I`. -/
theorem mem_sec5Gen0_iff (I : PMRInstance) (G : List ℕ) :
    G ∈ sec5Gen0 I ↔
      (∃ i < I.initial.length, ∃ j < I.initial.length, G = [3 * i, 3 * i + 1, 3 * j + 2]) ∨
      (∃ i < I.initial.length, ∃ j < I.initial.length, j ≠ I.target.getD i 0 ∧
        (G = [3 * i, 3 * i + 1] ∨ G = [3 * i, 3 * j + 2] ∨ G = [3 * i + 1, 3 * j + 2])) := by
  simp only [sec5Gen0, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hmem⟩
    by_cases hjt : j = I.target.getD i 0
    · rw [ite_eq_left hjt, List.mem_singleton] at hmem
      exact Or.inl ⟨i, hi, j, hj, hmem⟩
    · rw [ite_eq_right hjt] at hmem
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨i, hi, j, hj, rfl⟩
      · exact Or.inr ⟨i, hi, j, hj, hjt, Or.inl rfl⟩
      · exact Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inl rfl)⟩
      · exact Or.inr ⟨i, hi, j, hj, hjt, Or.inr (Or.inr rfl)⟩
  · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, hjt, h⟩)
    · exact ⟨i, hi, j, hj, by split_ifs <;> simp⟩
    · refine ⟨i, hi, j, hj, ?_⟩
      rw [ite_eq_right hjt]
      rcases h with rfl | rfl | rfl <;> simp

/-- Membership characterization for matching agent `1 + i`'s generator list `sec5GenAgent I i`. -/
theorem mem_sec5GenAgent_iff (I : PMRInstance) (i : ℕ) (G : List ℕ) :
    G ∈ sec5GenAgent I i ↔
      G = [3 * I.initial.length + 2] ∨ G = [3 * I.initial.length + 3] ∨
      ∃ j < I.initial.length, (i, j) ∈ I.edges ∧ G = [3 * i, 3 * i + 1, 3 * j + 2] := by
  simp only [sec5GenAgent, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap]
  constructor
  · rintro ((rfl | rfl) | ⟨e, he, hmem⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · split_ifs at hmem with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rw [List.mem_singleton] at hmem
        exact Or.inr (Or.inr ⟨e.2, hcond.2, hcond.1 ▸ he, hmem⟩)
      · simp at hmem
  · rintro (rfl | rfl | ⟨j, hj, he, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨(i, j), he, by simp [hj]⟩

/-- Membership characterization for reserve agent `n + 1`'s generator list `sec5GenReserve1 I`. -/
theorem mem_sec5GenReserve1_iff (I : PMRInstance) (G : List ℕ) :
    G ∈ sec5GenReserve1 I ↔
      G = [3 * I.initial.length, 3 * I.initial.length + 1] ∨
      ∃ i < I.initial.length, ∃ j < I.initial.length, j ≠ I.target.getD i 0 ∧
        (G = [3 * i, 3 * i + 1] ∨ G = [3 * i, 3 * j + 2] ∨ G = [3 * i + 1, 3 * j + 2]) := by
  simp only [sec5GenReserve1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, j, hj, hmem⟩)
    · exact Or.inl rfl
    · by_cases hjt : j = I.target.getD i 0
      · rw [ite_eq_left hjt] at hmem; simp at hmem
      · rw [ite_eq_right hjt] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        exact Or.inr ⟨i, hi, j, hj, hjt, hmem⟩
  · rintro (rfl | ⟨i, hi, j, hj, hjt, h⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, hi, j, hj, ?_⟩
      rw [ite_eq_right hjt]
      rcases h with rfl | rfl | rfl <;> simp

/-- Membership characterization for reserve agent `n + 2`'s generator list `sec5GenReserve2 n`. -/
theorem mem_sec5GenReserve2_iff (n : ℕ) (G : List ℕ) :
    G ∈ sec5GenReserve2 n ↔
      G = [3 * n + 2, 3 * n + 3] ∨ G = [3 * n] ∨ G = [3 * n + 1] := by
  simp only [sec5GenReserve2, List.mem_cons, List.not_mem_nil, or_false]

theorem sec5InitialOwner_length (I : PMRInstance) :
    (sec5InitialOwner I).length = 3 * I.initial.length + 4 := by
  unfold sec5InitialOwner
  rw [List.length_append, List.length_flatMap]
  simp [List.sum_replicate, Nat.mul_comm]

theorem buildSection5Inst_numItems (I : PMRInstance) :
    (buildSection5Inst I).numItems = 3 * I.initial.length + 4 :=
  sec5InitialOwner_length I

theorem buildSection5Inst_unhappy (I : PMRInstance) :
    (buildSection5Inst I).unhappy = 0 := rfl

theorem sec5OwnerOfB_eq (I : PMRInstance) {m : List ℕ} (hm : m.Perm (List.range I.n))
    (hmEq : I.initial = m) {i : ℕ} (hi : i < I.n) :
    sec5OwnerOfB I (m.getD i 0) = 1 + i := by
  have hlen : m.length = I.n := by simpa using hm.length_eq
  have hnodup : m.Nodup := hm.nodup_iff.2 List.nodup_range
  unfold sec5OwnerOfB
  rw [hmEq, hlen]
  have hFind : ((List.range I.n).find? fun k => decide (m.getD k 0 = m.getD i 0)) = some i := by
    cases hf : (List.range I.n).find? (fun k => decide (m.getD k 0 = m.getD i 0)) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.1 hf i (List.mem_range.2 hi)
      exact hnone (decide_eq_true rfl)
    | some k =>
      have hkMem := List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have hPred := List.find?_some hf
      have hEq : m.getD k 0 = m.getD i 0 := of_decide_eq_true hPred
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hEq
      have hInj := List.nodup_iff_injective_getElem.1 hnodup
      have hKi : k = i := congrArg Fin.val (@hInj ⟨k, by omega⟩ ⟨i, by omega⟩ hEq)
      exact congrArg some hKi
  rw [hFind]; rfl

theorem sec5InitialOwner_getElem_triple (I : PMRInstance) {k : ℕ} (hk : k < I.initial.length) :
    (sec5InitialOwner I)[3 * k]'(by rw [sec5InitialOwner_length]; omega) = 1 + k ∧
    (sec5InitialOwner I)[3 * k + 1]'(by rw [sec5InitialOwner_length]; omega) = 1 + k ∧
    (sec5InitialOwner I)[3 * k + 2]'(by rw [sec5InitialOwner_length]; omega) =
      sec5OwnerOfB I k := by
  have hFlat : ∀ (m : ℕ) (f : ℕ → List ℕ) (hf : ∀ j, (f j).length = 3),
      ((List.range m).flatMap f).length = 3 * m ∧
      ∀ (j : ℕ), j < m → ∀ (r : ℕ), r < 3 →
        ((List.range m).flatMap f).getD (3 * j + r) 0 = (f j).getD r 0 := by
    intro m f hf
    induction m with
    | zero => exact ⟨by simp, fun j hj => by omega⟩
    | succ m ih =>
      obtain ⟨ihL, ihG⟩ := ih
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hLen : ((List.range m).flatMap f ++ f m).length = 3 * (m + 1) := by
        rw [List.length_append, ihL, hf m]; omega
      refine ⟨hLen, fun j hj r hr => ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]
      by_cases hjm : j < m
      · rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
        exact ihG j hjm r hr
      · have hEq : j = m := by omega
        subst hEq
        rw [List.getElem_append_right (by omega), ← List.getD_eq_getElem _ 0 (by rw [hf]; omega)]
        congr 1; omega
  obtain ⟨hL, hG⟩ := hFlat I.initial.length (fun k => [1 + k, 1 + k, sec5OwnerOfB I k])
    (fun _ => rfl)
  let pre := (List.range I.initial.length).flatMap fun k => [1 + k, 1 + k, sec5OwnerOfB I k]
  let suf := [I.initial.length + 1, I.initial.length + 1,
    I.initial.length + 2, I.initial.length + 2]
  have hPreLen : pre.length = 3 * I.initial.length := hL
  have hTotLen : (pre ++ suf).length = 3 * I.initial.length + 4 := by
    rw [List.length_append, hPreLen]; simp [suf]
  refine ⟨?_, ?_, ?_⟩
  · change (pre ++ suf)[3 * k]'(by omega) = 1 + k
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
    simpa [pre] using hG k hk 0 (by omega)
  · change (pre ++ suf)[3 * k + 1]'(by omega) = 1 + k
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
    simpa [pre] using hG k hk 1 (by omega)
  · change (pre ++ suf)[3 * k + 2]'(by omega) = sec5OwnerOfB I k
    rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem _ 0 (by omega)]
    simpa [pre] using hG k hk 2 (by omega)

theorem sec5InitialOwner_getElem_reserve (I : PMRInstance) :
    (sec5InitialOwner I)[3 * I.initial.length]'(by rw [sec5InitialOwner_length]; omega) =
      I.initial.length + 1 ∧
    (sec5InitialOwner I)[3 * I.initial.length + 1]'(by rw [sec5InitialOwner_length]; omega) =
      I.initial.length + 1 ∧
    (sec5InitialOwner I)[3 * I.initial.length + 2]'(by rw [sec5InitialOwner_length]; omega) =
      I.initial.length + 2 ∧
    (sec5InitialOwner I)[3 * I.initial.length + 3]'(by rw [sec5InitialOwner_length]; omega) =
      I.initial.length + 2 := by
  let pre := (List.range I.initial.length).flatMap fun k => [1 + k, 1 + k, sec5OwnerOfB I k]
  let suf := [I.initial.length + 1, I.initial.length + 1,
    I.initial.length + 2, I.initial.length + 2]
  have hL : pre.length = 3 * I.initial.length := by
    dsimp only [pre]; rw [List.length_flatMap]; simp [List.sum_replicate, Nat.mul_comm]
  have hTotLen : (pre ++ suf).length = 3 * I.initial.length + 4 := by
    rw [List.length_append, hL]; simp [suf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (pre ++ suf)[3 * I.initial.length]'(by omega) = _
    rw [List.getElem_append_right (by omega)]; simp [hL, suf]
  · change (pre ++ suf)[3 * I.initial.length + 1]'(by omega) = _
    rw [List.getElem_append_right (by omega)]; simp [hL, suf]
  · change (pre ++ suf)[3 * I.initial.length + 2]'(by omega) = _
    rw [List.getElem_append_right (by omega)]; simp [hL, suf]
  · change (pre ++ suf)[3 * I.initial.length + 3]'(by omega) = _
    rw [List.getElem_append_right (by omega)]; simp [hL, suf]

theorem buildSection5Inst_validOwner_initial (I : PMRInstance) (hI : I.Valid) :
    (buildSection5Inst I).ValidOwner (buildSection5Inst I).initial := by
  have hLenInit : I.initial.length = I.n := hI.2.1.length_eq
  refine ⟨rfl, fun a ha => ?_⟩
  rw [buildSection5Inst_numAgents]
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 ha
  change idx < (sec5InitialOwner I).length at hidx
  change (sec5InitialOwner I)[idx] < I.initial.length + 3
  have hidxLt : idx < 3 * I.initial.length + 4 := by
    have := sec5InitialOwner_length I; omega
  by_cases hlt : idx < 3 * I.initial.length
  · set q := idx / 3
    have hq : q < I.initial.length := by omega
    obtain ⟨h0, h1, h2⟩ := sec5InitialOwner_getElem_triple I hq
    have hmod : idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 := by omega
    rcases hmod with hm | hm | hm
    · have hEq : idx = 3 * q := by omega
      have hG : (sec5InitialOwner I)[idx] = 1 + q := by
        rw [← List.getD_eq_getElem _ 0 hidx, hEq, List.getD_eq_getElem _ 0]; exact h0
      omega
    · have hEq : idx = 3 * q + 1 := by omega
      have hG : (sec5InitialOwner I)[idx] = 1 + q := by
        rw [← List.getD_eq_getElem _ 0 hidx, hEq, List.getD_eq_getElem _ 0]; exact h1
      omega
    · have hEq : idx = 3 * q + 2 := by omega
      have hG : (sec5InitialOwner I)[idx] = sec5OwnerOfB I q := by
        rw [← List.getD_eq_getElem _ 0 hidx, hEq, List.getD_eq_getElem _ 0]; exact h2
      rw [hG]
      have hMem : q ∈ I.initial := hI.2.1.1.symm.subset (List.mem_range.2 (by omega))
      obtain ⟨j, hj, hEqJ⟩ := List.mem_iff_getElem.1 hMem
      have hGetD : I.initial.getD j 0 = q := by rw [List.getD_eq_getElem _ _ hj, hEqJ]
      rw [← hGetD, sec5OwnerOfB_eq I hI.2.1.1 rfl (by omega)]; omega
  · obtain ⟨r1, r2, r3, r4⟩ := sec5InitialOwner_getElem_reserve I
    have hrem : idx = 3 * I.initial.length ∨ idx = 3 * I.initial.length + 1 ∨
        idx = 3 * I.initial.length + 2 ∨ idx = 3 * I.initial.length + 3 := by omega
    rcases hrem with rfl | rfl | rfl | rfl
    · exact lt_of_eq_of_lt r1 (by omega)
    · exact lt_of_eq_of_lt r2 (by omega)
    · exact lt_of_eq_of_lt r3 (by omega)
    · exact lt_of_eq_of_lt r4 (by omega)

/-- Structural well-formedness of `buildSection5Inst I` for every valid `PMRInstance`. -/
theorem buildSection5Inst_wellFormed (I : PMRInstance) (hI : I.Valid) :
    (buildSection5Inst I).WellFormed := by
  refine ⟨by rw [buildSection5Inst_numAgents, buildSection5Inst_unhappy]; omega, ?_,
    buildSection5Inst_validOwner_initial I hI⟩
  intro gens hgens G hG
  rw [buildSection5Inst_numItems]
  simp only [buildSection5Inst, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hgens
  rcases hgens with (rfl | ⟨i, hi, rfl⟩) | (rfl | rfl)
  · simp only [sec5Gen0, List.mem_flatMap, List.mem_range] at hG
    obtain ⟨i, hi, j, hj, hmem⟩ := hG
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega)
  · simp only [sec5GenAgent, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap] at hG
    rcases hG with (rfl | rfl) | ⟨e, _, hmem⟩
    · refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega
    · refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega
    · split_ifs at hmem with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [List.mem_singleton] at hmem; subst hmem
        refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega
      · simp at hmem
  · simp only [sec5GenReserve1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hG
    rcases hG with rfl | ⟨i, hi, j, hj, hmem⟩
    · refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega
    · split_ifs at hmem
      · simp at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;>
          (refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega)
  · simp only [sec5GenReserve2, List.mem_cons, List.not_mem_nil, or_false] at hG
    rcases hG with rfl | rfl | rfl <;>
      (refine ⟨by simp, fun g hg => ?_⟩; simp at hg; omega)

/-! ### Polynomial-Time Computability of `pmrToEF1` -/

private theorem range_nat_poly {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) encIn (encList encNat) := by
  have h1 : ComputableInPolyTime (fun x => (List.range (f x)).map id) encIn (encList encNat) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hf)
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary))
  simpa only [List.map_id] using h1

private theorem consList_poly {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a : α → β} {b : α → List β}
    (ha : ComputableInPolyTime a encIn encB)
    (hb : ComputableInPolyTime b encIn (encList encB)) :
    ComputableInPolyTime (fun x => a x :: b x) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (ha.prod hb)

private theorem appendList_poly {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {a b : α → List β}
    (ha : ComputableInPolyTime a encIn (encList encB))
    (hb : ComputableInPolyTime b encIn (encList encB)) :
    ComputableInPolyTime (fun x => a x ++ b x) encIn (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (ha.prod hb)

private theorem mul3_poly {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => 3 * f x) encIn encNat :=
  ComputableInPolyTime.binary_mul' (.const 3) hf

private theorem list2_poly {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x]) encIn (encList encNat) :=
  consList_poly ha (consList_poly hb (.const []))

private theorem list3_poly {α : Type} {encIn : α ↪ List Bool} {a b c : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x]) encIn (encList encNat) :=
  consList_poly ha (list2_poly hb hc)

private theorem sec5Gen0_poly :
    ComputableInPolyTime sec5Gen0 encPMRInstance (encList (encList encNat)) := by
  unfold sec5Gen0
  have hRng : ComputableInPolyTime (fun I : PMRInstance => List.range I.initial.length)
      encPMRInstance (encList encNat) := range_nat_poly (by fun_prop)
  refine ComputableInPolyTime.flatMapWithInput hRng ?_
  have hRng2 : ComputableInPolyTime (fun p : PMRInstance × ℕ => List.range p.1.initial.length)
      (encPair encPMRInstance encNat) (encList encNat) := range_nat_poly (by fun_prop)
  refine ComputableInPolyTime.flatMapWithInput hRng2 ?_
  let encQ := encPair (encPair encPMRInstance encNat) encNat
  have hi : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.2) encQ encNat := by fun_prop
  have hj : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
  have hTgt : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.1.target.getD q.1.2 0)
      encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hi
  have ha := mul3_poly hi
  have haB := ComputableInPolyTime.binary_add' ha (.const 1)
  have hb := ComputableInPolyTime.binary_add' (mul3_poly hj) (.const 2)
  have ht : ComputableInPolyTime
      (fun q : (PMRInstance × ℕ) × ℕ => [[3 * q.1.2, 3 * q.1.2 + 1, 3 * q.2 + 2]])
      encQ (encList (encList encNat)) :=
    consList_poly (list3_poly ha haB hb) (.const [])
  have hExtra : ComputableInPolyTime
      (fun q : (PMRInstance × ℕ) × ℕ =>
        [[3 * q.1.2, 3 * q.1.2 + 1], [3 * q.1.2, 3 * q.2 + 2], [3 * q.1.2 + 1, 3 * q.2 + 2]])
      encQ (encList (encList encNat)) :=
    consList_poly (list2_poly ha haB)
      (consList_poly (list2_poly ha hb)
        (consList_poly (list2_poly haB hb) (.const [])))
  exact (ComputableInPolyTime.ite (hj.decide_eq' hTgt) ht
    (appendList_poly ht hExtra)).of_enc_eq fun _ => by simp

private theorem sec5GenAgent_poly :
    ComputableInPolyTime (fun p : PMRInstance × ℕ => sec5GenAgent p.1 p.2)
      (encPair encPMRInstance encNat) (encList (encList encNat)) := by
  let encP := encPair encPMRInstance encNat
  unfold sec5GenAgent
  have hnB : ComputableInPolyTime (fun p : PMRInstance × ℕ => p.1.initial.length) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr3 := ComputableInPolyTime.binary_add' (mul3_poly hnB) (.const 2)
  have hr4 := ComputableInPolyTime.binary_add' (mul3_poly hnB) (.const 3)
  have hHead : ComputableInPolyTime
      (fun p : PMRInstance × ℕ => [[3 * p.1.initial.length + 2], [3 * p.1.initial.length + 3]])
      encP (encList (encList encNat)) :=
    consList_poly (consList_poly hr3 (.const []))
      (consList_poly (consList_poly hr4 (.const [])) (.const []))
  have hTail : ComputableInPolyTime
      (fun p : PMRInstance × ℕ =>
        p.1.edges.flatMap fun e =>
          if decide (e.1 = p.2) && decide (e.2 < p.1.initial.length) then
            [[3 * p.2, 3 * p.2 + 1, 3 * e.2 + 2]]
          else [])
      encP (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    let encQ := encPair encP (encPair encNat encNat)
    have hi : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ × ℕ => q.1.2) encQ encNat := by
      fun_prop
    have he1 : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ × ℕ => q.2.1) encQ encNat := by
      fun_prop
    have he2 : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ × ℕ => q.2.2) encQ encNat := by
      fun_prop
    have hnQ : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ × ℕ => q.1.1.initial.length)
        encQ encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hCond := (he1.decide_eq' hi).bool_and' (ComputableInPolyTime.binary_lt' he2 hnQ)
    have ha := mul3_poly hi
    have haB := ComputableInPolyTime.binary_add' ha (.const 1)
    have hb := ComputableInPolyTime.binary_add' (mul3_poly he2) (.const 2)
    have hOne := consList_poly (list3_poly ha haB hb) (.const [])
    exact ComputableInPolyTime.ite hCond hOne (.const [])
  exact appendList_poly hHead hTail

private theorem sec5GenReserve1_poly :
    ComputableInPolyTime sec5GenReserve1 encPMRInstance (encList (encList encNat)) := by
  unfold sec5GenReserve1
  have hnB : ComputableInPolyTime (fun I : PMRInstance => I.initial.length)
      encPMRInstance encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr1 := mul3_poly hnB
  have hr2 := ComputableInPolyTime.binary_add' hr1 (.const 1)
  have hHead : ComputableInPolyTime
      (fun I : PMRInstance => [[3 * I.initial.length, 3 * I.initial.length + 1]])
      encPMRInstance (encList (encList encNat)) :=
    consList_poly (list2_poly hr1 hr2) (.const [])
  have hRng : ComputableInPolyTime (fun I : PMRInstance => List.range I.initial.length)
      encPMRInstance (encList encNat) := range_nat_poly (by fun_prop)
  have hTail : ComputableInPolyTime
      (fun I : PMRInstance =>
        (List.range I.initial.length).flatMap fun i =>
          (List.range I.initial.length).flatMap fun j =>
            if j = I.target.getD i 0 then []
            else [[3 * i, 3 * i + 1], [3 * i, 3 * j + 2], [3 * i + 1, 3 * j + 2]])
      encPMRInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hRng ?_
    have hRng2 : ComputableInPolyTime (fun p : PMRInstance × ℕ => List.range p.1.initial.length)
        (encPair encPMRInstance encNat) (encList encNat) := range_nat_poly (by fun_prop)
    refine ComputableInPolyTime.flatMapWithInput hRng2 ?_
    let encQ := encPair (encPair encPMRInstance encNat) encNat
    have hi : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.2) encQ encNat := by
      fun_prop
    have hj : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
    have hTgt : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.1.target.getD q.1.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hi
    have ha := mul3_poly hi
    have haB := ComputableInPolyTime.binary_add' ha (.const 1)
    have hb := ComputableInPolyTime.binary_add' (mul3_poly hj) (.const 2)
    have hExtra : ComputableInPolyTime
        (fun q : (PMRInstance × ℕ) × ℕ =>
          [[3 * q.1.2, 3 * q.1.2 + 1], [3 * q.1.2, 3 * q.2 + 2], [3 * q.1.2 + 1, 3 * q.2 + 2]])
        encQ (encList (encList encNat)) :=
      consList_poly (list2_poly ha haB)
        (consList_poly (list2_poly ha hb)
          (consList_poly (list2_poly haB hb) (.const [])))
    exact (ComputableInPolyTime.ite (hj.decide_eq' hTgt) (.const []) hExtra).of_enc_eq fun _ => by
      simp
  exact appendList_poly hHead hTail

private theorem sec5GenReserve2_poly :
    ComputableInPolyTime (fun I : PMRInstance => sec5GenReserve2 I.initial.length)
      encPMRInstance (encList (encList encNat)) := by
  unfold sec5GenReserve2
  have hnB : ComputableInPolyTime (fun I : PMRInstance => I.initial.length)
      encPMRInstance encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr1 := mul3_poly hnB
  have hr2 := ComputableInPolyTime.binary_add' hr1 (.const 1)
  have hr3 := ComputableInPolyTime.binary_add' hr1 (.const 2)
  have hr4 := ComputableInPolyTime.binary_add' hr1 (.const 3)
  exact consList_poly (list2_poly hr3 hr4)
    (consList_poly (consList_poly hr1 (.const []))
      (consList_poly (consList_poly hr2 (.const [])) (.const [])))

private theorem sec5OwnerOfB_poly :
    ComputableInPolyTime (fun p : PMRInstance × ℕ => sec5OwnerOfB p.1 p.2)
      (encPair encPMRInstance encNat) encNat := by
  let encP := encPair encPMRInstance encNat
  unfold sec5OwnerOfB
  have hRng : ComputableInPolyTime (fun p : PMRInstance × ℕ => List.range p.1.initial.length)
      encP (encList encNat) := range_nat_poly (by fun_prop)
  have hFind : ComputableInPolyTime
      (fun p : PMRInstance × ℕ =>
        (List.range p.1.initial.length).find? fun i => decide (p.1.initial.getD i 0 = p.2))
      encP (encOption encNat) := by
    refine ComputableInPolyTime.findWithInput hRng ?_
    let encQ := encPair encP encNat
    have hi : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.2) encQ encNat := by
      fun_prop
    have hj : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.2) encQ encNat := by
      fun_prop
    have hGet : ComputableInPolyTime (fun q : (PMRInstance × ℕ) × ℕ => q.1.1.initial.getD q.2 0)
        encQ encNat := ComputableInPolyTime.listGetD_binary 0 (by fun_prop) hi
    exact hGet.decide_eq' hj
  have hGetD := ComputableInPolyTime.optionGetDWithInput hFind (.const 0)
  exact ComputableInPolyTime.binary_add' (.const 1) hGetD

private theorem sec5InitialOwner_poly :
    ComputableInPolyTime sec5InitialOwner encPMRInstance (encList encNat) := by
  unfold sec5InitialOwner
  have hRng : ComputableInPolyTime (fun I : PMRInstance => List.range I.initial.length)
      encPMRInstance (encList encNat) := range_nat_poly (by fun_prop)
  have hHead : ComputableInPolyTime
      (fun I : PMRInstance =>
        (List.range I.initial.length).flatMap fun k => [1 + k, 1 + k, sec5OwnerOfB I k])
      encPMRInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hRng ?_
    let encP := encPair encPMRInstance encNat
    have hk : ComputableInPolyTime (fun p : PMRInstance × ℕ => p.2) encP encNat := by fun_prop
    have hk1 := ComputableInPolyTime.binary_add' (.const 1) hk
    exact list3_poly hk1 hk1 sec5OwnerOfB_poly
  have hnB : ComputableInPolyTime (fun I : PMRInstance => I.initial.length)
      encPMRInstance encNat := ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hn1 := ComputableInPolyTime.binary_add' hnB (.const 1)
  have hn2 := ComputableInPolyTime.binary_add' hnB (.const 2)
  have hTail : ComputableInPolyTime
      (fun I : PMRInstance =>
        [I.initial.length + 1, I.initial.length + 1, I.initial.length + 2, I.initial.length + 2])
      encPMRInstance (encList encNat) :=
    consList_poly hn1 (list3_poly hn1 hn2 hn2)
  exact appendList_poly hHead hTail

private theorem buildSection5Inst_poly :
    ComputableInPolyTime buildSection5Inst encPMRInstance encMonotoneBinaryInstance := by
  unfold buildSection5Inst
  have hRng : ComputableInPolyTime (fun I : PMRInstance => List.range I.initial.length)
      encPMRInstance (encList encNat) := range_nat_poly (by fun_prop)
  have hAgents := ComputableInPolyTime.mapWithInput hRng sec5GenAgent_poly
  have hRes : ComputableInPolyTime
      (fun I : PMRInstance => [sec5GenReserve1 I, sec5GenReserve2 I.initial.length])
      encPMRInstance (encList (encList (encList encNat))) :=
    consList_poly sec5GenReserve1_poly
      (consList_poly sec5GenReserve2_poly (.const []))
  have hGens := consList_poly sec5Gen0_poly (appendList_poly hAgents hRes)
  have hmk : ComputableInPolyTime
      (fun p : List (List (List ℕ)) × List ℕ × ℕ => MonotoneBinaryInstance.mk p.1 p.2.1 p.2.2)
      (encPair (encList (encList (encList encNat))) (encPair (encList encNat) encNat))
      encMonotoneBinaryInstance := by
    fun_prop
  exact (hmk.comp (hGens.prod (sec5InitialOwner_poly.prod (.const 0)))).of_enc_eq fun _ => rfl

/-- **Polynomial-time computability of the Section 5 reduction `pmrToEF1`**. -/
theorem computableInPolyTime_pmrToEF1 :
    ComputableInPolyTime pmrToEF1 encPMRInstance encMonotoneBinaryInstance := by
  unfold pmrToEF1
  exact ComputableInPolyTime.ite PMRInstance.checkValid_polyTime buildSection5Inst_poly (.const _)

end Papers.arxiv_2410_14421
