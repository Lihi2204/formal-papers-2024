module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rao Li, "An Algorithm for the Longest
   Common Subsequence and Substring Problem for Multiple Strings", arXiv:2411.09472,
   https://arxiv.org/abs/2411.09472. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_09472.Algorithm
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Time and Space Complexity of Algorithm A and Non-Vacuity Witnesses

This module formalizes the complexity claims at the end of Section 3 of Rao Li, *An Algorithm for
the Longest Common Subsequence and Substring Problem for Multiple Strings* (`arXiv:2411.09472`,
`main.tex`:473–475), and records concrete intended-domain ground witnesses confirming non-vacuity
of all claims and algorithms.

## Cost Model (`Cslib.Algorithms.Lean.TimeM ℕ`)

We instrument Algorithm A using `Cslib.Algorithms.Lean.TimeM ℕ`:

1. **Step 1 (table initialization)**: `tableSize X Y = ∏ u, (mᵤ + 1) * ∏ v, (nᵥ + 1)` ticks (one
   write per array cell).
2. **Steps 2–3 (inner loop body)**: for each of the `posSize X Y = ∏ u, mᵤ * ∏ v, nᵥ` iterations:
   - `t` ticks to test `y[1, τ₁] = ... = y[t, τₜ]`;
   - if not all equal, `1` tick to write `0` and check `maxLength`;
   - otherwise, `s` ticks to compare `x[1, θ₁], ..., x[s, θₛ]` against `σ` and form the
     predecessor index, plus `1` tick for the table lookup, table write, and `maxLength` update.
   Thus every inner-loop step costs at most `s + t + 1` ticks.
3. **Step 4 (substring extraction)**: `st.maxLength` ticks to extract the output slice of `Y₁`.

## Main results

- `algATimed_ret`, `algATimed_correct`: the timed implementation returns `algA X Y ht` and solves
  the `(s, t)`-LCSS problem.
- `algA_space_eq`, `algA_space_le`, `algA_space_isBigO`: the dynamic-programming array has exact
  size `∏ u, (mᵤ + 1) * ∏ v, (nᵥ + 1)`, bounded by `2 ^ (s + t) * ∏ u, mᵤ * ∏ v, nᵥ` on nonempty
  strings, hence `O(m₁ ⋯ mₛ n₁ ⋯ nₜ)` for fixed `s, t`.
- `algATimed_time_le`, `algATimed_time_isBigO`: the running time is bounded by
  `(2 ^ (s + t) + s + t + 2) * ∏ u, mᵤ * ∏ v, nᵥ` on nonempty strings, hence
  `O(m₁ ⋯ mₛ n₁ ⋯ nₜ)` for fixed `s, t`.
- `witness_main_nonvacuous`: a concrete non-degenerate `(2, 2)` instance simultaneously witnessing
  Claims 1–5 and Algorithm A (producing `[1, 2]`, a non-contiguous subsequence of `X₁ = [1, 0, 2]`).
-/

public section

namespace Papers.arxiv_2411_09472

open Cslib.Algorithms.Lean

section TimedAlgorithm

variable {α : Type*} [DecidableEq α] {s t : ℕ}

/-- Timed Step 1 of Algorithm A: initializes the `(m₁ + 1) × ... × (nₜ + 1)` table, charging
`tableSize X Y` ticks. -/
@[expose] def algAInitTimed (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    TimeM ℕ (AlgAState X Y) := do
  TimeM.tick (tableSize X Y)
  pure (algAInit X Y ht)

/-- Timed inner-loop body of Algorithm A at cell `p : PosIdx X Y`: charges `t` ticks to check
equality of `y[v, jᵥ]`, `s` ticks when comparing `x[u, iᵤ]` against `σ`, and `1` tick for the
table update and `maxLength` check. -/
@[expose] def algAStepTimed (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (st : AlgAState X Y) (p : PosIdx X Y) : TimeM ℕ (AlgAState X Y) := do
  let σ := (Y ⟨0, ht⟩)[p.2 ⟨0, ht⟩]
  TimeM.tick t
  if (List.finRange t).all (fun v ↦ decide ((Y v)[p.2 v] = σ)) then
    TimeM.tick s
    TimeM.tick 1
    pure (algAStep X Y ht st p)
  else
    TimeM.tick 1
    pure (algAStep X Y ht st p)

/-- Run a timed fold over a list of cells `L`. -/
@[expose] def foldlTimed {σ β : Type*} (f : σ → β → TimeM ℕ σ) :
    σ → List β → TimeM ℕ σ
  | acc, [] => pure acc
  | acc, b :: bs => do
    let acc' ← f acc b
    foldlTimed f acc' bs

/-- Timed loop phase of Algorithm A (`main.tex`:415–468). -/
@[expose] def algARunTimed (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    TimeM ℕ (AlgAState X Y) := do
  let st0 ← algAInitTimed X Y ht
  foldlTimed (algAStepTimed X Y ht) st0 (lexPosIdx X Y)

/-- Full `TimeM ℕ`-instrumented **Algorithm A** (`main.tex`:414–471), including initialization,
nested loops, and Step 4 substring extraction. -/
@[expose] def algATimed (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    TimeM ℕ (List α) :=
  let r := algARunTimed X Y ht
  let st := r.ret
  ⟨(Y ⟨0, ht⟩).extract (st.lastIndexOnY1 - st.maxLength) st.lastIndexOnY1,
    r.time + st.maxLength⟩

private theorem algAStepTimed_ret (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (st : AlgAState X Y) (p : PosIdx X Y) :
    (algAStepTimed X Y ht st p).ret = algAStep X Y ht st p := by
  unfold algAStepTimed
  simp only [TimeM.ret_bind]
  split_ifs <;> simp

private theorem algAStepTimed_time_le (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (st : AlgAState X Y) (p : PosIdx X Y) :
    (algAStepTimed X Y ht st p).time ≤ s + t + 1 := by
  unfold algAStepTimed
  simp only [TimeM.time_bind, TimeM.time_tick]
  split_ifs
  · simp; omega
  · simp

private theorem foldlTimed_ret {σ β : Type*} (f : σ → β → TimeM ℕ σ) (g : σ → β → σ)
    (hfg : ∀ acc b, (f acc b).ret = g acc b) :
    ∀ (acc : σ) (L : List β), (foldlTimed f acc L).ret = L.foldl g acc
  | _, [] => rfl
  | acc, b :: bs => by
    simp only [foldlTimed, TimeM.ret_bind, List.foldl_cons, hfg]
    exact foldlTimed_ret f g hfg (g acc b) bs

private theorem foldlTimed_time_le {σ β : Type*} (f : σ → β → TimeM ℕ σ) (C : ℕ)
    (hC : ∀ acc b, (f acc b).time ≤ C) :
    ∀ (acc : σ) (L : List β), (foldlTimed f acc L).time ≤ L.length * C
  | _, [] => by simp [foldlTimed]
  | acc, b :: bs => by
    simp only [foldlTimed, TimeM.time_bind, List.length_cons]
    have h1 := hC acc b
    have h2 := foldlTimed_time_le f C hC (f acc b).ret bs
    rw [Nat.succ_mul]
    omega

/-- The return value of `algARunTimed` equals `algARun`. -/
theorem algARunTimed_ret (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    (algARunTimed X Y ht).ret = algARun X Y ht := by
  simp only [algARunTimed, TimeM.ret_bind]
  have hinit : (algAInitTimed X Y ht).ret = algAInit X Y ht := rfl
  rw [hinit]
  exact foldlTimed_ret (algAStepTimed X Y ht) (algAStep X Y ht)
    (algAStepTimed_ret X Y ht) (algAInit X Y ht) (lexPosIdx X Y)

/-- The return value of `algATimed` equals `algA`. -/
theorem algATimed_ret (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    (algATimed X Y ht).ret = algA X Y ht := by
  unfold algATimed
  dsimp only
  rw [algARunTimed_ret, algA_eq_extract]

/-- **Correctness of timed Algorithm A**: `(algATimed X Y ht).ret` is a longest common
subsequence of `X₁, ..., Xₛ` and substring of `Y₁, ..., Yₜ`. -/
theorem algATimed_correct (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    IsLongestCommonSubseqSubstr X Y (algATimed X Y ht).ret := by
  rw [algATimed_ret]
  exact algA_correct X Y ht

end TimedAlgorithm

section ComplexityBounds

variable {α : Type*} {s t : ℕ}

private theorem prod_add_one_le_two_pow_mul_prod {k : ℕ} (d : Fin k → ℕ)
    (hd : ∀ u : Fin k, 0 < d u) :
    (∏ u : Fin k, (d u + 1)) ≤ 2 ^ k * (∏ u : Fin k, d u) := by
  have hle : (∏ u : Fin k, (d u + 1)) ≤ ∏ u : Fin k, (2 * d u) :=
    Finset.prod_le_prod fun u _ ↦ by have := hd u; omega
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private theorem le_prod_of_pos {k : ℕ} (d : Fin k → ℕ) (hd : ∀ u : Fin k, 0 < d u) (u₀ : Fin k) :
    d u₀ ≤ ∏ u : Fin k, d u := by
  have hsplit := Finset.mul_prod_erase Finset.univ d (Finset.mem_univ u₀)
  have hpos : 0 < ∏ u ∈ Finset.univ.erase u₀, d u :=
    Finset.prod_pos fun u _ ↦ hd u
  have hle : d u₀ * 1 ≤ d u₀ * ∏ u ∈ Finset.univ.erase u₀, d u :=
    Nat.mul_le_mul_left (d u₀) hpos
  simpa [hsplit] using hle

/-- Exact bound comparing `tableSize X Y` to `posSize X Y` on nonempty input strings:
`∏ (mᵤ + 1) * ∏ (nᵥ + 1) ≤ 2 ^ (s + t) * ∏ mᵤ * ∏ nᵥ`. -/
theorem tableSize_le_two_pow_mul_posSize (X : Fin s → List α) (Y : Fin t → List α)
    (hX : ∀ u : Fin s, 0 < (X u).length) (hY : ∀ v : Fin t, 0 < (Y v).length) :
    tableSize X Y ≤ 2 ^ (s + t) * posSize X Y := by
  rw [tableSize_eq_prod, posSize_eq_prod, pow_add]
  have h1 := prod_add_one_le_two_pow_mul_prod (fun u ↦ (X u).length) hX
  have h2 := prod_add_one_le_two_pow_mul_prod (fun v ↦ (Y v).length) hY
  have hmul := Nat.mul_le_mul h1 h2
  calc (∏ u : Fin s, ((X u).length + 1)) * (∏ v : Fin t, ((Y v).length + 1))
      ≤ (2 ^ s * ∏ u : Fin s, (X u).length) * (2 ^ t * ∏ v : Fin t, (Y v).length) := hmul
    _ = 2 ^ s * 2 ^ t * ((∏ u : Fin s, (X u).length) * (∏ v : Fin t, (Y v).length)) := by
        simp [mul_assoc, mul_left_comm]

/-- **Space complexity of Algorithm A** (exact array size, `main.tex`:474–475): the flat array
backing `W` has exact size `(∏ u, (mᵤ + 1)) * (∏ v, (nᵥ + 1))`. -/
theorem algA_space_eq [DecidableEq α] (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t) :
    (algARun X Y ht).table.toArray.size =
      (∏ u : Fin s, ((X u).length + 1)) * (∏ v : Fin t, ((Y v).length + 1)) := by
  rw [Vector.size_toArray, tableSize_eq_prod]

/-- **Space complexity bound of Algorithm A** (`main.tex`:474–475): on nonempty input strings,
the table array size is at most `2 ^ (s + t) * (m₁ * ... * mₛ * n₁ * ... * nₜ)`. -/
theorem algA_space_le [DecidableEq α] (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (hX : ∀ u : Fin s, 0 < (X u).length) (hY : ∀ v : Fin t, 0 < (Y v).length) :
    (algARun X Y ht).table.toArray.size ≤
      2 ^ (s + t) * ((∏ u : Fin s, (X u).length) * (∏ v : Fin t, (Y v).length)) := by
  rw [Vector.size_toArray, ← posSize_eq_prod]
  exact tableSize_le_two_pow_mul_posSize X Y hX hY

/-- Fine-grained time upper bound for `algATimed` valid for all string lengths (including empty
strings): `time ≤ tableSize + posSize * (s + t + 1) + n₁`. -/
theorem algATimed_time_le_general [DecidableEq α] (X : Fin s → List α) (Y : Fin t → List α)
    (ht : 0 < t) :
    (algATimed X Y ht).time ≤
      tableSize X Y + posSize X Y * (s + t + 1) + (Y ⟨0, ht⟩).length := by
  have hrun : (algARunTimed X Y ht).time ≤ tableSize X Y + posSize X Y * (s + t + 1) := by
    simp only [algARunTimed, TimeM.time_bind]
    have hinit : (algAInitTimed X Y ht).time = tableSize X Y := by
      simp [algAInitTimed]
    have hret : (algAInitTimed X Y ht).ret = algAInit X Y ht := rfl
    rw [hinit, hret]
    have hfold := foldlTimed_time_le (algAStepTimed X Y ht) (s + t + 1)
      (algAStepTimed_time_le X Y ht) (algAInit X Y ht) (lexPosIdx X Y)
    rw [length_lexPosIdx] at hfold
    omega
  have hmax : (algARun X Y ht).maxLength ≤ (Y ⟨0, ht⟩).length := by
    rw [algARun_maxLength_eq, ← algA_length_eq X Y ht]
    exact (algA_correct X Y ht).admissible.length_le_right ⟨0, ht⟩
  unfold algATimed
  dsimp only
  rw [algARunTimed_ret]
  omega

/-- **Time complexity bound of Algorithm A** (`main.tex`:473–474): on nonempty input strings,
the running time of `algATimed` is at most
`(2 ^ (s + t) + s + t + 2) * (m₁ * ... * mₛ * n₁ * ... * nₜ)`. -/
theorem algATimed_time_le [DecidableEq α] (X : Fin s → List α) (Y : Fin t → List α) (ht : 0 < t)
    (hX : ∀ u : Fin s, 0 < (X u).length) (hY : ∀ v : Fin t, 0 < (Y v).length) :
    (algATimed X Y ht).time ≤
      (2 ^ (s + t) + s + t + 2) * ((∏ u : Fin s, (X u).length) * (∏ v : Fin t, (Y v).length)) := by
  have hgen := algATimed_time_le_general X Y ht
  have htab := tableSize_le_two_pow_mul_posSize X Y hX hY
  have hn1 : (Y ⟨0, ht⟩).length ≤ posSize X Y := by
    rw [posSize_eq_prod]
    have h1 : 1 ≤ ∏ u : Fin s, (X u).length := Finset.prod_pos fun u _ ↦ hX u
    have h2 : (Y ⟨0, ht⟩).length ≤ ∏ v : Fin t, (Y v).length :=
      le_prod_of_pos (fun v ↦ (Y v).length) hY ⟨0, ht⟩
    calc (Y ⟨0, ht⟩).length = 1 * (Y ⟨0, ht⟩).length := (one_mul _).symm
      _ ≤ (∏ u : Fin s, (X u).length) * (∏ v : Fin t, (Y v).length) := Nat.mul_le_mul h1 h2
  rw [← posSize_eq_prod]
  calc (algATimed X Y ht).time
      ≤ tableSize X Y + posSize X Y * (s + t + 1) + (Y ⟨0, ht⟩).length := hgen
    _ ≤ 2 ^ (s + t) * posSize X Y + posSize X Y * (s + t + 1) + posSize X Y := by omega
    _ = (2 ^ (s + t) + s + t + 2) * posSize X Y := by
        rw [Nat.mul_comm (posSize X Y) (s + t + 1)]
        simp only [Nat.add_mul, Nat.one_mul]
        omega

/-- **Asymptotic time complexity `O(m₁ ⋯ mₛ n₁ ⋯ nₜ)`** (`main.tex`:473–474) for fixed `s, t`
(`t > 0`) over all nonempty string tuples. -/
theorem algATimed_time_isBigO (α : Type*) [DecidableEq α] (s t : ℕ) (ht : 0 < t) :
    (fun xy : (Fin s → List α) × (Fin t → List α) ↦ ((algATimed xy.1 xy.2 ht).time : ℝ))
      =O[Filter.principal
        {xy | (∀ u : Fin s, 0 < (xy.1 u).length) ∧ (∀ v : Fin t, 0 < (xy.2 v).length)}]
    (fun xy ↦ (((∏ u : Fin s, (xy.1 u).length) * (∏ v : Fin t, (xy.2 v).length) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((2 ^ (s + t) + s + t + 2 : ℕ) : ℝ), Filter.eventually_principal.mpr ?_⟩
  rintro ⟨X, Y⟩ ⟨hX, hY⟩
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast algATimed_time_le X Y ht hX hY

/-- **Asymptotic space complexity `O(m₁ ⋯ mₛ n₁ ⋯ nₜ)`** (`main.tex`:474–475) for fixed `s, t`
(`t > 0`) over all nonempty string tuples. -/
theorem algA_space_isBigO (α : Type*) [DecidableEq α] (s t : ℕ) (ht : 0 < t) :
    (fun xy : (Fin s → List α) × (Fin t → List α) ↦
      ((algARun xy.1 xy.2 ht).table.toArray.size : ℝ))
      =O[Filter.principal
        {xy | (∀ u : Fin s, 0 < (xy.1 u).length) ∧ (∀ v : Fin t, 0 < (xy.2 v).length)}]
    (fun xy ↦ (((∏ u : Fin s, (xy.1 u).length) * (∏ v : Fin t, (xy.2 v).length) : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((2 ^ (s + t) : ℕ) : ℝ), Filter.eventually_principal.mpr ?_⟩
  rintro ⟨X, Y⟩ ⟨hX, hY⟩
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast algA_space_le X Y ht hX hY

end ComplexityBounds

section GroundWitnesses

/-- Non-degenerate `(2, 2)` witness `X₁ = [1, 0, 2]`, `X₂ = [2, 1, 2]` (where `[1, 2]` is a
non-contiguous subsequence of `X₁`). -/
@[expose] def witnessX : Fin 2 → List ℕ := ![[1, 0, 2], [2, 1, 2]]

/-- Non-degenerate `(2, 2)` witness `Y₁ = [0, 1, 2]`, `Y₂ = [1, 2]`. -/
@[expose] def witnessY : Fin 2 → List ℕ := ![[0, 1, 2], [1, 2]]

/-- **Joint intended-domain non-vacuity witness**: on the non-degenerate `(2, 2)` instance
`X = ![[1, 0, 2], [2, 1, 2]]`, `Y = ![[0, 1, 2], [1, 2]]`:
1. All input strings are nonempty (`m₁ = m₂ = n₁ = 3`, `n₂ = 2`).
2. `algA` and `algATimed` return `[1, 2]`, which is a longest common subsequence of `X₁, X₂`
   (and not a substring of `X₁`) and substring of `Y₁, Y₂`, with `lcssLength = 2`.
3. The hypotheses of Claims 1, 2, 3, 4, and 5 are each simultaneously inhabited on `witnessX` and
   `witnessY`. -/
theorem witness_main_nonvacuous :
    (∀ u : Fin 2, 0 < (witnessX u).length) ∧
    (∀ v : Fin 2, 0 < (witnessY v).length) ∧
    algA witnessX witnessY (by omega) = [1, 2] ∧
    (algATimed witnessX witnessY (by omega)).ret = [1, 2] ∧
    IsLongestCommonSubseqSubstr witnessX witnessY [1, 2] ∧
    lcssLength witnessX witnessY (by omega) = 2 ∧
    ¬ ([1, 2] <:+: witnessX 0) ∧
    (∃ (i : (u : Fin 2) → Fin (witnessX u).length) (j : (v : Fin 2) → Fin (witnessY v).length),
      (∃ v₁ v₂ : Fin 2, (witnessY v₁)[j v₁] ≠ (witnessY v₂)[j v₂]) ∧
      suffixLcss witnessX witnessY (by omega)
        (fun u ↦ (i u).val + 1) (fun v ↦ (j v).val + 1) = []) ∧
    (∃ (i : (u : Fin 2) → Fin (witnessX u).length) (j : (v : Fin 2) → Fin (witnessY v).length)
      (u₁ : ℕ), (∀ v : Fin 2, (witnessY v)[j v] = u₁) ∧ (∀ u : Fin 2, (witnessX u)[i u] = u₁)) ∧
    (∃ (i : (u : Fin 2) → Fin (witnessX u).length) (j : (v : Fin 2) → Fin (witnessY v).length)
      (v₁ : ℕ), (∀ v : Fin 2, (witnessY v)[j v] = v₁) ∧ (∀ u : Fin 2, (witnessX u)[i u] ≠ v₁)) ∧
    (∃ (i : (u : Fin 2) → Fin (witnessX u).length) (j : (v : Fin 2) → Fin (witnessY v).length)
      (w₁ : ℕ), (∀ v : Fin 2, (witnessY v)[j v] = w₁) ∧
        (∀ u : Fin 2, u.val < 1 → (witnessX u)[i u] ≠ w₁) ∧
        (∀ u : Fin 2, 1 ≤ u.val → (witnessX u)[i u] = w₁)) := by
  have hadm12 : IsCommonSubseqSubstr witnessX witnessY [1, 2] := by
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u
      · exact List.Sublist.cons_cons 1 (List.Sublist.cons 0 (List.Sublist.refl [2]))
      · exact List.Sublist.cons 2 (List.Sublist.refl [1, 2])
    · fin_cases v
      · exact ⟨[0], [], rfl⟩
      · exact ⟨[], [], rfl⟩
  have hcorrAlg := algA_correct witnessX witnessY (by omega)
  have halg : algA witnessX witnessY (by omega) = [1, 2] := by
    have hge : 2 ≤ (algA witnessX witnessY (by omega)).length := hcorrAlg.maximal [1, 2] hadm12
    rcases hcorrAlg.admissible.is_infix 1 with ⟨p, q, hpq⟩
    have hlen : p.length + (algA witnessX witnessY (by omega)).length + q.length = 2 := by
      have h := congrArg List.length hpq
      simp only [List.length_append] at h
      exact h
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hp, hq, List.nil_append, List.append_nil] at hpq
    exact hpq
  have hcorr : IsLongestCommonSubseqSubstr witnessX witnessY [1, 2] := by
    simpa [halg] using hcorrAlg
  refine ⟨by decide, by decide, halg, ?_, hcorr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [algATimed_ret, halg]
  · exact (hcorr.length_eq (by omega)).symm
  · rintro ⟨p, q, hpq⟩
    cases p with
    | nil =>
      change [1, 2] ++ q = [1, 0, 2] at hpq
      simp at hpq
    | cons a p' =>
      cases p' with
      | nil =>
        change a :: ([1, 2] ++ q) = [1, 0, 2] at hpq
        simp at hpq
      | cons b p'' =>
        have hlen := congrArg List.length hpq
        change (a :: b :: p'' ++ [1, 2] ++ q).length = ([1, 0, 2] : List ℕ).length at hlen
        simp at hlen
        omega
  · refine ⟨fun u ↦ ⟨0, by fin_cases u <;> decide⟩,
      fun v ↦ ⟨0, by fin_cases v <;> decide⟩, ⟨0, 1, by decide⟩,
      claim1 witnessX witnessY (by omega) _ _ ⟨0, 1, by decide⟩⟩
  · refine ⟨fun u ↦ ⟨2, by fin_cases u <;> decide⟩,
      fun v ↦ Fin.last ((witnessY v).length - 1) |>.cast (by fin_cases v <;> decide),
      2, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u; fin_cases u <;> decide
  · refine ⟨fun u ↦ Fin.cases ⟨1, by decide⟩ (fun v ↦ ⟨0, by fin_cases v; decide⟩) u,
      fun v ↦ Fin.cases ⟨1, by decide⟩ (fun w ↦ ⟨0, by fin_cases w; decide⟩) v,
      1, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u; fin_cases u <;> decide
  · refine ⟨fun u ↦ ⟨1, by fin_cases u <;> decide⟩,
      fun v ↦ Fin.cases ⟨1, by decide⟩ (fun w ↦ ⟨0, by fin_cases w; decide⟩) v,
      1, ?_, ?_, ?_⟩
    · intro v; fin_cases v <;> decide
    · intro u hu; fin_cases u
      · decide
      · exact absurd hu (by decide)
    · intro u hu; fin_cases u
      · exact absurd hu (by decide)
      · decide

end GroundWitnesses

end Papers.arxiv_2411_09472
