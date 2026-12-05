module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2409_14559.Periodicity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Example `ex:ababa` and Cover Arrays of Fibonacci Strings (`arXiv:2409.14559`)

Formalizes Section 4.1 (`main.tex:337-385`) of Jakub Radoszewski and Wiktor Zuba,
*"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`):

* **Example `\label{ex:ababa}`** (`main.tex:340-342`): for
  `T = a^(2m) b a^(3m) b a^(2m)` (`m ≥ 1`), proves the exact cover-array values
  `Cov_T[6m + 2 + k] = 3m + 1 + k` (`0 ≤ k ≤ m`, all proper covers), proves that prefixes of
  length `2m + 1 ≤ ℓ ≤ 6m + 1` are aperiodic, and provides a public disproof
  (`ex_ababa_aperiodic_disproof`) of the literal statement that all prefixes of length at least
  `2m + 1` are aperiodic (every prefix of length `6m + 2 ≤ ℓ ≤ 7m + 2` has period `3m + 1` with
  `2(3m + 1) ≤ ℓ`).
* **Theorem `\label{thm:fib}`** (`main.tex:350-359`): full recursive characterization of the
  cover array `Cov_Fib[ℓ]` of the infinite Fibonacci string `Fib` (and every finite `Fib_m`).
* **Corollary `\label{cor}`** (`main.tex:379-381`): exact count (hence `Θ(m)`) of distinct values
  in `Cov_{Fib_m}` and of superprimitive prefixes of `Fib_m`, and the non-consecutiveness property
  `Cov_{Fib_m}[ℓ] + 1 ≠ Cov_{Fib_m}[ℓ + 1]` for all `ℓ ∈ [5 .. F_m)`.

## Main definitions

* `Papers.arxiv_2409_14559.ababaWord`: the string `a^(2m) b a^(3m) b a^(2m)` of Example 1.
* `Papers.arxiv_2409_14559.fibWord`, `fibLen`, `infFib`, `infFibPrefix`: finite and infinite
  Fibonacci strings (`Fib_0 = b`, `Fib_1 = a`, `Fib_m = Fib_{m-1} Fib_{m-2}`).

## Main results

* `Papers.arxiv_2409_14559.ex_ababa_aperiodic_disproof`: refutation of literal aperiodicity
  claim on `[6m + 2 .. 7m + 2]` in Example `\label{ex:ababa}`.
* `Papers.arxiv_2409_14559.ex_ababa_aperiodic_prefixes`, `ex_ababa_coverArray`: exact
  periodicity and cover-array values for Example `\label{ex:ababa}`.
* `Papers.arxiv_2409_14559.fib_coverArray_theorem`: Theorem `\label{thm:fib}`.
* `Papers.arxiv_2409_14559.fib_coverArray_distinct_values_bounds`,
  `fib_superprimitive_prefixes_bounds`, `fib_coverArray_no_consecutive`: Corollary `\label{cor}`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod minPeriod isPeriod_minPeriod minPeriod_pos
  minPeriod_le_of_isPeriod)

/-! ## Border-Cover Transfer Helper -/

/-- If `C` is a cover of `T`, `B` is a border of `T`, and `|C| ≤ |B|`, then `C` is a cover of
`B`. -/
theorem IsCover.of_isBorder_of_length_le {α : Type*} {C B T : List α}
    (hC : IsCover C T) (hB : IsBorder B T) (hle : C.length ≤ B.length) :
    IsCover C B := by
  have hTpos : 0 < T.length := Nat.lt_of_lt_of_le hC.pos (hle.trans hB.length_le)
  have hC_suf_B : C <:+ B := by
    have hCs : C <:+ T := hC.isSuffix hTpos
    have hBs : B <:+ T := hB.2
    rw [List.suffix_iff_eq_drop] at hCs hBs ⊢
    conv_rhs => rw [hBs]
    rw [List.drop_drop, List.length_drop,
      show T.length - B.length + (T.length - (T.length - B.length) - C.length) =
        T.length - C.length by have := hB.length_le; omega, ← hCs]
  have hB_pref : B = T.take B.length := List.prefix_iff_eq_take.mp hB.1
  refine ⟨hC.pos, fun p hp ↦ ?_⟩
  by_cases htail : B.length - C.length ≤ p
  · exact ⟨B.length - C.length, (occursAt_sub_iff hle).mpr hC_suf_B, htail, by omega⟩
  · obtain ⟨i, hi_occ, hi_le, hi_gt⟩ := hC.2 p (Nat.lt_of_lt_of_le hp hB.length_le)
    refine ⟨i, ?_, hi_le, hi_gt⟩
    rw [hB_pref]
    exact hi_occ.to_take (by omega)

/-! ## Example `\label{ex:ababa}` (`main.tex:340-342`) -/

/-- The binary string `T = a^(2m) b a^(3m) b a^(2m)` from Example `\label{ex:ababa}`
(`true` represents `a` and `false` represents `b`). -/
@[expose] def ababaWord (m : ℕ) : List Bool :=
  List.replicate (2 * m) true ++ [false] ++ List.replicate (3 * m) true ++
    [false] ++ List.replicate (2 * m) true

@[simp]
theorem length_ababaWord (m : ℕ) : (ababaWord m).length = 7 * m + 2 := by
  simp [ababaWord]; omega

theorem getElem_ababaWord {m i : ℕ} (hi : i < (ababaWord m).length) :
    (ababaWord m)[i]'hi = decide (i ≠ 2 * m ∧ i ≠ 5 * m + 1) := by
  rw [length_ababaWord] at hi
  simp only [ababaWord]
  by_cases h1 : i < 2 * m
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
    simp; omega
  · by_cases h2 : i = 2 * m
    · subst h2
      rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
        List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
      simp
    · by_cases h3 : i < 5 * m + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp; omega
      · by_cases h4 : i = 5 * m + 1
        · subst h4
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
          simp; omega

/-- Every prefix of `ababaWord m` of length `ℓ ∈ [6m + 2, 7m + 2]` has period `3m + 1`. -/
theorem ex_ababa_prefix_isPeriod {m ℓ : ℕ} (hℓ : ℓ ≤ 7 * m + 2) :
    IsPeriod ((ababaWord m).take ℓ) (3 * m + 1) := by
  intro i hi
  have htake_len : ((ababaWord m).take ℓ).length = ℓ := by
    rw [List.length_take, length_ababaWord, Nat.min_eq_left hℓ]
  rw [htake_len] at hi
  simp only [List.getElem_take]
  rw [getElem_ababaWord (by rw [length_ababaWord]; omega),
      getElem_ababaWord (by rw [length_ababaWord]; omega)]
  by_cases h : i = 2 * m
  · subst h; simp; omega
  · have h1 : decide (i ≠ 2 * m ∧ i ≠ 5 * m + 1) = true := by simp; omega
    have h2 : decide (i + (3 * m + 1) ≠ 2 * m ∧ i + (3 * m + 1) ≠ 5 * m + 1) = true := by
      simp; omega
    rw [h1, h2]

/-- Disproof of the literal claim in Example `\label{ex:ababa}` (`main.tex:340-342`) that all
prefixes of `T = a^(2m) b a^(3m) b a^(2m)` of length at least `2m + 1` are aperiodic: for every
`m ≥ 1` and every `ℓ ∈ [6m + 2, 7m + 2]`, the prefix `T[0 .. ℓ)` is periodic with period
`3m + 1` (`2(3m + 1) ≤ ℓ`). -/
theorem ex_ababa_aperiodic_disproof {m ℓ : ℕ} (hm : 1 ≤ m)
    (hlo : 6 * m + 2 ≤ ℓ) (hhi : ℓ ≤ 7 * m + 2) :
    IsPeriodic ((ababaWord m).take ℓ) := by
  have hlen : ((ababaWord m).take ℓ).length = ℓ := by
    rw [List.length_take_of_le (by rw [length_ababaWord]; omega)]
  exact ⟨by omega, 3 * m + 1, by omega, by omega, ex_ababa_prefix_isPeriod hhi⟩

/-- Exact aperiodicity range in Example `\label{ex:ababa}`: for every `m ≥ 1`, every prefix of
`ababaWord m` of length `ℓ ∈ [2m + 1, 6m + 1]` is aperiodic. -/
theorem ex_ababa_aperiodic_prefixes {m ℓ : ℕ} (hm : 1 ≤ m)
    (hlo : 2 * m + 1 ≤ ℓ) (hhi : ℓ ≤ 6 * m + 1) :
    IsAperiodic ((ababaWord m).take ℓ) := by
  rintro ⟨_, p, hp, h2p, hper⟩
  have hlen : ((ababaWord m).take ℓ).length = ℓ := by
    rw [List.length_take_of_le (by rw [length_ababaWord]; omega)]
  rw [hlen] at h2p
  by_cases hple : p ≤ 2 * m
  · have h := hper (2 * m - p) (by rw [hlen]; omega)
    simp only [List.getElem_take] at h
    rw [getElem_ababaWord (by rw [length_ababaWord]; omega),
        getElem_ababaWord (by rw [length_ababaWord]; omega)] at h
    have h1 : decide (2 * m - p ≠ 2 * m ∧ 2 * m - p ≠ 5 * m + 1) = true := by simp; omega
    have h2 : decide (2 * m - p + p ≠ 2 * m ∧ 2 * m - p + p ≠ 5 * m + 1) = false := by
      simp; omega
    rw [h1, h2] at h; exact Bool.noConfusion h
  · have h := hper (2 * m) (by rw [hlen]; omega)
    simp only [List.getElem_take] at h
    rw [getElem_ababaWord (by rw [length_ababaWord]; omega),
        getElem_ababaWord (by rw [length_ababaWord]; omega)] at h
    have h1 : decide (2 * m ≠ 2 * m ∧ 2 * m ≠ 5 * m + 1) = false := by simp
    have h2 : decide (2 * m + p ≠ 2 * m ∧ 2 * m + p ≠ 5 * m + 1) = true := by simp; omega
    rw [h1, h2] at h; exact Bool.noConfusion h

/-- Exact cover-array values in Example `\label{ex:ababa}` (`main.tex:340-342`): for every
`m ≥ 1` and `k ≤ m`, the shortest cover of the prefix of length `6m + 2 + k` has length
`3m + 1 + k` (which is a proper cover). -/
theorem ex_ababa_coverArray {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    coverArray (ababaWord m) (6 * m + 2 + k) = 3 * m + 1 + k ∧
      3 * m + 1 + k < 6 * m + 2 + k := by
  refine ⟨?_, by omega⟩
  set U := (ababaWord m).take (6 * m + 2 + k)
  have hUlen : U.length = 6 * m + 2 + k := by
    rw [List.length_take_of_le (by rw [length_ababaWord]; omega)]
  have hper : IsPeriod U (3 * m + 1) := ex_ababa_prefix_isPeriod (by omega)
  change shortestCoverLen U = 3 * m + 1 + k
  rw [shortestCoverLen_eq_iff (by omega)]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · -- Upper bound: `U.take (3m + 1 + k)` covers `U` via occurrences at `0` and `3m + 1`.
    have hclen : (U.take (3 * m + 1 + k)).length = 3 * m + 1 + k :=
      List.length_take_of_le (by omega)
    have hocc_suf : OccursAt (U.take (3 * m + 1 + k)) U (3 * m + 1) := by
      rw [occursAt_iff_getElem]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      rw [hclen] at hj
      have h1 := hper j (by omega)
      simp only [List.getElem_take]
      calc U[3 * m + 1 + j]'(by omega)
          = U[j + (3 * m + 1)]'(by omega) := by congr 1; omega
        _ = U[j]'(by omega) := h1.symm
    refine ⟨by omega, fun p hp ↦ ?_⟩
    by_cases hp1 : p < 3 * m + 1 + k
    · exact ⟨0, occursAt_take_zero U _, Nat.zero_le _, by omega⟩
    · exact ⟨3 * m + 1, hocc_suf, by omega, by omega⟩
  · -- Lower bound: no shorter prefix `U.take d` covers `U`.
    intro d hd1 hdlt hcov
    have hbd : IsBorder (U.take d) U := hcov.isBorder (by omega)
    have hdlen : (U.take d).length = d := List.length_take_of_le (by omega)
    by_cases hd2m : d ≤ 2 * m
    · -- `U.take d` consists solely of `true`, so it cannot cover position `2 * m` (`false`).
      obtain ⟨i, hi_occ, hi_le, hi_gt⟩ := hcov.2 (2 * m) (by omega)
      rw [hdlen] at hi_gt
      have hget := hi_occ.getElem (j := 2 * m - i) (by omega)
      have hidx : i + (2 * m - i) = 2 * m := by omega
      simp only [hidx, U, List.getElem_take] at hget
      rw [getElem_ababaWord (by rw [length_ababaWord]; omega),
          getElem_ababaWord (by rw [length_ababaWord]; omega)] at hget
      have h1 : decide (2 * m ≠ 2 * m ∧ 2 * m ≠ 5 * m + 1) = false := by simp
      have h2 : decide (2 * m - i ≠ 2 * m ∧ 2 * m - i ≠ 5 * m + 1) = true := by simp; omega
      rw [h1, h2] at hget; exact Bool.noConfusion hget
    · -- `2m < d < 3m + 1 + k`: position `2m` in the suffix occurrence at `|U| - d` must be `b`.
      have hocc_suf : OccursAt (U.take d) U (U.length - d) := by
        have h := (occursAt_sub_iff (by omega)).mpr hbd.2
        rwa [hdlen] at h
      have hget := hocc_suf.getElem (j := 2 * m) (by omega)
      simp only [List.getElem_take] at hget
      have hget' : (ababaWord m)[U.length - d + 2 * m]'(by rw [length_ababaWord]; omega) =
          (ababaWord m)[2 * m]'(by rw [length_ababaWord]; omega) := by
        simpa only [U, List.getElem_take] using hget
      rw [getElem_ababaWord (by rw [length_ababaWord]; omega),
          getElem_ababaWord (by rw [length_ababaWord]; omega)] at hget'
      have h1 : decide (2 * m ≠ 2 * m ∧ 2 * m ≠ 5 * m + 1) = false := by simp
      have h2 :
          decide (U.length - d + 2 * m ≠ 2 * m ∧ U.length - d + 2 * m ≠ 5 * m + 1) = true := by
        simp; omega
      rw [h1, h2] at hget'; exact Bool.noConfusion hget'

/-! ## Fibonacci Strings and Infinite Fibonacci Word (`main.tex:346-385`) -/

/-- The finite Fibonacci strings: `Fib_0 = b`, `Fib_1 = a`, `Fib_{m+2} = Fib_{m+1} Fib_m`
(`true` represents `a` and `false` represents `b`). -/
@[expose] def fibWord : ℕ → List Bool
  | 0 => [false]
  | 1 => [true]
  | m + 2 => fibWord (m + 1) ++ fibWord m

/-- Length `F_k = |Fib_k|` of the `k`-th Fibonacci string. -/
@[expose] def fibLen (k : ℕ) : ℕ := (fibWord k).length

@[simp] theorem fibLen_zero : fibLen 0 = 1 := rfl
@[simp] theorem fibLen_one : fibLen 1 = 1 := rfl
@[simp] theorem fibLen_two : fibLen 2 = 2 := rfl
@[simp] theorem fibLen_three : fibLen 3 = 3 := rfl
@[simp] theorem fibLen_four : fibLen 4 = 5 := rfl
@[simp] theorem fibLen_five : fibLen 5 = 8 := rfl
@[simp] theorem fibLen_six : fibLen 6 = 13 := rfl

theorem fibLen_add_two (k : ℕ) : fibLen (k + 2) = fibLen (k + 1) + fibLen k := by
  simp [fibLen, fibWord]

theorem fibLen_eq_fib_succ (k : ℕ) : fibLen k = Nat.fib (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibLen_add_two, ih (k + 1) (by omega), ih k (by omega)]
      have h := Nat.fib_add_two (n := k + 1)
      rw [show k + 1 + 2 = k + 2 + 1 by omega] at h
      omega

theorem fibLen_pos (k : ℕ) : 0 < fibLen k := by
  rw [fibLen_eq_fib_succ]
  exact Nat.fib_pos.mpr (Nat.succ_pos k)

theorem fibLen_mono {a b : ℕ} (h : a ≤ b) : fibLen a ≤ fibLen b := by
  rw [fibLen_eq_fib_succ, fibLen_eq_fib_succ]
  exact Nat.fib_mono (Nat.succ_le_succ h)

theorem fibLen_strictMono {a b : ℕ} (ha : 1 ≤ a) (h : a < b) : fibLen a < fibLen b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h) with rfl | hlt
    · match a with
      | 1 => decide
      | a + 2 =>
        rw [show a + 2 + 1 = (a + 1) + 2 by omega, fibLen_add_two (a + 1)]
        have := fibLen_pos (a + 1)
        change fibLen (a + 2) < fibLen (a + 2) + fibLen (a + 1)
        omega
    · exact (ih hlt).trans_le (fibLen_mono (by omega))

theorem fibLen_ge_self (k : ℕ) : k ≤ fibLen k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [show k + 3 = (k + 1) + 2 by omega, fibLen_add_two]
      have h1 := ih (k + 2) (by omega)
      have h2 := ih (k + 1) (by omega)
      change k + 3 ≤ fibLen (k + 2) + fibLen (k + 1)
      omega

theorem fibLen_coprime (k : ℕ) : Nat.Coprime (fibLen k) (fibLen (k + 1)) := by
  rw [fibLen_eq_fib_succ, fibLen_eq_fib_succ]
  exact Nat.fib_coprime_fib_succ (k + 1)

theorem fibWord_prefix_succ {m : ℕ} (hm : 1 ≤ m) : fibWord m <+: fibWord (m + 1) := by
  match m with
  | 1 => exact ⟨[false], rfl⟩
  | m + 2 => exact List.prefix_append (fibWord (m + 2)) (fibWord (m + 1))

theorem fibWord_prefix_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    fibWord a <+: fibWord b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih => exact (ih (Nat.le_add_right a k)).trans (fibWord_prefix_succ (by omega))

/-- The `i`-th character of the infinite Fibonacci string `Fib`. -/
@[expose] def infFib (i : ℕ) : Bool :=
  (fibWord (i + 2))[i]'(by have := fibLen_ge_self (i + 2); change i < fibLen (i + 2); omega)

/-- The length-`ℓ` prefix `Fib[0 .. ℓ)` of the infinite Fibonacci string. -/
@[expose] def infFibPrefix (ℓ : ℕ) : List Bool :=
  List.ofFn fun i : Fin ℓ ↦ infFib i.val

@[simp]
theorem length_infFibPrefix (ℓ : ℕ) : (infFibPrefix ℓ).length = ℓ := by
  simp [infFibPrefix]

@[simp]
theorem getElem_infFibPrefix {ℓ i : ℕ} (hi : i < (infFibPrefix ℓ).length) :
    (infFibPrefix ℓ)[i]'hi = infFib i := by
  simp [infFibPrefix]

theorem getElem_fibWord_eq_infFib {m i : ℕ} (hm : 1 ≤ m) (hi : i < (fibWord m).length) :
    (fibWord m)[i]'hi = infFib i := by
  unfold infFib
  by_cases h : m ≤ i + 2
  · exact List.IsPrefix.getElem (fibWord_prefix_of_le hm h) hi
  · exact (List.IsPrefix.getElem (fibWord_prefix_of_le (by omega) (by omega)) _).symm

theorem fibWord_eq_infFibPrefix {m : ℕ} (hm : 1 ≤ m) :
    fibWord m = infFibPrefix (fibLen m) := by
  refine List.ext_getElem (by simp [fibLen]) fun i hi1 hi2 ↦ ?_
  rw [getElem_infFibPrefix, getElem_fibWord_eq_infFib hm hi1]

theorem infFibPrefix_take {a b : ℕ} (hab : a ≤ b) :
    (infFibPrefix b).take a = infFibPrefix a := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  simp

theorem fibWord_take_eq_infFibPrefix {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ fibLen m) :
    (fibWord m).take ℓ = infFibPrefix ℓ := by
  rw [fibWord_eq_infFibPrefix hm, infFibPrefix_take hℓ]

theorem coverArray_fibWord_eq {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : ℓ ≤ fibLen m) :
    coverArray (fibWord m) ℓ = shortestCoverLen (infFibPrefix ℓ) :=
  coverArray_eq_shortestCoverLen (fibWord_take_eq_infFibPrefix hm hℓ)

/-! ### Almost-Commutativity, Last Letters, and Period Characterization -/

/-- Exact last two letters of `fibWord m` for `m ≥ 2`: even `m` ends with `ab`, odd `m` ends with
`ba`. -/
private theorem fibWord_last_two (m : ℕ) (hm : 2 ≤ m) :
    (fibWord m)[fibLen m - 2]'(by
        have h := fibLen_mono hm; simp only [fibLen_two] at h
        change fibLen m - 2 < fibLen m; omega) = decide (Even m) ∧
    (fibWord m)[fibLen m - 1]'(by
        have h := fibLen_pos m; change fibLen m - 1 < fibLen m; omega) = decide (Odd m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => omega
    | 2 => simp [fibWord, fibLen]
    | 3 =>
      simp only [fibWord, fibLen, List.length_cons, List.length_nil,
        List.cons_append, List.nil_append, Nat.reduceAdd, Nat.reduceSub,
        List.getElem_cons_succ, List.getElem_cons_zero]
      exact ⟨by decide, by decide⟩
    | m + 4 =>
      have hlen_m2 : 2 ≤ fibLen (m + 2) := by
        have h := fibLen_mono (show 2 ≤ m + 2 by omega); simpa using h
      have hlen_m3 : 2 ≤ fibLen (m + 3) := by
        have h := fibLen_mono (show 2 ≤ m + 3 by omega); simpa using h
      have hlen_eq : fibLen (m + 4) = fibLen (m + 3) + fibLen (m + 2) := fibLen_add_two (m + 2)
      obtain ⟨ih1, ih2⟩ := ih (m + 2) (by omega) (by omega)
      have hpar_e : decide (Even (m + 4)) = decide (Even (m + 2)) := by
        have : Even (m + 4) ↔ Even (m + 2) := by
          rw [show m + 4 = (m + 2) + 2 by omega, Nat.even_add]; simp
        simp [this]
      have hpar_o : decide (Odd (m + 4)) = decide (Odd (m + 2)) := by
        have : Odd (m + 4) ↔ Odd (m + 2) := by
          rw [show m + 4 = (m + 2) + 2 by omega, Nat.odd_add]; simp
        simp [this]
      rw [hpar_e, hpar_o]
      have hsplit : fibWord (m + 4) = fibWord (m + 3) ++ fibWord (m + 2) := rfl
      constructor
      · trans (fibWord (m + 3) ++ fibWord (m + 2))[fibLen (m + 4) - 2]'(by
            rw [← hsplit]; change fibLen (m + 4) - 2 < fibLen (m + 4); omega)
        · congr 1
        · rw [List.getElem_append_right (by change fibLen (m + 3) ≤ fibLen (m + 4) - 2; omega)]
          rw [← ih1]
          congr 1
          change fibLen (m + 4) - 2 - fibLen (m + 3) = fibLen (m + 2) - 2; omega
      · trans (fibWord (m + 3) ++ fibWord (m + 2))[fibLen (m + 4) - 1]'(by
            rw [← hsplit]; change fibLen (m + 4) - 1 < fibLen (m + 4); omega)
        · congr 1
        · rw [List.getElem_append_right (by change fibLen (m + 3) ≤ fibLen (m + 4) - 1; omega)]
          rw [← ih2]
          congr 1
          change fibLen (m + 4) - 1 - fibLen (m + 3) = fibLen (m + 2) - 1; omega

/-- Almost-commutativity of consecutive Fibonacci strings (`main.tex:361`):
`LCP(Fib_{m+1}, Fib_{m-1} Fib_m) = F_{m+1} - 2` for every `m ≥ 1`. -/
theorem fibWord_lcp_almost_comm {m : ℕ} (hm : 1 ≤ m) :
    lcp (fibWord (m + 1)) (fibWord (m - 1) ++ fibWord m) = fibLen (m + 1) - 2 := by
  have haux : ∀ k : ℕ,
      (fibWord (k + 1) ++ fibWord k).take (fibLen (k + 2) - 2) =
        (fibWord k ++ fibWord (k + 1)).take (fibLen (k + 2) - 2) ∧
      (fibWord (k + 1) ++ fibWord k)[fibLen (k + 2) - 2]'(by
          have h := fibLen_mono (show 2 ≤ k + 2 by omega); simp only [fibLen_two] at h
          simp only [List.length_append]; change fibLen (k + 2) - 2 < fibLen (k + 1) + fibLen k
          rw [← fibLen_add_two]; omega) ≠
        (fibWord k ++ fibWord (k + 1))[fibLen (k + 2) - 2]'(by
          have h := fibLen_mono (show 2 ≤ k + 2 by omega); simp only [fibLen_two] at h
          simp only [List.length_append]; change fibLen (k + 2) - 2 < fibLen k + fibLen (k + 1)
          rw [Nat.add_comm (fibLen k), ← fibLen_add_two]; omega) := by
    intro k
    induction k with
    | zero => simp [fibWord, fibLen]
    | succ k ih =>
      have hlen1 : fibLen (k + 3) = fibLen (k + 1) + fibLen (k + 2) := by
        rw [fibLen_add_two, Nat.add_comm]
      have hlen2 : 2 ≤ fibLen (k + 2) := by
        have h := fibLen_mono (show 2 ≤ k + 2 by omega); simpa using h
      have hLHS : fibWord (k + 2) ++ fibWord (k + 1) =
          fibWord (k + 1) ++ (fibWord k ++ fibWord (k + 1)) := by
        rw [fibWord, List.append_assoc]
      have hRHS : fibWord (k + 1) ++ fibWord (k + 2) =
          fibWord (k + 1) ++ (fibWord (k + 1) ++ fibWord k) := by
        rw [fibWord]
      constructor
      · rw [hLHS, hRHS, List.take_append (l₁ := fibWord (k + 1)),
          List.take_append (l₁ := fibWord (k + 1))]
        have hsub : fibLen (k + 3) - 2 - (fibWord (k + 1)).length = fibLen (k + 2) - 2 := by
          change fibLen (k + 3) - 2 - fibLen (k + 1) = fibLen (k + 2) - 2; omega
        rw [show k + 1 + 2 = k + 3 from rfl, hsub, ih.1]
      · have hL : (fibWord (k + 2) ++ fibWord (k + 1))[fibLen (k + 3) - 2]'(by
            simp only [List.length_append]
            change fibLen (k + 3) - 2 < fibLen (k + 2) + fibLen (k + 1); omega) =
            (fibWord k ++ fibWord (k + 1))[fibLen (k + 2) - 2]'(by
            simp only [List.length_append]
            change fibLen (k + 2) - 2 < fibLen k + fibLen (k + 1)
            rw [Nat.add_comm (fibLen k), ← fibLen_add_two]; omega) := by
          trans (fibWord (k + 1) ++ (fibWord k ++ fibWord (k + 1)))[fibLen (k + 3) - 2]'(by
            rw [← hLHS]; simp only [List.length_append]
            change fibLen (k + 3) - 2 < fibLen (k + 2) + fibLen (k + 1); omega)
          · congr 1
          · rw [List.getElem_append_right (by change fibLen (k + 1) ≤ fibLen (k + 3) - 2; omega)]
            congr 1; change fibLen (k + 3) - 2 - fibLen (k + 1) = fibLen (k + 2) - 2; omega
        have hR : (fibWord (k + 1) ++ fibWord (k + 2))[fibLen (k + 3) - 2]'(by
            simp only [List.length_append]
            change fibLen (k + 3) - 2 < fibLen (k + 1) + fibLen (k + 2); omega) =
            (fibWord (k + 1) ++ fibWord k)[fibLen (k + 2) - 2]'(by
            simp only [List.length_append]
            change fibLen (k + 2) - 2 < fibLen (k + 1) + fibLen k
            rw [← fibLen_add_two]; omega) := by
          trans (fibWord (k + 1) ++ (fibWord (k + 1) ++ fibWord k))[fibLen (k + 3) - 2]'(by
            rw [← hRHS]; simp only [List.length_append]
            change fibLen (k + 3) - 2 < fibLen (k + 1) + fibLen (k + 2); omega)
          · congr 1
          · rw [List.getElem_append_right (by change fibLen (k + 1) ≤ fibLen (k + 3) - 2; omega)]
            congr 1; change fibLen (k + 3) - 2 - fibLen (k + 1) = fibLen (k + 2) - 2; omega
        rw [hL, hR]
        exact ih.2.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : 1 + k - 1 = k := by omega
  have h2 : 1 + k = k + 1 := by omega
  have h3 : 1 + k + 1 = k + 2 := by omega
  rw [h1, h3, h2]
  have hlen2 : 2 ≤ fibLen (k + 2) := by
    have h := fibLen_mono (show 2 ≤ k + 2 by omega); simpa using h
  have hlen_eq : (fibWord k ++ fibWord (k + 1)).length = fibLen (k + 2) := by
    simp only [List.length_append]; change fibLen k + fibLen (k + 1) = fibLen (k + 2)
    rw [fibLen_add_two, Nat.add_comm]
  rw [lcp_eq_iff]
  refine ⟨by change fibLen (k + 2) - 2 ≤ fibLen (k + 2); omega, by omega, (haux k).1, ?_⟩
  intro _ _
  exact (haux k).2

/-- Period characterization for prefixes of `Fib` (`main.tex:362-363`):
for `k ≥ 1` and `F_k < ℓ`, `F_k` is a period of `Fib[0 .. ℓ)` if and only if
`ℓ ≤ F_{k+2} - 2`. -/
theorem fib_period_iff {k ℓ : ℕ} (hk : 1 ≤ k) (hlo : fibLen k < ℓ) :
    IsPeriod (infFibPrefix ℓ) (fibLen k) ↔ ℓ ≤ fibLen (k + 2) - 2 := by
  have hlcp := fibWord_lcp_almost_comm (m := k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hlcp
  have hlcp_spec := lcp_eq_iff.mp hlcp
  have hlen_k2 : fibLen (k + 2) = fibLen (k + 1) + fibLen k := fibLen_add_two k
  have h2k1 : 2 ≤ fibLen (k + 1) := by
    have h := fibLen_mono (show 2 ≤ k + 1 by omega); simpa using h
  constructor
  · intro hper
    by_contra hgt
    have hge : fibLen (k + 2) - 1 ≤ ℓ := by omega
    have hi := hper (fibLen (k + 1) - 2) (by rw [length_infFibPrefix]; omega)
    simp only [getElem_infFibPrefix] at hi
    have hne := hlcp_spec.2.2.2
      (by change fibLen (k + 2) - 2 < fibLen (k + 2); omega)
      (by simp only [List.length_append]
          change fibLen (k + 2) - 2 < fibLen k + fibLen (k + 1); omega)
    have hL : (fibWord (k + 2))[fibLen (k + 2) - 2]'(by
        change fibLen (k + 2) - 2 < fibLen (k + 2); omega) = infFib (fibLen (k + 2) - 2) :=
      getElem_fibWord_eq_infFib (by omega) _
    have hR : (fibWord k ++ fibWord (k + 1))[fibLen (k + 2) - 2]'(by
        simp only [List.length_append]
        change fibLen (k + 2) - 2 < fibLen k + fibLen (k + 1); omega) =
        infFib (fibLen (k + 1) - 2) := by
      rw [List.getElem_append_right (by change fibLen k ≤ fibLen (k + 2) - 2; omega)]
      have hidx : fibLen (k + 2) - 2 - (fibWord k).length = fibLen (k + 1) - 2 := by
        change fibLen (k + 2) - 2 - fibLen k = fibLen (k + 1) - 2; omega
      simpa [hidx] using getElem_fibWord_eq_infFib (m := k + 1) (i := fibLen (k + 1) - 2)
        (by omega) (by change fibLen (k + 1) - 2 < fibLen (k + 1); omega)
    rw [hL, hR] at hne
    have hidx2 : fibLen (k + 1) - 2 + fibLen k = fibLen (k + 2) - 2 := by omega
    rw [hidx2] at hi
    exact hne hi.symm
  · intro hle i hi
    rw [length_infFibPrefix] at hi
    simp only [getElem_infFibPrefix]
    have htake := hlcp_spec.2.2.1
    have hlt_take : i + fibLen k < fibLen (k + 2) - 2 := by omega
    have hEq : ((fibWord (k + 2)).take (fibLen (k + 2) - 2))[i + fibLen k]'(by
        rw [List.length_take_of_le (by change fibLen (k + 2) - 2 ≤ fibLen (k + 2); omega)]
        exact hlt_take) =
      ((fibWord k ++ fibWord (k + 1)).take (fibLen (k + 2) - 2))[i + fibLen k]'(by
        rw [List.length_take_of_le (by
          simp only [List.length_append]
          change fibLen (k + 2) - 2 ≤ fibLen k + fibLen (k + 1); omega)]
        exact hlt_take) := by simp [htake]
    simp only [List.getElem_take] at hEq
    rw [getElem_fibWord_eq_infFib (by omega) _] at hEq
    rw [List.getElem_append_right (by change fibLen k ≤ i + fibLen k; omega)] at hEq
    have hsub : i + fibLen k - (fibWord k).length = i := by
      change i + fibLen k - fibLen k = i; omega
    simp only [hsub] at hEq
    rw [getElem_fibWord_eq_infFib (by omega) _] at hEq
    exact hEq.symm

/-- For every `k ≥ 4`, the shortest period of `Fib[0 .. F_k - 1)` is `F_{k-1}`
(equivalently, its longest proper border is `Fib[0 .. F_{k-2} - 1)`). -/
theorem fib_minPeriod_sub_one {k : ℕ} (hk : 4 ≤ k) :
    minPeriod (infFibPrefix (fibLen k - 1)) = fibLen (k - 1) := by
  have hFk : fibLen k = fibLen (k - 1) + fibLen (k - 2) := by
    have := fibLen_add_two (k - 2)
    rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
  have hFk1 : fibLen (k - 1) = fibLen (k - 2) + fibLen (k - 3) := by
    have := fibLen_add_two (k - 3)
    rwa [show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at this
  have hF_ge5 : 5 ≤ fibLen k := fibLen_mono hk
  have hF1_ge3 : 3 ≤ fibLen (k - 1) := fibLen_mono (show 3 ≤ k - 1 by omega)
  have hF2_ge2 : 2 ≤ fibLen (k - 2) := fibLen_mono (show 2 ≤ k - 2 by omega)
  have hF3_pos : 1 ≤ fibLen (k - 3) := fibLen_pos (k - 3)
  -- First: `F_{k-1}` IS a period of `Fib[0 .. F_k - 1)`!
  have hper_Fk1 : IsPeriod (infFibPrefix (fibLen k - 1)) (fibLen (k - 1)) := by
    have hle : fibLen k - 1 ≤ fibLen (k - 1 + 2) - 2 := by
      have h1 : fibLen (k - 1 + 2) = fibLen k + fibLen (k - 1) := by
        rw [fibLen_add_two, show k - 1 + 1 = k by omega]
      omega
    exact (fib_period_iff (k := k - 1) (ℓ := fibLen k - 1) (by omega) (by omega)).mpr hle
  have hle_min : minPeriod (infFibPrefix (fibLen k - 1)) ≤ fibLen (k - 1) :=
    minPeriod_le_of_isPeriod (by omega) hper_Fk1
  -- Second: NO period `p` satisfies `0 < p < F_{k-1}`!
  have hno_small : ∀ p, 0 < p → p < fibLen (k - 1) →
      ¬ IsPeriod (infFibPrefix (fibLen k - 1)) p := by
    intro p hp hplt hperp
    -- Case 1: `p = F_{k-2}` fails by `fib_period_iff`.
    by_cases hp_eq2 : p = fibLen (k - 2)
    · subst hp_eq2
      have h := (fib_period_iff (k := k - 2) (ℓ := fibLen k - 1) (by omega) (by omega)).mp hperp
      rw [show k - 2 + 2 = k by omega] at h
      omega
    · -- Case 2: `p = F_{k-1} - 1` fails at `i = 0` (odd `k`) or `i = 1` (even `k`).
      by_cases hp_eq1 : p = fibLen (k - 1) - 1
      · subst hp_eq1
        have hlast := fibWord_last_two (k - 1) (by omega)
        have h0 : infFib 0 = true := by decide
        have h1 : infFib 1 = false := by decide
        rcases Nat.even_or_odd (k - 1) with hev | hodd
        · have hchk := hperp 0 (by rw [length_infFibPrefix]; omega)
          simp only [getElem_infFibPrefix, Nat.zero_add, h0] at hchk
          have hval : infFib (fibLen (k - 1) - 1) = false := by
            rw [← getElem_fibWord_eq_infFib (m := k - 1) (by omega)
              (by change fibLen (k - 1) - 1 < fibLen (k - 1); omega), hlast.2]
            have : ¬ Odd (k - 1) := Nat.not_odd_iff_even.mpr hev
            simp [this]
          rw [hval] at hchk; exact Bool.noConfusion hchk
        · have hchk := hperp 1 (by rw [length_infFibPrefix]; omega)
          simp only [getElem_infFibPrefix, h1] at hchk
          have hidx : 1 + (fibLen (k - 1) - 1) = fibLen (k - 1) := by omega
          rw [hidx] at hchk
          have hval : infFib (fibLen (k - 1)) = true := by
            rw [← getElem_fibWord_eq_infFib (m := k) (by omega)
              (by change fibLen (k - 1) < fibLen k; omega)]
            have hfibk : fibWord k = fibWord (k - 1) ++ fibWord (k - 2) := by
              have := congrArg fibWord (show k = (k - 2) + 2 by omega)
              simpa [fibWord, show k - 2 + 1 = k - 1 by omega] using this
            simp only [hfibk]
            rw [List.getElem_append_right (by change fibLen (k - 1) ≤ fibLen (k - 1); omega)]
            have hsub : fibLen (k - 1) - (fibWord (k - 1)).length = 0 := by
              change fibLen (k - 1) - fibLen (k - 1) = 0; omega
            simp only [hsub]
            rw [getElem_fibWord_eq_infFib (by omega) (by change 0 < fibLen (k - 2); omega)]
            exact h0
          rw [hval] at hchk; exact Bool.noConfusion hchk
      · -- Case 3: `p ≤ F_{k-1} - 2` and `p ≠ F_{k-2}`: Fine–Wilf on `Fib[0 .. F_k - 2)`!
        have hp_le : p ≤ fibLen (k - 1) - 2 := by omega
        set W := infFibPrefix (fibLen k - 2)
        have hWlen : W.length = fibLen k - 2 := length_infFibPrefix _
        have hW_take : W = (infFibPrefix (fibLen k - 1)).take (fibLen k - 2) :=
          (infFibPrefix_take (by omega)).symm
        have hWp : IsPeriod W p := hW_take ▸ isPeriod_take hperp
        have hWF1 : IsPeriod W (fibLen (k - 1)) := hW_take ▸ isPeriod_take hper_Fk1
        have hWF2 : IsPeriod W (fibLen (k - 2)) := by
          exact (fib_period_iff (k := k - 2) (ℓ := fibLen k - 2) (by omega) (by omega)).mpr
            (by rw [show k - 2 + 2 = k by omega])
        set g := Nat.gcd p (fibLen (k - 2))
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hp
        have hg_per : IsPeriod W g := fine_and_wilf hp (by omega) (by omega) hWp hWF2
        have hg_lt_F2 : g < fibLen (k - 2) := by
          have hle_F2 : g ≤ fibLen (k - 2) := Nat.gcd_le_right p (by omega)
          by_contra hge
          have heq : g = fibLen (k - 2) := by omega
          have hdvd : fibLen (k - 2) ∣ p := heq ▸ Nat.gcd_dvd_left p (fibLen (k - 2))
          obtain ⟨c, hc⟩ := hdvd
          have hc_pos : 1 ≤ c := by
            rcases c with _ | c
            · simp at hc; omega
            · omega
          have hc_ge2 : 2 ≤ c := by
            by_contra hc1
            have : c = 1 := by omega
            subst this; simp only [Nat.mul_one] at hc; exact hp_eq2 hc
          have h2F2 : 2 * fibLen (k - 2) ≤ p := by nlinarith
          have hF3_lt : fibLen (k - 3) ≤ fibLen (k - 2) := fibLen_mono (by omega)
          omega
        have hcop : Nat.gcd g (fibLen (k - 1)) = 1 := by
          have h1 := fibLen_coprime (k - 2)
          rw [show k - 2 + 1 = k - 1 by omega] at h1
          exact (h1.coprime_dvd_left (Nat.gcd_dvd_right p (fibLen (k - 2)))).gcd_eq_one
        have hper_1 : IsPeriod W 1 := by
          have := fine_and_wilf_strong hg_pos (by omega) (by rw [hcop]; omega) hg_per hWF1
          rwa [hcop] at this
        have h01 := hper_1 0 (by rw [hWlen]; omega)
        simp only [W, getElem_infFibPrefix] at h01
        have h0 : infFib 0 = true := by decide
        have h1 : infFib 1 = false := by decide
        rw [h0, h1] at h01; exact Bool.noConfusion h01
  have hpos := minPeriod_pos (w := infFibPrefix (fibLen k - 1)) (by rw [length_infFibPrefix]; omega)
  have hper_m := isPeriod_minPeriod (w := infFibPrefix (fibLen k - 1))
    (by rw [length_infFibPrefix]; omega)
  by_contra hne
  exact hno_small _ hpos (by omega) hper_m

/-- Longest proper border of `Fib_k` (`k ≥ 4`) has length `F_{k-2}` (`minPeriod = F_{k-1}`). -/
theorem fib_minPeriod_fibLen {k : ℕ} (hk : 4 ≤ k) :
    minPeriod (infFibPrefix (fibLen k)) = fibLen (k - 1) := by
  have hFk : fibLen k = fibLen (k - 1) + fibLen (k - 2) := by
    have := fibLen_add_two (k - 2)
    rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
  have hF_ge5 : 5 ≤ fibLen k := fibLen_mono hk
  have hF1_ge3 : 3 ≤ fibLen (k - 1) := fibLen_mono (show 3 ≤ k - 1 by omega)
  have hF2_ge2 : 2 ≤ fibLen (k - 2) := fibLen_mono (show 2 ≤ k - 2 by omega)
  have hper_F1 : IsPeriod (infFibPrefix (fibLen k)) (fibLen (k - 1)) := by
    have hbd : IsBorder ((infFibPrefix (fibLen k)).take (fibLen (k - 2)))
        (infFibPrefix (fibLen k)) := by
      rw [infFibPrefix_take (by omega), ← fibWord_eq_infFibPrefix (m := k) (by omega),
          ← fibWord_eq_infFibPrefix (m := k - 2) (by omega)]
      have hfibk : fibWord k = fibWord (k - 1) ++ fibWord (k - 2) := by
        have := congrArg fibWord (show k = (k - 2) + 2 by omega)
        simpa [fibWord, show k - 2 + 1 = k - 1 by omega] using this
      exact ⟨fibWord_prefix_of_le (by omega) (by omega), hfibk ▸ List.suffix_append _ _⟩
    have h := (isBorder_take_iff_isPeriod (by rw [length_infFibPrefix]; omega)).mp hbd
    rwa [length_infFibPrefix, show fibLen k - fibLen (k - 2) = fibLen (k - 1) by omega] at h
  have hle : minPeriod (infFibPrefix (fibLen k)) ≤ fibLen (k - 1) :=
    minPeriod_le_of_isPeriod (by omega) hper_F1
  have hge : fibLen (k - 1) ≤ minPeriod (infFibPrefix (fibLen k)) := by
    rw [← fib_minPeriod_sub_one hk]
    have hper_sub :
        IsPeriod (infFibPrefix (fibLen k - 1)) (minPeriod (infFibPrefix (fibLen k))) := by
      rw [← infFibPrefix_take (show fibLen k - 1 ≤ fibLen k by omega)]
      exact isPeriod_take (isPeriod_minPeriod (by rw [length_infFibPrefix]; omega))
    exact minPeriod_le_of_isPeriod
      (minPeriod_pos (by rw [length_infFibPrefix]; omega)) hper_sub
  omega

/-- Shortest cover length of `Fib_k` (`k ≥ 3`): `3` for odd `k`, `5` for even `k ≥ 4`. -/
theorem fib_shortestCoverLen_fibLen {k : ℕ} (hk : 3 ≤ k) :
    shortestCoverLen (infFibPrefix (fibLen k)) = if Odd k then 3 else 5 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => omega
    | 3 => decide
    | 4 => decide
    | k + 5 =>
      have hk5 : 5 ≤ k + 5 := by omega
      have hFk : fibLen (k + 5) = fibLen (k + 4) + fibLen (k + 3) := fibLen_add_two (k + 3)
      have hFk1 : fibLen (k + 4) = fibLen (k + 3) + fibLen (k + 2) := fibLen_add_two (k + 2)
      have hF2 : 2 ≤ fibLen (k + 2) := fibLen_mono (show 2 ≤ k + 2 by omega)
      have hF3 : 3 ≤ fibLen (k + 3) := fibLen_mono (show 3 ≤ k + 3 by omega)
      -- `B = infFibPrefix (F_{k+3})` is a border AND a cover of `U = infFibPrefix (F_{k+5})`!
      set U := infFibPrefix (fibLen (k + 5))
      set B := infFibPrefix (fibLen (k + 3))
      have hB_eq : B = U.take (fibLen (k + 3)) := (infFibPrefix_take (by omega)).symm
      have hU_per : IsPeriod U (fibLen (k + 4)) := by
        have := isPeriod_minPeriod (w := U) (by simp [U]; omega)
        rwa [fib_minPeriod_fibLen (by omega)] at this
      have hB_bd : IsBorder B U := by
        rw [hB_eq, isBorder_take_iff_isPeriod (by simp [U]; omega)]
        simpa [U, show fibLen (k + 5) - fibLen (k + 3) = fibLen (k + 4) by omega] using hU_per
      -- `B` occurs at `0`, `F_{k+3}`, and `F_{k+4}` in `U`, covering all of `U`!
      have hocc0 : OccursAt B U 0 := occursAt_zero_iff.mpr hB_bd.1
      have hocc_mid : OccursAt B U (fibLen (k + 3)) := by
        have hper_F3 : IsPeriod (infFibPrefix (fibLen (k + 5) - 2)) (fibLen (k + 3)) :=
          (fib_period_iff (k := k + 3) (ℓ := fibLen (k + 5) - 2) (by omega) (by omega)).mpr le_rfl
        rw [occursAt_iff_getElem]
        refine ⟨by simp [B, U]; omega, fun j hj ↦ ?_⟩
        simp only [B, U, length_infFibPrefix, getElem_infFibPrefix] at hj ⊢
        have h := hper_F3 j (by rw [length_infFibPrefix]; omega)
        simp only [getElem_infFibPrefix] at h
        rw [Nat.add_comm]; exact h.symm
      have hocc_end : OccursAt B U (fibLen (k + 4)) := by
        have h := (occursAt_sub_iff (by simp [B, U]; omega)).mpr hB_bd.2
        simpa [B, U, show fibLen (k + 5) - fibLen (k + 3) = fibLen (k + 4) by omega] using h
      have hB_cov : IsCover B U := by
        refine ⟨by simp [B]; omega, fun p hp ↦ ?_⟩
        simp only [U, length_infFibPrefix] at hp
        by_cases h1 : p < fibLen (k + 3)
        · exact ⟨0, hocc0, Nat.zero_le _, by simp [B]; omega⟩
        · by_cases h2 : p < fibLen (k + 4)
          · have hF2_lt : fibLen (k + 2) < fibLen (k + 3) :=
              fibLen_strictMono (by omega) (by omega)
            exact ⟨fibLen (k + 3), hocc_mid, by omega, by simp [B]; omega⟩
          · exact ⟨fibLen (k + 4), hocc_end, by omega, by simp [B]; omega⟩
      have hle1 : shortestCoverLen U ≤ shortestCoverLen B := by
        have hC_cov_B := isCover_take_shortestCoverLen (T := B) (by simp [B]; omega)
        have hC_cov_U := hC_cov_B.trans hB_cov
        have h := shortestCoverLen_le_of_isCover (by simp [U]; omega) hC_cov_U
        rwa [List.length_take_of_le (shortestCoverLen_le_length (by simp [B]; omega))] at h
      have hle2 : shortestCoverLen B ≤ shortestCoverLen U := by
        have hC_cov_U := isCover_take_shortestCoverLen (T := U) (by simp [U]; omega)
        have hC_le_B : (U.take (shortestCoverLen U)).length ≤ B.length := by
          have h1 := shortestCoverLen_le_of_isCover (by simp [U]; omega) hB_cov
          rw [List.length_take_of_le (shortestCoverLen_le_length (by simp [U]; omega))]
          exact h1
        have hC_cov_B := hC_cov_U.of_isBorder_of_length_le hB_bd hC_le_B
        have h := shortestCoverLen_le_of_isCover (by simp [B]; omega) hC_cov_B
        rwa [List.length_take_of_le (shortestCoverLen_le_length (by simp [U]; omega))] at h
      have heq : shortestCoverLen U = shortestCoverLen B := le_antisymm hle1 hle2
      rw [heq, ih (k + 3) (by omega) (by omega)]
      have hodd : Odd (k + 5) ↔ Odd (k + 3) := by
        rw [show k + 5 = (k + 3) + 2 by omega, Nat.odd_add]; simp
      simp [hodd]

/-- For every `k ≥ 4`, `Fib[0 .. F_k - 1)` is superprimitive (`Cov_Fib[F_k - 1] = F_k - 1`). -/
theorem fib_shortestCoverLen_sub_one {k : ℕ} (hk : 4 ≤ k) :
    shortestCoverLen (infFibPrefix (fibLen k - 1)) = fibLen k - 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 => omega
    | 4 => decide
    | 5 => decide
    | k + 6 =>
      have hFk : fibLen (k + 6) = fibLen (k + 5) + fibLen (k + 4) := fibLen_add_two (k + 4)
      have hFk1 : fibLen (k + 5) = fibLen (k + 4) + fibLen (k + 3) := fibLen_add_two (k + 3)
      have hFk2 : fibLen (k + 4) = fibLen (k + 3) + fibLen (k + 2) := fibLen_add_two (k + 2)
      have hF2 : 2 ≤ fibLen (k + 2) := fibLen_mono (show 2 ≤ k + 2 by omega)
      have hF3 : 3 ≤ fibLen (k + 3) := fibLen_mono (show 3 ≤ k + 3 by omega)
      have hF4 : 5 ≤ fibLen (k + 4) := fibLen_mono (show 4 ≤ k + 4 by omega)
      set U := infFibPrefix (fibLen (k + 6) - 1)
      set V := infFibPrefix (fibLen (k + 4) - 1)
      rw [show fibLen (k + 6) - 1 = U.length by simp [U],
          ← isSuperprimitive_iff_shortestCoverLen_eq (by simp [U]; omega),
          isSuperprimitive_iff_no_proper_take]
      intro c hc1 hclt hcov
      simp only [U, length_infFibPrefix] at hclt
      -- Since `U.take c` is a proper border of `U`, `c ≤ F_{k+4} - 1 = |V|`!
      have hbd_c : IsBorder (U.take c) U := hcov.isBorder (by simp [U]; omega)
      have hper_c : IsPeriod U (U.length - c) :=
        (isBorder_take_iff_isPeriod (by simp [U]; omega)).mp hbd_c
      have hminU : minPeriod U = fibLen (k + 5) := fib_minPeriod_sub_one (by omega)
      have hcle : c ≤ fibLen (k + 4) - 1 := by
        have h := minPeriod_le_of_isPeriod (by simp [U]; omega) hper_c
        rw [hminU] at h; simp only [U, length_infFibPrefix] at h; omega
      -- `V` is a border of `U`, so `U.take c` is a cover of `V`!
      have hV_eq : V = U.take (fibLen (k + 4) - 1) := (infFibPrefix_take (by omega)).symm
      have hV_bd : IsBorder V U := by
        rw [hV_eq, isBorder_take_iff_isPeriod (by simp [U]; omega)]
        have hperU := isPeriod_minPeriod (w := U) (by simp [U]; omega)
        rw [hminU] at hperU
        rwa [show U.length - (fibLen (k + 4) - 1) = fibLen (k + 5) by simp [U]; omega]
      have hcov_V : IsCover (U.take c) V :=
        hcov.of_isBorder_of_length_le hV_bd (by simp [U, V]; omega)
      -- By IH, `V` is superprimitive, so `c = F_{k+4} - 1`, i.e., `U.take c = V`!
      have hsc_V : shortestCoverLen V = fibLen (k + 4) - 1 := ih (k + 4) (by omega) (by omega)
      have hV_le_c : fibLen (k + 4) - 1 ≤ c := by
        have h := shortestCoverLen_le_of_isCover (by simp [V]; omega) hcov_V
        rw [hsc_V, List.length_take_of_le (by simp [U]; omega)] at h
        exact h
      have hc_eq : c = fibLen (k + 4) - 1 := by omega
      subst hc_eq
      rw [← hV_eq] at hcov
      -- Position `F_{k+4} - 1` must be covered by some occurrence `i` of `V` in `U`, giving
      -- `0 < i ≤ F_{k+4} - 1`. Meanwhile `V` also occurs at `0` and `F_{k+4}`!
      obtain ⟨i, hi_occ, hi_le, hi_gt⟩ := hcov.2 (fibLen (k + 4) - 1) (by simp [U]; omega)
      simp only [V, length_infFibPrefix] at hi_gt
      have hi_pos : 0 < i := by omega
      have hocc0 : OccursAt V U 0 := occursAt_zero_iff.mpr hV_bd.1
      have hoccF4 : OccursAt V U (fibLen (k + 4)) := by
        have hper_F4 : IsPeriod (infFibPrefix (fibLen (k + 6) - 2)) (fibLen (k + 4)) :=
          (fib_period_iff (k := k + 4) (ℓ := fibLen (k + 6) - 2) (by omega) (by omega)).mpr le_rfl
        rw [occursAt_iff_getElem]
        refine ⟨by simp [V, U]; omega, fun j hj ↦ ?_⟩
        simp only [V, U, length_infFibPrefix, getElem_infFibPrefix] at hj ⊢
        have h := hper_F4 j (by rw [length_infFibPrefix]; omega)
        simp only [getElem_infFibPrefix] at h
        rw [Nat.add_comm]; exact h.symm
      have hp1 : IsPeriod V i := by
        simpa using isPeriod_of_two_occursAt (Nat.zero_le i) hocc0 hi_occ
      have hp2 : IsPeriod V (fibLen (k + 4) - i) :=
        isPeriod_of_two_occursAt (by omega) hi_occ hoccF4
      have hminV : minPeriod V = fibLen (k + 3) := fib_minPeriod_sub_one (by omega)
      have h1 : fibLen (k + 3) ≤ i := hminV ▸ minPeriod_le_of_isPeriod hi_pos hp1
      have h2 : fibLen (k + 3) ≤ fibLen (k + 4) - i :=
        hminV ▸ minPeriod_le_of_isPeriod (by omega) hp2
      have hF2_lt_F3 : fibLen (k + 2) < fibLen (k + 3) :=
        fibLen_strictMono (by omega) (by omega)
      omega

private theorem fibLen_sub_recurrences {k : ℕ} (hk : 2 ≤ k) :
    fibLen k = fibLen (k - 1) + fibLen (k - 2) ∧
    fibLen (k + 1) = fibLen k + fibLen (k - 1) := by
  refine ⟨?_, ?_⟩
  · have := fibLen_add_two (k - 2)
    rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
  · have := fibLen_add_two (k - 1)
    rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at this

/-- For every `k ≥ 4`, `Fib[0 .. 2 F_k - 1)` is superprimitive
(`Cov_Fib[2 F_k - 1] = 2 F_k - 1`). -/
theorem fib_shortestCoverLen_two_mul_sub_one {k : ℕ} (hk : 4 ≤ k) :
    shortestCoverLen (infFibPrefix (2 * fibLen k - 1)) = 2 * fibLen k - 1 := by
  obtain ⟨hFk, hFk1⟩ := fibLen_sub_recurrences (show 2 ≤ k by omega)
  have hFk2 : fibLen (k + 2) = fibLen (k + 1) + fibLen k := fibLen_add_two k
  have hF2 : 2 ≤ fibLen (k - 2) := fibLen_mono (show 2 ≤ k - 2 by omega)
  have hF1 : 3 ≤ fibLen (k - 1) := fibLen_mono (show 3 ≤ k - 1 by omega)
  have hFk_ge5 : 5 ≤ fibLen k := fibLen_mono hk
  set U := infFibPrefix (2 * fibLen k - 1)
  set V := infFibPrefix (fibLen k - 1)
  -- Longest proper border of `U` is `V` (since `minPeriod U = F_k`)!
  have hper_Fk : IsPeriod U (fibLen k) :=
    (fib_period_iff (k := k) (ℓ := 2 * fibLen k - 1) (by omega) (by omega)).mpr (by omega)
  have hminU : minPeriod U = fibLen k := by
    have hle := minPeriod_le_of_isPeriod (by omega) hper_Fk
    have hge : fibLen k ≤ minPeriod U := by
      have hm1 : minPeriod (infFibPrefix (fibLen (k + 1) - 1)) = fibLen k := by
        simpa [Nat.add_sub_cancel] using fib_minPeriod_sub_one (show 4 ≤ k + 1 by omega)
      rw [← hm1]
      have hsub : IsPeriod (infFibPrefix (fibLen (k + 1) - 1)) (minPeriod U) := by
        rw [← infFibPrefix_take (show fibLen (k + 1) - 1 ≤ 2 * fibLen k - 1 by omega)]
        exact isPeriod_take (isPeriod_minPeriod (by simp; omega))
      exact minPeriod_le_of_isPeriod (minPeriod_pos (by simp [U]; omega)) hsub
    omega
  rw [show 2 * fibLen k - 1 = U.length by simp [U],
      ← isSuperprimitive_iff_shortestCoverLen_eq (by simp [U]; omega),
      isSuperprimitive_iff_no_proper_take]
  intro c hc1 hclt hcov
  simp only [U, length_infFibPrefix] at hclt
  have hbd_c : IsBorder (U.take c) U := hcov.isBorder (by simp [U]; omega)
  have hper_c : IsPeriod U (U.length - c) :=
    (isBorder_take_iff_isPeriod (by simp [U]; omega)).mp hbd_c
  have hcle : c ≤ fibLen k - 1 := by
    have h := minPeriod_le_of_isPeriod (by simp [U]; omega) hper_c
    rw [hminU] at h; simp only [U, length_infFibPrefix] at h; omega
  have hV_eq : V = U.take (fibLen k - 1) := (infFibPrefix_take (by omega)).symm
  have hV_bd : IsBorder V U := by
    rw [hV_eq, isBorder_take_iff_isPeriod (by simp [U]; omega)]
    simpa [U, show 2 * fibLen k - 1 - (fibLen k - 1) = fibLen k by omega] using hper_Fk
  have hcov_V : IsCover (U.take c) V :=
    hcov.of_isBorder_of_length_le hV_bd (by simp [U, V]; omega)
  have hsc_V : shortestCoverLen V = fibLen k - 1 := fib_shortestCoverLen_sub_one hk
  have hV_le_c : fibLen k - 1 ≤ c := by
    have h := shortestCoverLen_le_of_isCover (by simp [V]; omega) hcov_V
    rw [hsc_V, List.length_take_of_le (by simp [U]; omega)] at h
    exact h
  have hc_eq : c = fibLen k - 1 := by omega
  subst hc_eq
  rw [← hV_eq] at hcov
  obtain ⟨i, hi_occ, hi_le, hi_gt⟩ := hcov.2 (fibLen k - 1) (by simp [U]; omega)
  simp only [V, length_infFibPrefix] at hi_gt
  have hi_pos : 0 < i := by omega
  have hocc0 : OccursAt V U 0 := occursAt_zero_iff.mpr hV_bd.1
  have hoccFk : OccursAt V U (fibLen k) := by
    have h := (occursAt_sub_iff (by simp [V, U]; omega)).mpr hV_bd.2
    simpa [V, U, show 2 * fibLen k - 1 - (fibLen k - 1) = fibLen k by omega] using h
  have hp1 : IsPeriod V i := by
    simpa using isPeriod_of_two_occursAt (Nat.zero_le i) hocc0 hi_occ
  have hp2 : IsPeriod V (fibLen k - i) :=
    isPeriod_of_two_occursAt (by omega) hi_occ hoccFk
  have hminV : minPeriod V = fibLen (k - 1) := fib_minPeriod_sub_one hk
  have h1 : fibLen (k - 1) ≤ i := hminV ▸ minPeriod_le_of_isPeriod hi_pos hp1
  have h2 : fibLen (k - 1) ≤ fibLen k - i :=
    hminV ▸ minPeriod_le_of_isPeriod (by omega) hp2
  have hF2_lt_F1 : fibLen (k - 2) < fibLen (k - 1) :=
    fibLen_strictMono (by omega) (by omega)
  omega

/-- Recursive step of Theorem `\label{thm:fib}` (`main.tex:358, 375-376`):
for `k ≥ 4` and `F_k < ℓ < F_{k+1}` with `ℓ ≠ F_{k+1} - 1` and `ℓ ≠ 2 F_{k-1} - 1`,
`Cov_Fib[ℓ] = Cov_Fib[ℓ - F_{k-1}]`. -/
theorem fib_shortestCoverLen_rec {k ℓ : ℕ} (hk : 4 ≤ k)
    (hlo : fibLen k < ℓ) (hhi : ℓ < fibLen (k + 1))
    (hne1 : ℓ ≠ fibLen (k + 1) - 1) (hne2 : ℓ ≠ 2 * fibLen (k - 1) - 1) :
    shortestCoverLen (infFibPrefix ℓ) = shortestCoverLen (infFibPrefix (ℓ - fibLen (k - 1))) := by
  obtain ⟨hFk, hFk1⟩ := fibLen_sub_recurrences (show 2 ≤ k by omega)
  have hF2 : 2 ≤ fibLen (k - 2) := fibLen_mono (show 2 ≤ k - 2 by omega)
  have hF1 : 3 ≤ fibLen (k - 1) := fibLen_mono (show 3 ≤ k - 1 by omega)
  have hFk_ge5 : 5 ≤ fibLen k := fibLen_mono hk
  set U := infFibPrefix ℓ
  set B := infFibPrefix (ℓ - fibLen (k - 1))
  have hB_eq : B = U.take (ℓ - fibLen (k - 1)) := (infFibPrefix_take (by omega)).symm
  have hper_F1 : IsPeriod U (fibLen (k - 1)) := by
    have hle : ℓ ≤ fibLen (k - 1 + 2) - 2 := by
      rw [show k - 1 + 2 = k + 1 by omega]; omega
    exact (fib_period_iff (k := k - 1) (ℓ := ℓ) (by omega) (by omega)).mpr hle
  have hB_bd : IsBorder B U := by
    rw [hB_eq, isBorder_take_iff_isPeriod (by simp [U])]
    simpa [U, show ℓ - (ℓ - fibLen (k - 1)) = fibLen (k - 1) by omega] using hper_F1
  have hocc0 : OccursAt B U 0 := occursAt_zero_iff.mpr hB_bd.1
  have hocc_end : OccursAt B U (fibLen (k - 1)) := by
    have h := (occursAt_sub_iff (by simp [B, U])).mpr hB_bd.2
    simpa [B, U, show ℓ - (ℓ - fibLen (k - 1)) = fibLen (k - 1) by omega] using h
  have hB_cov : IsCover B U := by
    refine ⟨by simp [B]; omega, fun p hp ↦ ?_⟩
    simp only [U, length_infFibPrefix] at hp
    by_cases hge2 : 2 * fibLen (k - 1) ≤ ℓ
    · by_cases hp1 : p < ℓ - fibLen (k - 1)
      · exact ⟨0, hocc0, Nat.zero_le _, by simp [B]; omega⟩
      · exact ⟨fibLen (k - 1), hocc_end, by omega, by simp [B]; omega⟩
    · have hle_2m2 : ℓ ≤ 2 * fibLen (k - 1) - 2 := by omega
      have hocc_mid : OccursAt B U (fibLen (k - 2)) := by
        have hper_F2 : IsPeriod (infFibPrefix (fibLen k - 2)) (fibLen (k - 2)) :=
          (fib_period_iff (k := k - 2) (ℓ := fibLen k - 2) (by omega) (by omega)).mpr
            (by rw [show k - 2 + 2 = k by omega])
        rw [occursAt_iff_getElem]
        refine ⟨by simp [B, U]; omega, fun j hj ↦ ?_⟩
        simp only [B, U, length_infFibPrefix, getElem_infFibPrefix] at hj ⊢
        have h := hper_F2 j (by rw [length_infFibPrefix]; omega)
        simp only [getElem_infFibPrefix] at h
        rw [Nat.add_comm]; exact h.symm
      by_cases hp1 : p < ℓ - fibLen (k - 1)
      · exact ⟨0, hocc0, Nat.zero_le _, by simp [B]; omega⟩
      · by_cases hp2 : p < fibLen (k - 1)
        · have hFk_m1 : fibLen (k - 1) = fibLen (k - 2) + fibLen (k - 3) := by
            have := fibLen_add_two (k - 3)
            rwa [show k - 3 + 2 = k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at this
          have hF3_le : fibLen (k - 3) ≤ fibLen (k - 2) := fibLen_mono (by omega)
          exact ⟨fibLen (k - 2), hocc_mid, by omega, by simp [B]; omega⟩
        · exact ⟨fibLen (k - 1), hocc_end, by omega, by simp [B]; omega⟩
  have hle1 : shortestCoverLen U ≤ shortestCoverLen B := by
    have hC := (isCover_take_shortestCoverLen (T := B) (by simp [B]; omega)).trans hB_cov
    have h := shortestCoverLen_le_of_isCover (by simp [U]; omega) hC
    rwa [List.length_take_of_le (shortestCoverLen_le_length (by simp [B]; omega))] at h
  have hle2 : shortestCoverLen B ≤ shortestCoverLen U := by
    have hC := isCover_take_shortestCoverLen (T := U) (by simp [U]; omega)
    have hCle : (U.take (shortestCoverLen U)).length ≤ B.length := by
      have h := shortestCoverLen_le_of_isCover (by simp [U]; omega) hB_cov
      rwa [List.length_take_of_le (shortestCoverLen_le_length (by simp [U]; omega))]
    have hCB := hC.of_isBorder_of_length_le hB_bd hCle
    have h := shortestCoverLen_le_of_isCover (by simp [B]; omega) hCB
    rwa [List.length_take_of_le (shortestCoverLen_le_length (by simp [U]; omega))] at h
  exact le_antisymm hle1 hle2

/-- **Theorem `\label{thm:fib}`** (`main.tex:350-359`): Complete recursive characterization of the
cover array `Cov_Fib[ℓ] = shortestCoverLen (infFibPrefix ℓ)` for all `ℓ ≥ 1`. -/
theorem fib_coverArray_theorem :
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ 2 → shortestCoverLen (infFibPrefix ℓ) = ℓ) ∧
    (∀ k, 3 ≤ k → Odd k → shortestCoverLen (infFibPrefix (fibLen k)) = 3) ∧
    (∀ k, 4 ≤ k → Even k → shortestCoverLen (infFibPrefix (fibLen k)) = 5) ∧
    (∀ k, 4 ≤ k → shortestCoverLen (infFibPrefix (fibLen k - 1)) = fibLen k - 1) ∧
    (∀ k, 4 ≤ k → shortestCoverLen (infFibPrefix (2 * fibLen k - 1)) = 2 * fibLen k - 1) ∧
    (∀ k ℓ, 4 ≤ k → fibLen k < ℓ → ℓ < fibLen (k + 1) →
      ℓ ≠ fibLen (k + 1) - 1 → ℓ ≠ 2 * fibLen (k - 1) - 1 →
      shortestCoverLen (infFibPrefix ℓ) =
        shortestCoverLen (infFibPrefix (ℓ - fibLen (k - 1)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ h1 h2
    interval_cases ℓ <;> decide
  · intro k hk hodd
    simp [fib_shortestCoverLen_fibLen hk, hodd]
  · intro k hk hev
    simp [fib_shortestCoverLen_fibLen (k := k) (by omega), Nat.not_odd_iff_even.mpr hev]
  · exact fun k hk ↦ fib_shortestCoverLen_sub_one hk
  · exact fun k hk ↦ fib_shortestCoverLen_two_mul_sub_one hk
  · exact fun k ℓ hk h1 h2 h3 h4 ↦ fib_shortestCoverLen_rec hk h1 h2 h3 h4

/-! ### Corollary `\label{cor}` (`main.tex:379-381`) -/

/-- Exact characterization of superprimitive prefix lengths of `Fib`: a length `ℓ ≥ 1` has
`shortestCoverLen (infFibPrefix ℓ) = ℓ` iff `ℓ ∈ {1, 2, 3, 5}` or `ℓ = F_k - 1` (`k ≥ 4`) or
`ℓ = 2 F_k - 1` (`k ≥ 4`). -/
theorem fib_isSuperprimitive_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsSuperprimitive (infFibPrefix ℓ) ↔
      ℓ ∈ ({1, 2, 3, 5} : Finset ℕ) ∨
      (∃ k ≥ 4, ℓ = fibLen k - 1) ∨
      (∃ k ≥ 4, ℓ = 2 * fibLen k - 1) := by
  rw [isSuperprimitive_iff_shortestCoverLen_eq (by simp; omega), length_infFibPrefix]
  constructor
  · intro hsp
    by_cases h5 : ℓ ≤ 5
    · interval_cases ℓ
      · left; simp
      · left; simp
      · left; simp
      · right; left; exact ⟨4, le_rfl, rfl⟩
      · left; simp
    · -- Find the unique `k ≥ 4` with `F_k ≤ ℓ < F_{k+1}`.
      have hex_k : ∃ k, 4 ≤ k ∧ fibLen k ≤ ℓ ∧ ℓ < fibLen (k + 1) := by
        have hlt_top : ℓ < fibLen (ℓ + 2) := by
          have := fibLen_ge_self (ℓ + 2); omega
        set ks := (Finset.range (ℓ + 2)).filter fun j ↦ fibLen j ≤ ℓ
        have h4 : 4 ∈ ks := by
          simp only [ks, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by simp; omega⟩
        set k := ks.max' ⟨4, h4⟩
        have hk_mem := Finset.max'_mem ks ⟨4, h4⟩
        have hk4 : 4 ≤ k := Finset.le_max' ks 4 h4
        simp only [ks, Finset.mem_filter, Finset.mem_range] at hk_mem
        refine ⟨k, hk4, hk_mem.2, ?_⟩
        by_contra hge
        have hk1_mem : k + 1 ∈ ks := by
          simp only [ks, Finset.mem_filter, Finset.mem_range]
          have : k + 1 < ℓ + 2 := by
            have := fibLen_ge_self (k + 1); omega
          exact ⟨this, by omega⟩
        have := Finset.le_max' ks (k + 1) hk1_mem
        omega
      obtain ⟨k, hk4, hlo, hhi⟩ := hex_k
      by_cases hEq : ℓ = fibLen k
      · subst hEq
        have hsc := fib_shortestCoverLen_fibLen (by omega : 3 ≤ k)
        rw [hsp] at hsc
        split_ifs at hsc <;> omega
      · by_cases h1 : ℓ = fibLen (k + 1) - 1
        · right; left; exact ⟨k + 1, by omega, h1⟩
        · by_cases h2 : ℓ = 2 * fibLen (k - 1) - 1
          · by_cases hk5 : 5 ≤ k
            · right; right; exact ⟨k - 1, by omega, h2⟩
            · have : k = 4 := by omega
              subst this; simp at h2; omega
          · have hrec := fib_shortestCoverLen_rec hk4 (by omega) hhi h1 h2
            rw [hsp] at hrec
            have hle := shortestCoverLen_le_length (T := infFibPrefix (ℓ - fibLen (k - 1)))
              (by simp; have := fibLen_mono (show k - 1 ≤ k by omega); omega)
            rw [length_infFibPrefix] at hle
            have := fibLen_pos (k - 1)
            omega
  · rintro (hmem | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> decide
    · exact fib_shortestCoverLen_sub_one hk
    · exact fib_shortestCoverLen_two_mul_sub_one hk

/-- For any string `T`, the set of distinct values in `Cov_T[1 .. |T|]` equals the set of
superprimitive prefix lengths of `T`. -/
theorem coverArray_image_eq_superprimitive {α : Type*} [DecidableEq α] (T : List α) :
    (Finset.Icc 1 T.length).image (coverArray T) =
      (Finset.Icc 1 T.length).filter (fun ℓ ↦ IsSuperprimitive (T.take ℓ)) := by
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨ℓ, ⟨h1, h2⟩, rfl⟩
    have hc1 := coverArray_pos h1 h2
    have hcle := coverArray_le h1 h2
    refine ⟨⟨hc1, hcle.trans h2⟩, ?_⟩
    have hsp := shortestCover_isSuperprimitive (T := T.take ℓ) (by simp; omega)
    have hcle' : shortestCoverLen (T.take ℓ) ≤ ℓ := hcle
    rw [coverArray_eq_shortestCoverLen rfl]
    simpa [List.take_take, Nat.min_eq_left hcle'] using hsp
  · rintro ⟨⟨h1, h2⟩, hsp⟩
    refine ⟨c, ⟨h1, h2⟩, ?_⟩
    have h := (isSuperprimitive_iff_shortestCoverLen_eq (T := T.take c) (by simp; omega)).mp hsp
    rwa [List.length_take_of_le h2] at h

/-- Exact count of superprimitive prefixes of `Fib_m` (`m ≥ 5`): `2 * m - 4`. -/
theorem fib_superprimitive_prefixes_card_eq {m : ℕ} (hm : 5 ≤ m) :
    ((Finset.Icc 1 (fibLen m)).filter
      (fun ℓ ↦ IsSuperprimitive ((fibWord m).take ℓ))).card = 2 * m - 4 := by
  set S := (Finset.Icc 1 (fibLen m)).filter (fun ℓ ↦ IsSuperprimitive ((fibWord m).take ℓ))
  set A : Finset ℕ := {1, 2, 3, 5}
  set B : Finset ℕ := (Finset.Icc 4 m).image (fun k ↦ fibLen k - 1)
  set C : Finset ℕ := (Finset.Icc 4 (m - 2)).image (fun k ↦ 2 * fibLen k - 1)
  have hS_eq : S = A ∪ B ∪ C := by
    ext ℓ
    simp only [S, A, B, C, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsp⟩
      rw [fibWord_take_eq_infFibPrefix (by omega) h2, fib_isSuperprimitive_iff h1] at hsp
      rcases hsp with hA | ⟨k, hk4, rfl⟩ | ⟨k, hk4, rfl⟩
      · left; left; exact hA
      · left; right
        refine ⟨k, ⟨hk4, ?_⟩, rfl⟩
        by_contra hgt
        have hlt := fibLen_strictMono (by omega) (show m < k by omega)
        have hFm1 : 1 ≤ fibLen m := fibLen_pos m
        -- `F_k - 1 > F_m` whenever `k > m ≥ 5` because `F_{m+1} = F_m + F_{m-1} ≥ F_m + 5`!
        have hFm1_ge : 5 ≤ fibLen (m - 1) := fibLen_mono (show 4 ≤ m - 1 by omega)
        have hFm_succ : fibLen (m + 1) = fibLen m + fibLen (m - 1) := by
          have := fibLen_add_two (m - 1)
          rwa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at this
        have hle_k : fibLen (m + 1) ≤ fibLen k := fibLen_mono (by omega)
        omega
      · right
        refine ⟨k, ⟨hk4, ?_⟩, rfl⟩
        by_contra hgt
        have hkm : m - 1 ≤ k := by omega
        have h1' : fibLen (m - 1) ≤ fibLen k := fibLen_mono hkm
        have hFm : fibLen m = fibLen (m - 1) + fibLen (m - 2) := by
          have := fibLen_add_two (m - 2)
          rwa [show m - 2 + 2 = m by omega, show m - 2 + 1 = m - 1 by omega] at this
        have hF2_ge : 3 ≤ fibLen (m - 2) := fibLen_mono (show 3 ≤ m - 2 by omega)
        have hF1_ge : 5 ≤ fibLen (m - 1) := fibLen_mono (show 4 ≤ m - 1 by omega)
        have hlt' : fibLen (m - 2) + 1 < fibLen (m - 1) := by
          have h3 : fibLen (m - 1) = fibLen (m - 2) + fibLen (m - 3) := by
            have := fibLen_add_two (m - 3)
            rwa [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] at this
          have h4 : 2 ≤ fibLen (m - 3) := fibLen_mono (show 2 ≤ m - 3 by omega)
          omega
        omega
    · intro h
      have hbound : 1 ≤ ℓ ∧ ℓ ≤ fibLen m := by
        rcases h with (hA | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩
        · have h5 : 5 ≤ fibLen m := fibLen_mono (by omega : 4 ≤ m)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl | rfl <;> omega
        · have hlo : 5 ≤ fibLen k := fibLen_mono hk1
          have hhi : fibLen k ≤ fibLen m := fibLen_mono hk2
          omega
        · have hlo : 5 ≤ fibLen k := fibLen_mono hk1
          have hhi : fibLen (k + 2) ≤ fibLen m := fibLen_mono (by omega)
          have h1' : fibLen (k + 2) = fibLen (k + 1) + fibLen k := fibLen_add_two k
          have h2' : fibLen k < fibLen (k + 1) := fibLen_strictMono (by omega) (by omega)
          omega
      refine ⟨hbound, ?_⟩
      rw [fibWord_take_eq_infFibPrefix (by omega) hbound.2, fib_isSuperprimitive_iff hbound.1]
      rcases h with (hA | ⟨k, ⟨hk1, _⟩, rfl⟩) | ⟨k, ⟨hk1, _⟩, rfl⟩
      · left; exact hA
      · right; left; exact ⟨k, hk1, rfl⟩
      · right; right; exact ⟨k, hk1, rfl⟩
  have hA_card : A.card = 4 := by decide
  have hB_card : B.card = m - 3 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha5 : 5 ≤ fibLen a := fibLen_mono ha.1
      have hb5 : 5 ≤ fibLen b := fibLen_mono hb.1
      have heq : fibLen a = fibLen b := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := fibLen_strictMono (by omega) hlt; omega
      · have := fibLen_strictMono (by omega) hgt; omega
  have hC_card : C.card = m - 5 := by
    rw [Finset.card_image_of_injOn]
    · simp; omega
    · intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha5 : 5 ≤ fibLen a := fibLen_mono ha.1
      have hb5 : 5 ≤ fibLen b := fibLen_mono hb.1
      have heq : fibLen a = fibLen b := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := fibLen_strictMono (by omega) hlt; omega
      · have := fibLen_strictMono (by omega) hgt; omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [B, Finset.mem_image, Finset.mem_Icc] at hxB
    obtain ⟨k, ⟨hk4, _⟩, rfl⟩ := hxB
    by_cases hk4_eq : k = 4
    · subst hk4_eq; simp [A] at hxA
    · have hge : 8 ≤ fibLen k := fibLen_mono (show 5 ≤ k by omega)
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with h | h | h | h <;> omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro x hxA hxC
    simp only [C, Finset.mem_image, Finset.mem_Icc] at hxC
    obtain ⟨k, ⟨hk4, _⟩, rfl⟩ := hxC
    have hge : 5 ≤ fibLen k := fibLen_mono hk4
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    rcases hxA with h | h | h | h <;> omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp only [B, C, Finset.mem_image, Finset.mem_Icc] at hxB hxC
    obtain ⟨j, ⟨hj4, _⟩, rfl⟩ := hxB
    obtain ⟨k, ⟨hk4, _⟩, heq⟩ := hxC
    have hlo : fibLen (k + 1) < 2 * fibLen k := by
      have h1 : fibLen (k + 1) = fibLen k + fibLen (k - 1) := by
        have := fibLen_add_two (k - 1)
        rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at this
      have h2 : fibLen (k - 1) < fibLen k := fibLen_strictMono (by omega) (by omega)
      omega
    have hhi : 2 * fibLen k < fibLen (k + 2) := by
      have h1 : fibLen (k + 2) = fibLen (k + 1) + fibLen k := fibLen_add_two k
      have h2 : fibLen k < fibLen (k + 1) := fibLen_strictMono (by omega) (by omega)
      omega
    have hFk5 : 5 ≤ fibLen k := fibLen_mono hk4
    have hFj5 : 5 ≤ fibLen j := fibLen_mono hj4
    have heq2 : fibLen j = 2 * fibLen k := by omega
    by_cases hjk : j ≤ k + 1
    · have := fibLen_mono hjk; omega
    · have := fibLen_mono (show k + 2 ≤ j by omega); omega
  rw [hS_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB, hA_card, hB_card, hC_card]
  omega

/-- **Corollary `\label{cor}` (Part 1 & 2)** (`main.tex:379-381`): for any `m ≥ 1`, both the number
of distinct values in `Cov_{Fib_m}` and the number of superprimitive prefixes of `Fib_m` are
`Θ(m)` (explicitly bounded between `m` and `2 * m`). -/
theorem fib_coverArray_distinct_and_superprimitive_theta {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.Icc 1 (fibLen m)).image (coverArray (fibWord m))).card =
      ((Finset.Icc 1 (fibLen m)).filter
        (fun ℓ ↦ IsSuperprimitive ((fibWord m).take ℓ))).card ∧
    m ≤ ((Finset.Icc 1 (fibLen m)).image (coverArray (fibWord m))).card ∧
    ((Finset.Icc 1 (fibLen m)).image (coverArray (fibWord m))).card ≤ 2 * m := by
  have heq : (Finset.Icc 1 (fibLen m)).image (coverArray (fibWord m)) =
      (Finset.Icc 1 (fibLen m)).filter (fun ℓ ↦ IsSuperprimitive ((fibWord m).take ℓ)) :=
    coverArray_image_eq_superprimitive (fibWord m)
  rw [heq]
  refine ⟨rfl, ?_⟩
  by_cases hm5 : 5 ≤ m
  · have hcard := fib_superprimitive_prefixes_card_eq hm5
    rw [hcard]
    omega
  · interval_cases m <;> decide

/-- **Corollary `\label{cor}` (Part 3)** (`main.tex:379-381`): for all `m ≥ 1` and all
`ℓ ∈ [5 .. F_m)`, `Cov_{Fib_m}[ℓ] + 1 ≠ Cov_{Fib_m}[ℓ + 1]`. -/
theorem fib_coverArray_no_consecutive {m ℓ : ℕ} (hm : 1 ≤ m)
    (hlo : 5 ≤ ℓ) (hhi : ℓ < fibLen m) :
    coverArray (fibWord m) ℓ + 1 ≠ coverArray (fibWord m) (ℓ + 1) := by
  rw [coverArray_fibWord_eq hm hhi.le, coverArray_fibWord_eq hm hhi]
  -- Prove for all `ℓ ≥ 5` by strong induction on `ℓ`!
  suffices hmain : ∀ n, 5 ≤ n →
      shortestCoverLen (infFibPrefix n) + 1 ≠ shortestCoverLen (infFibPrefix (n + 1)) from
    hmain ℓ hlo
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn5
    by_cases hn9 : n ≤ 9
    · interval_cases n <;> decide
    · -- Find `k ≥ 5` with `F_k ≤ n < F_{k+1}`!
      have hex_k : ∃ k, 5 ≤ k ∧ fibLen k ≤ n ∧ n < fibLen (k + 1) := by
        set ks := (Finset.range (n + 2)).filter fun j ↦ fibLen j ≤ n
        have h5 : 5 ∈ ks := by
          simp only [ks, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, by simp; omega⟩
        set k := ks.max' ⟨5, h5⟩
        have hk_mem := Finset.max'_mem ks ⟨5, h5⟩
        have hk5 : 5 ≤ k := Finset.le_max' ks 5 h5
        simp only [ks, Finset.mem_filter, Finset.mem_range] at hk_mem
        refine ⟨k, hk5, hk_mem.2, ?_⟩
        by_contra hge
        have hk1 : k + 1 ∈ ks := by
          simp only [ks, Finset.mem_filter, Finset.mem_range]
          exact ⟨by have := fibLen_ge_self (k + 1); omega, by omega⟩
        have := Finset.le_max' ks (k + 1) hk1
        omega
      obtain ⟨k, hk5, hlo_k, hhi_k⟩ := hex_k
      obtain ⟨hFk, hFk1⟩ := fibLen_sub_recurrences (show 2 ≤ k by omega)
      have hF2 : 3 ≤ fibLen (k - 2) := fibLen_mono (show 3 ≤ k - 2 by omega)
      have hF1 : 5 ≤ fibLen (k - 1) := fibLen_mono (show 4 ≤ k - 1 by omega)
      have hFk8 : 8 ≤ fibLen k := fibLen_mono hk5
      -- Case 1: `n = F_k` (`Cov[F_k] ∈ {3, 5}`, while `Cov[F_k + 1] ∈ {3, 9}`!).
      by_cases hn_eq : n = fibLen k
      · subst hn_eq
        have hval_n := fib_shortestCoverLen_fibLen (by omega : 3 ≤ k)
        -- Compute `Cov[F_k + 1]` by induction on `k ≥ 5`!
        have hsucc_fib : ∀ j, 4 ≤ j →
            shortestCoverLen (infFibPrefix (fibLen j + 1)) = if Odd j then 9 else 3 := by
          intro j
          induction j using Nat.strong_induction_on with
          | ind j ihj =>
            intro hj4
            match j with
            | 0 | 1 | 2 | 3 => omega
            | 4 => decide
            | 5 => decide
            | j + 6 =>
              have h1 : fibLen (j + 6) = fibLen (j + 5) + fibLen (j + 4) := fibLen_add_two (j + 4)
              have h2 : fibLen (j + 7) = fibLen (j + 6) + fibLen (j + 5) := fibLen_add_two (j + 5)
              have h0 : fibLen (j + 5) = fibLen (j + 4) + fibLen (j + 3) := fibLen_add_two (j + 3)
              have hF3 : 3 ≤ fibLen (j + 3) := fibLen_mono (show 3 ≤ j + 3 by omega)
              have hF4 : 5 ≤ fibLen (j + 4) := fibLen_mono (show 4 ≤ j + 4 by omega)
              have hF5 : 8 ≤ fibLen (j + 5) := fibLen_mono (show 5 ≤ j + 5 by omega)
              have hF3_lt : fibLen (j + 4) < fibLen (j + 5) :=
                fibLen_strictMono (by omega) (by omega)
              have hsub_idx1 : j + 6 + 1 = j + 7 := by omega
              have hsub_idx2 : j + 6 - 1 = j + 5 := by omega
              have hrec := fib_shortestCoverLen_rec (k := j + 6) (ℓ := fibLen (j + 6) + 1)
                (by omega) (by omega) (by rw [hsub_idx1]; omega)
                (by rw [hsub_idx1]; omega) (by rw [hsub_idx2]; omega)
              have hsub : fibLen (j + 6) + 1 - fibLen (j + 6 - 1) = fibLen (j + 4) + 1 := by
                rw [hsub_idx2]; omega
              rw [hrec, hsub, ihj (j + 4) (by omega) (by omega)]
              have hodd : Odd (j + 6) ↔ Odd (j + 4) := by
                rw [show j + 6 = (j + 4) + 2 by omega, Nat.odd_add]; simp
              simp [hodd]
        rw [hval_n, hsucc_fib k (by omega)]
        split_ifs <;> omega
      -- Case 2: `n + 1 = F_{k+1}` (`Cov[n] = n ≥ 10`, `Cov[n + 1] ∈ {3, 5}`).
      · by_cases hn_top : n = fibLen (k + 1) - 1
        · rw [hn_top, fib_shortestCoverLen_sub_one (by omega),
            show fibLen (k + 1) - 1 + 1 = fibLen (k + 1) by omega,
            fib_shortestCoverLen_fibLen (by omega)]
          split_ifs <;> omega
        -- Case 3: `n = 2 * F_{k-1} - 1` (`Cov[n] = n ≥ 9`, `Cov[n + 1] = Cov[F_{k-1}] ∈ {3, 5}`).
        · by_cases hn_mid : n = 2 * fibLen (k - 1) - 1
          · rw [hn_mid, fib_shortestCoverLen_two_mul_sub_one (by omega)]
            have hrec := fib_shortestCoverLen_rec (k := k) (ℓ := 2 * fibLen (k - 1))
              (by omega) (by omega) (by omega) (by omega) (by omega)
            rw [show 2 * fibLen (k - 1) - 1 + 1 = 2 * fibLen (k - 1) by omega, hrec,
              show 2 * fibLen (k - 1) - fibLen (k - 1) = fibLen (k - 1) by omega,
              fib_shortestCoverLen_fibLen (by omega)]
            split_ifs <;> omega
          -- Case 4: `n + 1 = 2 * F_{k-1} - 1` (`Cov[n + 1] = n + 1`, `Cov[n] ≤ n - F_{k-1} < n`).
          · by_cases hn_premid : n + 1 = 2 * fibLen (k - 1) - 1
            · rw [hn_premid, fib_shortestCoverLen_two_mul_sub_one (by omega),
                fib_shortestCoverLen_rec (by omega) (by omega) hhi_k hn_top hn_mid]
              have hle := shortestCoverLen_le_length
                (T := infFibPrefix (n - fibLen (k - 1))) (by simp; omega)
              rw [length_infFibPrefix] at hle
              omega
            -- Case 5: `n + 1 = F_{k+1} - 1` (`Cov[n + 1] = n + 1`, `Cov[n] ≤ n - F_{k-1} < n`).
            · by_cases hn_pretop : n + 1 = fibLen (k + 1) - 1
              · rw [hn_pretop, fib_shortestCoverLen_sub_one (by omega),
                  fib_shortestCoverLen_rec (by omega) (by omega) hhi_k hn_top hn_mid]
                have hle := shortestCoverLen_le_length
                  (T := infFibPrefix (n - fibLen (k - 1))) (by simp; omega)
                rw [length_infFibPrefix] at hle
                omega
              -- Case 6: Both `n` and `n + 1` use the recursion `ℓ ↦ ℓ - F_{k-1}`!
              · have hrec1 := fib_shortestCoverLen_rec (by omega) (by omega) hhi_k hn_top hn_mid
                have hrec2 := fib_shortestCoverLen_rec (k := k) (ℓ := n + 1)
                  (by omega) (by omega) (by omega) hn_pretop hn_premid
                rw [hrec1, hrec2,
                  show n + 1 - fibLen (k - 1) = (n - fibLen (k - 1)) + 1 by omega]
                by_cases hsub5 : 5 ≤ n - fibLen (k - 1)
                · exact ih (n - fibLen (k - 1)) (by omega) hsub5
                · -- Note `n - F_{k-1} > F_k - F_{k-1} = F_{k-2} ≥ 3`, so `n - F_{k-1} = 4`!
                  have h4 : n - fibLen (k - 1) = 4 := by omega
                  -- Wait: if `n - F_{k-1} = 4`, then `F_{k-2} = 3` (so `k = 5`, `n = 4 + 5 = 9`),
                  -- which was already handled by `hn9 : ¬ n ≤ 9`!
                  have hF2_ge5 : k = 5 ∨ 5 ≤ fibLen (k - 2) := by
                    by_cases hk5eq : k = 5
                    · left; exact hk5eq
                    · right; exact fibLen_mono (show 4 ≤ k - 2 by omega)
                  rcases hF2_ge5 with rfl | hge5
                  · simp at h4; omega
                  · omega

end Papers.arxiv_2409_14559

end
