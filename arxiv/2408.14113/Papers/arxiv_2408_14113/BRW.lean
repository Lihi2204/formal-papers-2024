module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debrup Chakraborty, Sebati Ghosh,
   Cuauhtemoc Mancillas-Lopez, Palash Sarkar, "Fast Low Level Disk Encryption Using FPGAs",
   arXiv:2408.14113, https://arxiv.org/abs/2408.14113. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.HashFamily
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2408_14113.Horner
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Bernstein–Rabin–Winograd (BRW) Polynomials, Complexity, and FAST BRW Hashes (`arXiv:2408.14113`)

Formalizes the recursive Bernstein–Rabin–Winograd (`BRW`) polynomial family (Section 2.1,
lines 252–268), its exact field-multiplication and squaring complexity via `PolyCircuit`
(`⌊m/2⌋` multiplications and `⌊lg m⌋` squarings for `m ≥ 3`, specializing to `127` multiplications
and `7` squarings for `m = 255`, line 575), the monic polynomial degree characterization, and the
XOR-universal (`Δ`-universal) bounds for the FAST BRW hash functions `h_τ` and `h'_τ`
(Equations `eqn-Fx-brw` and `eqn-Fx-brw1`, lines 380–384).

## Main definitions

* `Papers.arxiv_2408_14113.brw`: recursive `BRW_τ(Y₁, …, Y_m)` evaluation over any semiring.
* `Papers.arxiv_2408_14113.brwCircuit`: explicit `PolyCircuit m` evaluating `BRW_τ` with
  exactly `⌊m/2⌋` multiplications and `⌊lg m⌋` squarings (for `m ≥ 3`).
* `Papers.arxiv_2408_14113.brwPoly`: formal polynomial in `R[X]` evaluating to `brw τ Y`.
* `Papers.arxiv_2408_14113.fastBrwHash`, `fastBrwHash'`: the FAST BRW hash functions
  `h_τ(T, X) = τ · BRW_τ(X, T)` and `h'_τ(T, X) = τ² · BRW_τ(X, T)`.

## Main results

* `Papers.arxiv_2408_14113.brw_split`: recursive splitting identity for any `t = 2^k ≥ 4` with
  `t ≤ m < 2t`.
* `Papers.arxiv_2408_14113.eval_brwCircuit`, `mulCount_brwCircuit`, `maxSqDepth_brwCircuit`,
  `brwCircuit_255_counts`: exact arithmetic complexity of `BRW` vs `Horner`.
* `Papers.arxiv_2408_14113.brwPoly_monic_and_natDegree`: for `m ≥ 3`, `brwPoly Y` is monic of
  degree `2^(⌊lg m⌋ + 1) - 1`.
* `Papers.arxiv_2408_14113.brwPoly_sub_ne_zero_and_natDegree_le`: distinct equal-length inputs
  yield a nonzero difference polynomial of bounded degree.
* `Papers.arxiv_2408_14113.isDeltaUniversalHash_fastBrwHash`,
  `isDeltaUniversalHash_fastBrwHash'`: `Δ`-universality (AXU bounds) of `h_τ` and `h'_τ`.
-/

public section

namespace Papers.arxiv_2408_14113

open Polynomial
open scoped ENNReal

/-! ### Auxiliary `Nat.log 2` lemmas for the BRW split point `t = 2^(⌊lg m⌋)` -/

private theorem two_le_log_two {m : ℕ} (hm : 4 ≤ m) : 2 ≤ Nat.log 2 m :=
  Nat.le_log_of_pow_le (by omega) hm

private theorem four_le_pow_log_two {m : ℕ} (hm : 4 ≤ m) : 4 ≤ 2 ^ Nat.log 2 m :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by omega) (two_le_log_two hm)

private theorem pow_log_two_le {m : ℕ} (hm : 0 < m) : 2 ^ Nat.log 2 m ≤ m :=
  Nat.pow_log_le_self 2 (by omega)

private theorem lt_two_mul_pow_log_two {m : ℕ} : m < 2 * 2 ^ Nat.log 2 m := by
  have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
  rw [pow_succ'] at h
  exact h

private theorem brw_split_bounds {m : ℕ} (hm4 : 4 ≤ m) :
    2 ≤ Nat.log 2 m ∧ 4 ≤ 2 ^ Nat.log 2 m ∧
      2 ^ Nat.log 2 m ≤ m ∧ m < 2 * 2 ^ Nat.log 2 m :=
  ⟨two_le_log_two hm4, four_le_pow_log_two hm4, pow_log_two_le (by omega),
    lt_two_mul_pow_log_two⟩

private theorem log_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 (2 ^ k - 1) = k - 1 := by
  rw [Nat.log_eq_iff (Or.inr ⟨by omega, by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega⟩)]
  have hpow : 2 ^ (k - 1 + 1) = 2 ^ k := by congr 1; omega
  rw [hpow]
  have h2 : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  exact ⟨by omega, by omega⟩

/-! ### Recursive definition of `BRW` polynomials (Section 2.1, lines 252–264) -/

/-- Bernstein–Rabin–Winograd (`BRW`) polynomial evaluation `BRW_τ(Y₁, …, Y_m)`
(`main.tex` lines 253–264):
* `BRW_τ() = 0`,
* `BRW_τ(Y₁) = Y₁`,
* `BRW_τ(Y₁, Y₂) = Y₁ τ + Y₂`,
* `BRW_τ(Y₁, Y₂, Y₃) = (τ + Y₁)(τ² + Y₂) + Y₃`,
* for `m ≥ 4` and `t = 2^⌊lg m⌋ ∈ {4, 8, 16, …}` (`t ≤ m < 2t`),
  `BRW_τ(Y₁, …, Y_m) = BRW_τ(Y₁, …, Y_{t-1}) · (τ^t + Y_t) + BRW_τ(Y_{t+1}, …, Y_m)`. -/
def brw {R : Type*} [Semiring R] (τ : R) (Y : List R) : R :=
  if h0 : Y.length = 0 then
    0
  else if h1 : Y.length = 1 then
    Y[0]'(by omega)
  else if h2 : Y.length = 2 then
    Y[0]'(by omega) * τ + Y[1]'(by omega)
  else if h3 : Y.length = 3 then
    (τ + Y[0]'(by omega)) * (τ ^ 2 + Y[1]'(by omega)) + Y[2]'(by omega)
  else
    let t := 2 ^ Nat.log 2 Y.length
    have hm4 : 4 ≤ Y.length := by omega
    have ht4 : 4 ≤ t := four_le_pow_log_two hm4
    have htm : t ≤ Y.length := pow_log_two_le (by omega)
    brw τ (Y.take (t - 1)) * (τ ^ t + Y[t - 1]'(by omega)) + brw τ (Y.drop t)
termination_by Y.length
decreasing_by
  · simp only [List.length_take]
    omega
  · simp only [List.length_drop]
    omega

/-- `BRW_τ() = 0` (`main.tex` line 256). -/
@[simp]
theorem brw_nil {R : Type*} [Semiring R] (τ : R) : brw τ [] = 0 := by
  rw [brw]
  simp

/-- `BRW_τ(Y₁) = Y₁` (`main.tex` line 257). -/
@[simp]
theorem brw_one {R : Type*} [Semiring R] (τ y₁ : R) : brw τ [y₁] = y₁ := by
  rw [brw]
  simp

/-- `BRW_τ(Y₁, Y₂) = Y₁ τ + Y₂` (`main.tex` line 258). -/
@[simp]
theorem brw_two {R : Type*} [Semiring R] (τ y₁ y₂ : R) : brw τ [y₁, y₂] = y₁ * τ + y₂ := by
  rw [brw]
  simp

/-- `BRW_τ(Y₁, Y₂, Y₃) = (τ + Y₁)(τ² + Y₂) + Y₃` (`main.tex` line 259). -/
@[simp]
theorem brw_three {R : Type*} [Semiring R] (τ y₁ y₂ y₃ : R) :
    brw τ [y₁, y₂, y₃] = (τ + y₁) * (τ ^ 2 + y₂) + y₃ := by
  rw [brw]
  simp

/-- Recursive splitting equation for `BRW_τ` (`main.tex` lines 260–263): for any `t = 2^k` with
`2 ≤ k` (i.e. `t ∈ {4, 8, 16, …}`) and `t ≤ Y.length < 2 * t`,
`BRW_τ(Y) = BRW_τ(Y₁, …, Y_{t-1}) · (τ^t + Y_t) + BRW_τ(Y_{t+1}, …, Y_m)`. -/
theorem brw_split {R : Type*} [Semiring R] (τ : R) (Y : List R) {k : ℕ}
    (hk : 2 ≤ k) (hle : 2 ^ k ≤ Y.length) (hlt : Y.length < 2 * 2 ^ k) :
    brw τ Y =
      brw τ (Y.take (2 ^ k - 1)) * (τ ^ (2 ^ k) + Y[2 ^ k - 1]'(by
        have : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega)) +
        brw τ (Y.drop (2 ^ k)) := by
  have ht4 : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hm4 : 4 ≤ Y.length := le_trans ht4 hle
  have hlog : Nat.log 2 Y.length = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
    refine ⟨hle, ?_⟩
    rw [pow_succ']
    exact hlt
  rw [brw]
  have h0 : Y.length ≠ 0 := by omega
  have h1 : Y.length ≠ 1 := by omega
  have h2 : Y.length ≠ 2 := by omega
  have h3 : Y.length ≠ 3 := by omega
  simp only [h0, h1, h2, h3, ↓reduceDIte, hlog]

/-! ### Arithmetic circuit and exact multiplication/squaring complexity (lines 265–268, 575) -/

/-- Explicit `PolyCircuit m` evaluating `BRW_τ(Y₁, …, Y_m)` using `⌊m/2⌋` field multiplications
and `⌊lg m⌋` shared squarings `τ², τ⁴, …` for `m ≥ 3` (`main.tex` lines 265–268). -/
def brwCircuit (m : ℕ) : PolyCircuit m :=
  if h0 : m = 0 then
    .zero
  else if h1 : m = 1 then
    .input ⟨0, by omega⟩
  else if h2 : m = 2 then
    .add (.mul (.input ⟨0, by omega⟩) (.tauPow2 0)) (.input ⟨1, by omega⟩)
  else if h3 : m = 3 then
    .add
      (.mul
        (.add (.tauPow2 0) (.input ⟨0, by omega⟩))
        (.add (.tauPow2 1) (.input ⟨1, by omega⟩)))
      (.input ⟨2, by omega⟩)
  else
    let k := Nat.log 2 m
    let t := 2 ^ k
    have hm4 : 4 ≤ m := by omega
    have ht4 : 4 ≤ t := four_le_pow_log_two hm4
    have htm : t ≤ m := pow_log_two_le (by omega)
    let left := (brwCircuit (t - 1)).mapInputs (fun i : Fin (t - 1) => ⟨i.val, by omega⟩)
    let mid := PolyCircuit.add (.tauPow2 k) (.input ⟨t - 1, by omega⟩)
    let right := (brwCircuit (m - t)).mapInputs (fun i : Fin (m - t) => ⟨t + i.val, by omega⟩)
    .add (.mul left mid) right
termination_by m
decreasing_by
  · have := four_le_pow_log_two (by omega : 4 ≤ m)
    have := pow_log_two_le (by omega : 0 < m)
    omega
  · have := four_le_pow_log_two (by omega : 4 ≤ m)
    have := pow_log_two_le (by omega : 0 < m)
    omega

/-- Semantic correctness: `brwCircuit m` evaluates identically to `brw τ (List.ofFn Y)` over any
semiring `R`. -/
theorem eval_brwCircuit {R : Type*} [Semiring R] (τ : R) (m : ℕ) (Y : Fin m → R) :
    (brwCircuit m).eval τ Y = brw τ (List.ofFn Y) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0
      rw [brwCircuit]
      simp
    · by_cases h1 : m = 1
      · subst h1
        rw [brwCircuit]
        simp [List.ofFn_succ]
      · by_cases h2 : m = 2
        · subst h2
          rw [brwCircuit]
          simp [List.ofFn_succ]
        · by_cases h3 : m = 3
          · subst h3
            rw [brwCircuit]
            simp [List.ofFn_succ]
          · have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            rw [brwCircuit]
            simp only [h0, h1, h2, h3, ↓reduceDIte, PolyCircuit.eval_add, PolyCircuit.eval_mul,
              PolyCircuit.eval_mapInputs, PolyCircuit.eval_tauPow2, PolyCircuit.eval_input]
            have hleft_eq :
                (List.ofFn (Y ∘ fun i : Fin (t - 1) => (⟨i.val, by omega⟩ : Fin m))) =
                  (List.ofFn Y).take (t - 1) := by
              refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
              · simp; omega
              · simp
            have hright_eq :
                (List.ofFn (Y ∘ fun i : Fin (m - t) => (⟨t + i.val, by omega⟩ : Fin m))) =
                  (List.ofFn Y).drop t := by
              refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
              · simp
              · simp
            have hih_left :=
              ih (t - 1) (by omega) (Y ∘ fun i : Fin (t - 1) => ⟨i.val, by omega⟩)
            have hih_right :=
              ih (m - t) (by omega) (Y ∘ fun i : Fin (m - t) => ⟨t + i.val, by omega⟩)
            rw [hih_left, hih_right, hleft_eq, hright_eq]
            rw [brw_split τ (List.ofFn Y) hk2 (by simpa using htm) (by simpa using hlt)]
            simp
            rfl

/-- Exact multiplication count of `BRW` (`main.tex` Section 2.1, line 266):
for all `m : ℕ` (and in particular all `m ≥ 3`), evaluating `BRW_τ(Y₁, …, Y_m)` via `brwCircuit m`
uses **exact** `⌊m/2⌋` field multiplications. -/
theorem mulCount_brwCircuit (m : ℕ) : (brwCircuit m).mulCount = m / 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0; rw [brwCircuit]; simp
    · by_cases h1 : m = 1
      · subst h1; rw [brwCircuit]; simp
      · by_cases h2 : m = 2
        · subst h2; rw [brwCircuit]; simp
        · by_cases h3 : m = 3
          · subst h3; rw [brwCircuit]; simp
          · have ⟨hk2, ht4, htm, _⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            have ht_even : 2 ∣ t := dvd_pow_self 2 (by omega)
            rw [brwCircuit]
            simp only [h0, h1, h2, h3, ↓reduceDIte, PolyCircuit.mulCount_add,
              PolyCircuit.mulCount_mul, PolyCircuit.mulCount_mapInputs,
              PolyCircuit.mulCount_tauPow2, PolyCircuit.mulCount_input]
            rw [ih (t - 1) (by omega), ih (m - t) (by omega)]
            omega

private theorem maxSqDepth_brwCircuit_le (m : ℕ) :
    (brwCircuit m).maxSqDepth ≤ Nat.log 2 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h0 : m = 0
    · subst h0; rw [brwCircuit]; simp
    · by_cases h1 : m = 1
      · subst h1; rw [brwCircuit]; simp
      · by_cases h2 : m = 2
        · subst h2; rw [brwCircuit]; simp
        · by_cases h3 : m = 3
          · subst h3
            rw [brwCircuit]
            have hlog3 : Nat.log 2 3 = 1 := by decide
            simp [hlog3]
          · have ⟨_, ht4, htm, _⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            rw [brwCircuit]
            simp only [h0, h1, h2, h3, ↓reduceDIte, PolyCircuit.maxSqDepth_add,
              PolyCircuit.maxSqDepth_mul, PolyCircuit.maxSqDepth_mapInputs,
              PolyCircuit.maxSqDepth_tauPow2, PolyCircuit.maxSqDepth_input]
            have hL : (brwCircuit (t - 1)).maxSqDepth ≤ Nat.log 2 m :=
              (ih (t - 1) (by omega)).trans (Nat.log_mono_right (by omega))
            have hR : (brwCircuit (m - t)).maxSqDepth ≤ Nat.log 2 m :=
              (ih (m - t) (by omega)).trans (Nat.log_mono_right (by omega))
            exact max_le (max_le hL (max_le le_rfl (Nat.zero_le _))) hR

/-- Exact squaring count of `BRW` (`main.tex` Section 2.1, line 267):
for all `m ≥ 3`, evaluating `BRW_τ(Y₁, …, Y_m)` via `brwCircuit m` requires **exact** `⌊lg m⌋`
additional field squarings to compute `τ², τ⁴, …, τ^(2^⌊lg m⌋)`. -/
theorem maxSqDepth_brwCircuit {m : ℕ} (hm : 3 ≤ m) :
    (brwCircuit m).maxSqDepth = Nat.log 2 m := by
  apply le_antisymm (maxSqDepth_brwCircuit_le m)
  by_cases h3 : m = 3
  · subst h3
    rw [brwCircuit]
    have hlog3 : Nat.log 2 3 = 1 := by decide
    simp [hlog3]
  · have hm4 : 4 ≤ m := by omega
    have h0 : m ≠ 0 := by omega
    have h1 : m ≠ 1 := by omega
    have h2 : m ≠ 2 := by omega
    rw [brwCircuit]
    simp only [h0, h1, h2, h3, ↓reduceDIte, PolyCircuit.maxSqDepth_add,
      PolyCircuit.maxSqDepth_mul, PolyCircuit.maxSqDepth_mapInputs,
      PolyCircuit.maxSqDepth_tauPow2, PolyCircuit.maxSqDepth_input]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Concrete complexity comparison for the 4096-byte disk-encryption instantiation (`m = 255` hash
input blocks; `main.tex` Section 3, lines 463–466 and 575):
255-block `BRW` uses `127` field multiplications and `7` squarings, vs `254` field multiplications
for 255-block `Horner`. -/
theorem brwCircuit_255_counts :
    (brwCircuit 255).mulCount = 127 ∧
      (brwCircuit 255).maxSqDepth = 7 ∧
      (hornerCircuit 255).mulCount = 254 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mulCount_brwCircuit]
  · rw [maxSqDepth_brwCircuit (by omega)]
    decide
  · rw [mulCount_hornerCircuit]

/-! ### Formal BRW polynomial, monic degree, and `Δ`-universality of FAST BRW hashes -/

/-- Formal BRW polynomial `BRW_X(Y₁, …, Y_m) ∈ R[X]`, obtained by evaluating `brw` at `X : R[X]`
with constant coefficients `C Y_i`. -/
noncomputable def brwPoly {R : Type*} [Semiring R] (Y : List R) : R[X] :=
  brw Polynomial.X (Y.map Polynomial.C)

/-- Evaluating the formal polynomial `brwPoly Y` at `τ` equals `brw τ Y` over any commutative
semiring `R`. -/
theorem eval_brwPoly {R : Type*} [CommSemiring R] (τ : R) (Y : List R) :
    (brwPoly Y).eval τ = brw τ Y := by
  unfold brwPoly
  induction hlen : Y.length using Nat.strong_induction_on generalizing Y with
  | ind m ih =>
    by_cases h0 : m = 0
    · obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp
    · by_cases h1 : m = 1
      · rcases Y with _ | ⟨y₁, _ | _⟩
        · simp at hlen; omega
        · simp
        · simp at hlen; omega
      · by_cases h2 : m = 2
        · rcases Y with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩
          · simp at hlen; omega
          · simp at hlen; omega
          · simp
          · simp at hlen; omega
        · by_cases h3 : m = 3
          · rcases Y with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩
            · simp at hlen; omega
            · simp at hlen; omega
            · simp at hlen; omega
            · simp
            · simp at hlen; omega
          · have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            have hsplitP := brw_split (X : R[X]) (Y.map C) hk2
              (by simpa [List.length_map, hlen] using htm)
              (by simpa [List.length_map, hlen] using hlt)
            have hsplitV := brw_split τ Y hk2
              (by simpa [hlen] using htm)
              (by simpa [hlen] using hlt)
            rw [hsplitP, hsplitV]
            simp only [eval_add, eval_mul, eval_pow, eval_X, List.getElem_map, eval_C,
              ← List.map_take, ← List.map_drop]
            rw [ih (t - 1) (by omega) (Y.take (t - 1)) (by simp [List.length_take, hlen]; omega),
              ih (m - t) (by omega) (Y.drop t) (by simp [List.length_drop, hlen])]

private theorem brwPoly_split {R : Type*} [Semiring R] {Y : List R} (hY : 4 ≤ Y.length) :
    let t := 2 ^ Nat.log 2 Y.length
    brwPoly Y =
      brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by
        have ⟨_, ht4, htm, _⟩ := brw_split_bounds hY; omega))) +
        brwPoly (Y.drop t) := by
  have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds hY
  unfold brwPoly
  rw [brw_split X (Y.map C) hk2
    (by simpa [List.length_map] using htm)
    (by simpa [List.length_map] using hlt)]
  simp [List.map_take, List.map_drop]

/-- Upper bound on the degree of `brwPoly Y₁ - brwPoly Y₂` for distinct length-`m` lists:
`0` for `m ≤ 1`, `1` for `m = 2`, and `2^(⌊lg m⌋ + 1) - 2` for `m ≥ 3`. -/
def brwDiffDegreeBound (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else if m = 2 then 1 else 2 ^ (Nat.log 2 m + 1) - 2

/-- For `m = 255` hash input blocks (`m = 256` message blocks), `brwDiffDegreeBound 255 = 254`. -/
theorem brwDiffDegreeBound_255 : brwDiffDegreeBound 255 = 254 := by
  unfold brwDiffDegreeBound
  decide

private theorem brwPoly_natDegree_le_bound {F : Type*} [Field F] (Y : List F) :
    (brwPoly Y).natDegree ≤
      if Y.length ≤ 1 then 0 else if Y.length = 2 then 1 else 2 ^ (Nat.log 2 Y.length + 1) - 1 := by
  induction hlen : Y.length using Nat.strong_induction_on generalizing Y with
  | ind m ih =>
    by_cases h0 : m = 0
    · obtain rfl : Y = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [brwPoly, h0]
    · by_cases h1 : m = 1
      · rcases Y with _ | ⟨y₁, _ | _⟩
        · simp at hlen; omega
        · simp [brwPoly, h1]
        · simp at hlen; omega
      · by_cases h2 : m = 2
        · rcases Y with _ | ⟨y₁, _ | ⟨y₂, _ | _⟩⟩
          · simp at hlen; omega
          · simp at hlen; omega
          · rw [h2]
            simp only [brwPoly, List.map_cons, List.map_nil, brw_two]
            norm_num
            calc (C y₁ * X).natDegree
                ≤ (C y₁).natDegree + X.natDegree := natDegree_mul_le
              _ ≤ 1 := by simp
          · simp at hlen; omega
        · by_cases h3 : m = 3
          · rcases Y with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩
            · simp at hlen; omega
            · simp at hlen; omega
            · simp at hlen; omega
            · rw [h3]
              have hlog3 : Nat.log 2 3 = 1 := by decide
              simp only [brwPoly, List.map_cons, List.map_nil, brw_three, hlog3]
              norm_num
              have hd1 : (X + C y₁ : F[X]).natDegree ≤ 1 :=
                (natDegree_add_le _ _).trans (by simp)
              have hd2 : (X ^ 2 + C y₂ : F[X]).natDegree ≤ 2 :=
                (natDegree_add_le _ _).trans (by simp)
              calc ((X + C y₁) * (X ^ 2 + C y₂)).natDegree
                  ≤ (X + C y₁).natDegree + (X ^ 2 + C y₂).natDegree := natDegree_mul_le
                _ ≤ 3 := by omega
            · simp at hlen; omega
          · have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            have hsplit : brwPoly Y =
                brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega))) +
                  brwPoly (Y.drop t) := by
              simpa [hlen] using brwPoly_split (Y := Y) (by omega)
            rw [hsplit]
            have hLlen : (Y.take (t - 1)).length = t - 1 := by simp [hlen]; omega
            have hRlen : (Y.drop t).length = m - t := by simp [hlen]
            have hLdeg : (brwPoly (Y.take (t - 1))).natDegree ≤ t - 1 := by
              have h := ih (t - 1) (by omega) (Y.take (t - 1)) hLlen
              have hnot1 : ¬ (t - 1 ≤ 1) := by omega
              have hnot2 : t - 1 ≠ 2 := by omega
              simp only [hnot1, hnot2, ↓reduceIte] at h
              have hlogL : Nat.log 2 (t - 1) + 1 = Nat.log 2 m := by
                rw [log_two_pow_sub_one (by omega)]
                omega
              rw [hlogL] at h
              exact h
            have hRdeg : (brwPoly (Y.drop t)).natDegree ≤ t - 1 := by
              have h := ih (m - t) (by omega) (Y.drop t) hRlen
              by_cases hr1 : m - t ≤ 1
              · simp only [hr1, ↓reduceIte] at h; omega
              · by_cases hr2 : m - t = 2
                · simp [hr2] at h; omega
                · simp only [hr1, hr2, ↓reduceIte] at h
                  have hlogR : Nat.log 2 (m - t) + 1 ≤ Nat.log 2 m := by
                    have hle' : m - t ≤ t - 1 := by omega
                    have hmono := Nat.log_mono_right (b := 2) hle'
                    rw [log_two_pow_sub_one (by omega)] at hmono
                    omega
                  have hpowR : 2 ^ (Nat.log 2 (m - t) + 1) ≤ t :=
                    Nat.pow_le_pow_right (by omega) hlogR
                  omega
            have hmid : (X ^ t + C (Y[t - 1]'(by omega)) : F[X]).natDegree ≤ t :=
              (natDegree_add_le _ _).trans (by simp)
            have hnot1 : ¬ (m ≤ 1) := by omega
            have hnot2 : m ≠ 2 := by omega
            simp only [hnot1, hnot2, ↓reduceIte]
            have h2t : 2 ^ (Nat.log 2 m + 1) - 1 = 2 * t - 1 := by rw [pow_succ']
            rw [h2t]
            have hmul : (brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega)))).natDegree ≤
                2 * t - 1 := by
              have := natDegree_mul_le (p := brwPoly (Y.take (t - 1)))
                (q := X ^ t + C (Y[t - 1]'(by omega)))
              omega
            exact (natDegree_add_le _ _).trans (max_le hmul (by omega))

/-- **Monic degree theorem for `BRW`**: for every list `Y` of length `m ≥ 3` over any field `F`,
the formal polynomial `brwPoly Y ∈ F[X]` is **monic** of degree `2^(⌊lg m⌋ + 1) - 1`. -/
theorem brwPoly_monic_and_natDegree {F : Type*} [Field F] {Y : List F} (hY : 3 ≤ Y.length) :
    (brwPoly Y).Monic ∧ (brwPoly Y).natDegree = 2 ^ (Nat.log 2 Y.length + 1) - 1 := by
  induction hlen : Y.length using Nat.strong_induction_on generalizing Y with
  | ind m ih =>
    by_cases h3 : m = 3
    · rcases Y with _ | ⟨y₁, _ | ⟨y₂, _ | ⟨y₃, _ | _⟩⟩⟩
      · simp at hlen; omega
      · simp at hlen; omega
      · simp at hlen; omega
      · subst h3
        have hlog3 : Nat.log 2 3 = 1 := by decide
        have hmon1 : (X + C y₁ : F[X]).Monic := monic_X_add_C y₁
        have hlt2 : (C y₂ : F[X]).degree < (X ^ 2 : F[X]).degree := by
          calc (C y₂ : F[X]).degree ≤ 0 := degree_C_le
            _ < (X ^ 2 : F[X]).degree := by simp
        have hmon2 : (X ^ 2 + C y₂ : F[X]).Monic := (monic_X_pow 2).add_of_left hlt2
        have hdeg1 : (X + C y₁ : F[X]).natDegree = 1 := natDegree_X_add_C y₁
        have hdeg2 : (X ^ 2 + C y₂ : F[X]).natDegree = 2 := by
          rw [natDegree_add_eq_left_of_degree_lt hlt2, natDegree_X_pow]
        have hprod_mon : ((X + C y₁) * (X ^ 2 + C y₂) : F[X]).Monic := hmon1.mul hmon2
        have hprod_deg : ((X + C y₁) * (X ^ 2 + C y₂) : F[X]).natDegree = 3 := by
          rw [hmon1.natDegree_mul hmon2, hdeg1, hdeg2]
        have hltC : (C y₃ : F[X]).degree < ((X + C y₁) * (X ^ 2 + C y₂) : F[X]).degree := by
          rw [degree_eq_natDegree hprod_mon.ne_zero, hprod_deg]
          exact degree_C_le.trans_lt (by norm_cast)
        have hbrw3 : brwPoly [y₁, y₂, y₃] = (X + C y₁) * (X ^ 2 + C y₂) + C y₃ := by
          simp [brwPoly]
        rw [hbrw3]
        refine ⟨hprod_mon.add_of_left hltC, ?_⟩
        rw [natDegree_add_eq_left_of_degree_lt hltC, hprod_deg, hlog3]
        rfl
      · simp at hlen; omega
    · have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds (m := m) (by omega)
      let t := 2 ^ Nat.log 2 m
      have hsplit : brwPoly Y =
          brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega))) +
            brwPoly (Y.drop t) := by
        simpa [hlen] using brwPoly_split (Y := Y) (by omega)
      have hLlen : (Y.take (t - 1)).length = t - 1 := by simp [hlen]; omega
      have ⟨hLmon, hLdeg'⟩ := ih (t - 1) (by omega) (by omega) hLlen
      have hlogL : Nat.log 2 (t - 1) + 1 = Nat.log 2 m := by
        rw [log_two_pow_sub_one (by omega)]
        omega
      have hLdeg : (brwPoly (Y.take (t - 1))).natDegree = t - 1 := by
        rw [hlogL] at hLdeg'
        exact hLdeg'
      have hMlt : (C (Y[t - 1]'(by omega)) : F[X]).degree < (X ^ t : F[X]).degree :=
        calc (C (Y[t - 1]'(by omega)) : F[X]).degree ≤ 0 := degree_C_le
          _ < (X ^ t : F[X]).degree := by rw [degree_X_pow]; exact_mod_cast (by omega : 0 < t)
      have hMmon : (X ^ t + C (Y[t - 1]'(by omega)) : F[X]).Monic :=
        (monic_X_pow t).add_of_left hMlt
      have hMdeg : (X ^ t + C (Y[t - 1]'(by omega)) : F[X]).natDegree = t := by
        rw [natDegree_add_eq_left_of_degree_lt hMlt, natDegree_X_pow]
      have hPmon : (brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega)))).Monic :=
        hLmon.mul hMmon
      have hPdeg : (brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega)))).natDegree =
          2 * t - 1 := by
        rw [hLmon.natDegree_mul hMmon, hLdeg, hMdeg]
        omega
      have hRdeg : (brwPoly (Y.drop t)).natDegree ≤ t - 1 := by
        have h := brwPoly_natDegree_le_bound (Y.drop t)
        have hRlen : (Y.drop t).length = m - t := by simp [hlen]
        rw [hRlen] at h
        by_cases hr1 : m - t ≤ 1
        · simp only [hr1, ↓reduceIte] at h; omega
        · by_cases hr2 : m - t = 2
          · simp [hr2] at h; omega
          · simp only [hr1, hr2, ↓reduceIte] at h
            have hlogR : Nat.log 2 (m - t) + 1 ≤ Nat.log 2 m := by
              have hmono := Nat.log_mono_right (b := 2) (by omega : m - t ≤ t - 1)
              rw [log_two_pow_sub_one (by omega)] at hmono
              omega
            have hpowR : 2 ^ (Nat.log 2 (m - t) + 1) ≤ t :=
              Nat.pow_le_pow_right (by omega) hlogR
            omega
      have hRlt : (brwPoly (Y.drop t)).degree <
          (brwPoly (Y.take (t - 1)) * (X ^ t + C (Y[t - 1]'(by omega)))).degree := by
        by_cases hR0 : brwPoly (Y.drop t) = 0
        · rw [hR0, degree_zero, degree_eq_natDegree hPmon.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hR0, degree_eq_natDegree hPmon.ne_zero, hPdeg]
          exact_mod_cast (by omega : (brwPoly (Y.drop t)).natDegree < 2 * t - 1)
      rw [hsplit]
      refine ⟨hPmon.add_of_left hRlt, ?_⟩
      rw [natDegree_add_eq_left_of_degree_lt hRlt, hPdeg]
      change 2 * 2 ^ Nat.log 2 m - 1 = 2 ^ (Nat.log 2 m + 1) - 1
      rw [pow_succ']

private theorem natDegree_sub_lt_of_monic_eq {F : Type*} [Field F] {p q : F[X]}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree) (hpos : 0 < p.natDegree) :
    (p - q).natDegree ≤ p.natDegree - 1 := by
  by_cases h0 : p - q = 0
  · simp [h0]
  · have hle : (p - q).natDegree ≤ p.natDegree := by
      have := natDegree_sub_le p q
      omega
    have hne : (p - q).natDegree ≠ p.natDegree := by
      intro heq
      have hlc : (p - q).coeff p.natDegree = 0 := by
        rw [coeff_sub, coeff_natDegree, hp.leadingCoeff, hdeg, coeff_natDegree,
          hq.leadingCoeff, sub_self]
      have hnz : (p - q).coeff (p - q).natDegree ≠ 0 :=
        leadingCoeff_ne_zero.mpr h0
      rw [heq] at hnz
      exact hnz hlc
    omega

/-- **Injectivity and difference-degree bound for `BRW`**: for any two distinct equal-length input
lists `Y₁ ≠ Y₂` over a field `F`, the difference polynomial `brwPoly Y₁ - brwPoly Y₂` is nonzero
and has degree at most `brwDiffDegreeBound Y₁.length`. -/
theorem brwPoly_sub_ne_zero_and_natDegree_le {F : Type*} [Field F] {Y₁ Y₂ : List F}
    (hlen : Y₁.length = Y₂.length) (hne : Y₁ ≠ Y₂) :
    brwPoly Y₁ - brwPoly Y₂ ≠ 0 ∧
      (brwPoly Y₁ - brwPoly Y₂).natDegree ≤ brwDiffDegreeBound Y₁.length := by
  induction hm : Y₁.length using Nat.strong_induction_on generalizing Y₁ Y₂ with
  | ind m ih =>
    by_cases h0 : m = 0
    · have h1 : Y₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have h2 : Y₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact absurd (h1.trans h2.symm) hne
    · by_cases h1 : m = 1
      · obtain ⟨a, rfl⟩ : ∃ a, Y₁ = [a] := by
          rcases Y₁ with _ | ⟨a, _ | _⟩
          · simp at hm; omega
          · exact ⟨a, rfl⟩
          · simp at hm; omega
        obtain ⟨b, rfl⟩ : ∃ b, Y₂ = [b] := by
          rcases Y₂ with _ | ⟨b, _ | _⟩
          · simp at hlen
          · exact ⟨b, rfl⟩
          · simp at hlen
        have hab : a ≠ b := fun h => hne (by rw [h])
        have hdiff : brwPoly [a] - brwPoly [b] = C (a - b) := by
          simp [brwPoly, map_sub]
        rw [hdiff, h1]
        exact ⟨by simpa [sub_eq_zero] using hab, by simp [brwDiffDegreeBound]⟩
      · by_cases h2 : m = 2
        · obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂, Y₁ = [a₁, a₂] := by
            rcases Y₁ with _ | ⟨a₁, _ | ⟨a₂, _ | _⟩⟩
            · simp at hm; omega
            · simp at hm; omega
            · exact ⟨a₁, a₂, rfl⟩
            · simp at hm; omega
          obtain ⟨b₁, b₂, rfl⟩ : ∃ b₁ b₂, Y₂ = [b₁, b₂] := by
            rcases Y₂ with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
            · simp at hlen
            · simp at hlen
            · exact ⟨b₁, b₂, rfl⟩
            · simp at hlen
          have hdiff : brwPoly [a₁, a₂] - brwPoly [b₁, b₂] =
              C (a₁ - b₁) * X + C (a₂ - b₂) := by
            simp only [brwPoly, List.map_cons, List.map_nil, brw_two, map_sub]
            ring
          rw [hdiff, h2]
          refine ⟨?_, ?_⟩
          · intro h0'
            have hc1 : a₁ - b₁ = 0 := by
              have := congrArg (fun p : F[X] => p.coeff 1) h0'
              simpa [coeff_C_mul_X] using this
            have hc0 : a₂ - b₂ = 0 := by
              have := congrArg (fun p : F[X] => p.coeff 0) h0'
              simpa [coeff_C_mul_X] using this
            exact hne (by rw [sub_eq_zero.mp hc1, sub_eq_zero.mp hc0])
          · have hb2 : brwDiffDegreeBound 2 = 1 := by decide
            rw [hb2]
            calc (C (a₁ - b₁) * X + C (a₂ - b₂)).natDegree
                ≤ max (C (a₁ - b₁) * X).natDegree (C (a₂ - b₂)).natDegree := natDegree_add_le _ _
              _ ≤ max ((C (a₁ - b₁)).natDegree + X.natDegree) 0 := by
                  gcongr
                  · exact natDegree_mul_le
                  · simp
              _ ≤ 1 := by simp
        · by_cases h3 : m = 3
          · obtain ⟨a₁, a₂, a₃, rfl⟩ : ∃ a₁ a₂ a₃, Y₁ = [a₁, a₂, a₃] := by
              rcases Y₁ with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩
              · simp at hm; omega
              · simp at hm; omega
              · simp at hm; omega
              · exact ⟨a₁, a₂, a₃, rfl⟩
              · simp at hm; omega
            obtain ⟨b₁, b₂, b₃, rfl⟩ : ∃ b₁ b₂ b₃, Y₂ = [b₁, b₂, b₃] := by
              rcases Y₂ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩
              · simp at hlen
              · simp at hlen
              · simp at hlen
              · exact ⟨b₁, b₂, b₃, rfl⟩
              · simp at hlen
            have hdiff : brwPoly [a₁, a₂, a₃] - brwPoly [b₁, b₂, b₃] =
                C (a₁ - b₁) * X ^ 2 + C (a₂ - b₂) * X + C (a₁ * a₂ + a₃ - (b₁ * b₂ + b₃)) := by
              simp only [brwPoly, List.map_cons, List.map_nil, brw_three, map_sub, map_add, map_mul]
              ring
            rw [hdiff, h3]
            refine ⟨?_, ?_⟩
            · intro h0'
              have hc2 : a₁ - b₁ = 0 := by
                have := congrArg (fun p : F[X] => p.coeff 2) h0'
                simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at this
                simpa using this
              have hc1 : a₂ - b₂ = 0 := by
                have := congrArg (fun p : F[X] => p.coeff 1) h0'
                simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at this
                simpa using this
              have hc0 : a₁ * a₂ + a₃ - (b₁ * b₂ + b₃) = 0 := by
                have := congrArg (fun p : F[X] => p.coeff 0) h0'
                simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at this
                simpa using this
              have ha1 : a₁ = b₁ := sub_eq_zero.mp hc2
              have ha2 : a₂ = b₂ := sub_eq_zero.mp hc1
              have ha3 : a₃ = b₃ := by
                rw [ha1, ha2] at hc0
                have : a₃ - b₃ = 0 := by linear_combination hc0
                exact sub_eq_zero.mp this
              exact hne (by rw [ha1, ha2, ha3])
            · have hb3 : brwDiffDegreeBound 3 = 2 := by decide
              rw [hb3]
              calc (C (a₁ - b₁) * X ^ 2 + C (a₂ - b₂) * X +
                      C (a₁ * a₂ + a₃ - (b₁ * b₂ + b₃))).natDegree
                  ≤ max (C (a₁ - b₁) * X ^ 2 + C (a₂ - b₂) * X).natDegree
                      (C (a₁ * a₂ + a₃ - (b₁ * b₂ + b₃))).natDegree := natDegree_add_le _ _
                _ ≤ max (max (C (a₁ - b₁) * X ^ 2).natDegree (C (a₂ - b₂) * X).natDegree) 0 := by
                    gcongr
                    · exact natDegree_add_le _ _
                    · exact le_of_eq (natDegree_C _)
                _ ≤ max (max ((C (a₁ - b₁)).natDegree + (X ^ 2 : F[X]).natDegree)
                      ((C (a₂ - b₂)).natDegree + X.natDegree)) 0 := by
                    gcongr
                    · exact natDegree_mul_le
                    · exact natDegree_mul_le
                _ ≤ 2 := by simp
          · have ⟨hk2, ht4, htm, hlt⟩ := brw_split_bounds (m := m) (by omega)
            let t := 2 ^ Nat.log 2 m
            have hsplit : ∀ (Z : List F) (hZ : Z.length = m),
                brwPoly Z =
                  brwPoly (Z.take (t - 1)) * (X ^ t + C (Z[t - 1]'(by omega))) +
                    brwPoly (Z.drop t) := fun Z hZ => by
              simpa [hZ] using brwPoly_split (Y := Z) (by omega)
            let L₁ := brwPoly (Y₁.take (t - 1))
            let L₂ := brwPoly (Y₂.take (t - 1))
            let y₁ := Y₁[t - 1]'(by omega)
            let y₂ := Y₂[t - 1]'(by omega)
            let R₁ := brwPoly (Y₁.drop t)
            let R₂ := brwPoly (Y₂.drop t)
            have hL₁_len : (Y₁.take (t - 1)).length = t - 1 := by simp [hm]; omega
            have hL₂_len : (Y₂.take (t - 1)).length = t - 1 := by simp [← hlen, hm]; omega
            have hR₁_len : (Y₁.drop t).length = m - t := by simp [hm]
            have hR₂_len : (Y₂.drop t).length = m - t := by simp [← hlen, hm]
            have ⟨hL₁_mon, hL₁_deg'⟩ :=
              brwPoly_monic_and_natDegree (Y := Y₁.take (t - 1)) (by omega)
            have ⟨hL₂_mon, hL₂_deg'⟩ :=
              brwPoly_monic_and_natDegree (Y := Y₂.take (t - 1)) (by omega)
            have hlogL : Nat.log 2 (t - 1) + 1 = Nat.log 2 m := by
              rw [log_two_pow_sub_one (by omega)]
              omega
            have hL₁_deg : L₁.natDegree = t - 1 := by
              rw [hL₁_len, hlogL] at hL₁_deg'
              exact hL₁_deg'
            have hL₂_deg : L₂.natDegree = t - 1 := by
              rw [hL₂_len, hlogL] at hL₂_deg'
              exact hL₂_deg'
            have hRdiff_deg : (R₁ - R₂).natDegree ≤ t - 2 := by
              by_cases hReq : Y₁.drop t = Y₂.drop t
              · have : R₁ - R₂ = 0 := by simp [R₁, R₂, hReq]
                rw [this, natDegree_zero]
                omega
              · have ⟨_, hRd⟩ := ih (m - t) (by omega) (hR₁_len.trans hR₂_len.symm) hReq hR₁_len
                unfold brwDiffDegreeBound at hRd
                by_cases hr1 : m - t ≤ 1
                · simp only [hr1, ↓reduceIte] at hRd; exact hRd.trans (by omega)
                · by_cases hr2 : m - t = 2
                  · simp [hr2] at hRd; exact hRd.trans (by omega)
                  · simp only [hr1, hr2, ↓reduceIte] at hRd
                    have hlogR : Nat.log 2 (m - t) + 1 ≤ Nat.log 2 m := by
                      have hmono := Nat.log_mono_right (b := 2) (by omega : m - t ≤ t - 1)
                      rw [log_two_pow_sub_one (by omega)] at hmono
                      omega
                    have hpowR : 2 ^ (Nat.log 2 (m - t) + 1) ≤ t :=
                      Nat.pow_le_pow_right (by omega) hlogR
                    exact hRd.trans (by omega)
            have hbound_eq : brwDiffDegreeBound m = 2 * t - 2 := by
              unfold brwDiffDegreeBound
              have hn1 : ¬ (m ≤ 1) := by omega
              have hn2 : m ≠ 2 := by omega
              simp only [hn1, hn2, ↓reduceIte]
              change 2 ^ (Nat.log 2 m + 1) - 2 = 2 * 2 ^ Nat.log 2 m - 2
              rw [pow_succ']
            rw [hbound_eq, hsplit Y₁ hm, hsplit Y₂ (by omega)]
            have hdecomp :
                L₁ * (X ^ t + C y₁) + R₁ - (L₂ * (X ^ t + C y₂) + R₂) =
                  (L₁ - L₂) * X ^ t + (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂)) := by
              ring
            rw [hdecomp]
            -- Split into 3 mutually exclusive cases on where `Y₁` and `Y₂` differ.
            by_cases hLne : Y₁.take (t - 1) ≠ Y₂.take (t - 1)
            · have ⟨hLdiff_ne, hLdiff_deg⟩ :=
                ih (t - 1) (by omega) (hL₁_len.trans hL₂_len.symm) hLne hL₁_len
              have hLdiff_le : (L₁ - L₂).natDegree ≤ t - 2 := by
                have h := natDegree_sub_lt_of_monic_eq hL₁_mon hL₂_mon
                  (hL₁_deg.trans hL₂_deg.symm) (by rw [hL₁_deg]; omega)
                rw [hL₁_deg] at h
                exact h
              have hterm1_ne : (L₁ - L₂) * X ^ t ≠ 0 :=
                mul_ne_zero hLdiff_ne (pow_ne_zero t X_ne_zero)
              have hterm1_deg : ((L₁ - L₂) * X ^ t).natDegree = (L₁ - L₂).natDegree + t := by
                rw [natDegree_mul hLdiff_ne (pow_ne_zero t X_ne_zero), natDegree_X_pow]
              have hterm2_deg : (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂)).natDegree ≤ t - 1 := by
                have h1 : (L₁ * C y₁).natDegree ≤ t - 1 :=
                  natDegree_mul_le.trans (by simp [hL₁_deg])
                have h2 : (L₂ * C y₂).natDegree ≤ t - 1 :=
                  natDegree_mul_le.trans (by simp [hL₂_deg])
                calc (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂)).natDegree
                    ≤ max (L₁ * C y₁ - L₂ * C y₂).natDegree (R₁ - R₂).natDegree :=
                      natDegree_add_le _ _
                  _ ≤ max (max (L₁ * C y₁).natDegree (L₂ * C y₂).natDegree) (t - 2) := by
                      gcongr
                      exact natDegree_sub_le _ _
                  _ ≤ t - 1 := by omega
              have hlt_deg : (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂)).degree <
                  ((L₁ - L₂) * X ^ t).degree := by
                by_cases hz : L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂) = 0
                · rw [hz, degree_zero, degree_eq_natDegree hterm1_ne]
                  exact WithBot.bot_lt_coe _
                · rw [degree_eq_natDegree hz, degree_eq_natDegree hterm1_ne, hterm1_deg]
                  exact_mod_cast (by omega :
                    (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂)).natDegree < (L₁ - L₂).natDegree + t)
              have hsum_deg : ((L₁ - L₂) * X ^ t + (L₁ * C y₁ - L₂ * C y₂ + (R₁ - R₂))).natDegree =
                  (L₁ - L₂).natDegree + t := by
                rw [natDegree_add_eq_left_of_degree_lt hlt_deg, hterm1_deg]
              refine ⟨?_, by omega⟩
              intro hsum0
              rw [hsum0, natDegree_zero] at hsum_deg
              omega
            · push Not at hLne
              have hLeq : L₁ = L₂ := by simp [L₁, L₂, hLne]
              rw [hLeq, sub_self, zero_mul, zero_add]
              have hfactor : L₂ * C y₁ - L₂ * C y₂ = L₂ * C (y₁ - y₂) := by
                rw [map_sub, mul_sub]
              rw [hfactor]
              by_cases hyne : y₁ ≠ y₂
              · have hy0 : C (y₁ - y₂) ≠ 0 := by simpa [sub_eq_zero] using hyne
                have hterm_ne : L₂ * C (y₁ - y₂) ≠ 0 := mul_ne_zero hL₂_mon.ne_zero hy0
                have hterm_deg : (L₂ * C (y₁ - y₂)).natDegree = t - 1 := by
                  rw [natDegree_mul hL₂_mon.ne_zero hy0, hL₂_deg, natDegree_C, add_zero]
                have hlt_deg : (R₁ - R₂).degree < (L₂ * C (y₁ - y₂)).degree := by
                  by_cases hz : R₁ - R₂ = 0
                  · rw [hz, degree_zero, degree_eq_natDegree hterm_ne]
                    exact WithBot.bot_lt_coe _
                  · rw [degree_eq_natDegree hz, degree_eq_natDegree hterm_ne, hterm_deg]
                    exact_mod_cast (by omega : (R₁ - R₂).natDegree < t - 1)
                have hsum_deg : (L₂ * C (y₁ - y₂) + (R₁ - R₂)).natDegree = t - 1 := by
                  rw [natDegree_add_eq_left_of_degree_lt hlt_deg, hterm_deg]
                refine ⟨?_, by omega⟩
                intro hsum0
                rw [hsum0, natDegree_zero] at hsum_deg
                omega
              · push Not at hyne
                rw [hyne, sub_self, map_zero, mul_zero, zero_add]
                have hRne : Y₁.drop t ≠ Y₂.drop t := by
                  intro hReq
                  apply hne
                  have hrec : ∀ (Z : List F) (hZ : Z.length = m),
                      Z = Z.take (t - 1) ++ [Z[t - 1]'(by omega)] ++ Z.drop t := fun Z hZ => by
                    have htake : Z.take t = Z.take (t - 1) ++ [Z[t - 1]'(by omega)] := by
                      have ht1 : t = (t - 1) + 1 := by omega
                      conv_lhs => rw [ht1]
                      rw [List.take_add_one]
                      simp [List.getElem?_eq_getElem (by omega : t - 1 < Z.length)]
                    rw [← htake, List.take_append_drop]
                  calc Y₁
                      = Y₁.take (t - 1) ++ [Y₁[t - 1]'(by omega)] ++ Y₁.drop t := hrec Y₁ hm
                    _ = Y₂.take (t - 1) ++ [Y₂[t - 1]'(by omega)] ++ Y₂.drop t := by
                        rw [hLne, hReq]
                        have hyeq : Y₁[t - 1]'(by omega) = Y₂[t - 1]'(by omega) := hyne
                        rw [hyeq]
                    _ = Y₂ := (hrec Y₂ (by omega)).symm
                have ⟨hRdiff_ne, _⟩ :=
                  ih (m - t) (by omega) (hR₁_len.trans hR₂_len.symm) hRne hR₁_len
                exact ⟨hRdiff_ne, by omega⟩

/-! ### FAST BRW hash functions `h_τ`, `h'_τ` and `Δ`-universality (Equations 4–5) -/

/-- The first FAST BRW hash function `h_τ(T, X₃‖⋯‖X_m) = τ · BRW_τ(X₃, …, X_m, T)`
(`main.tex` Equation `eqn-Fx-brw`, line 382). -/
def fastBrwHash {R : Type*} [Semiring R] (τ T : R) (X : List R) : R :=
  τ * brw τ (X ++ [T])

/-- The second FAST BRW hash function `h'_τ(T, X₃‖⋯‖X_m) = τ² · BRW_τ(X₃, …, X_m, T)`
(`main.tex` Equation `eqn-Fx-brw1`, line 383). -/
def fastBrwHash' {R : Type*} [Semiring R] (τ T : R) (X : List R) : R :=
  τ ^ 2 * brw τ (X ++ [T])

/-- `fastBrwHash'` is `τ` times `fastBrwHash`. -/
theorem fastBrwHash'_eq_mul_fastBrwHash {R : Type*} [Semiring R] (τ T : R) (X : List R) :
    fastBrwHash' τ T X = τ * fastBrwHash τ T X := by
  rw [fastBrwHash', fastBrwHash, pow_two, mul_assoc]

private theorem isDeltaUniversalHash_pow_mul_brw {F : Type*} [Field F] [Fintype F]
    (m r : ℕ) (hr : 1 ≤ r) :
    Cslib.Probability.IsDeltaUniversalHash
      (Cslib.Probability.PMF.uniformOfFintype F)
      (fun τ (p : F × (Fin m → F)) => τ ^ r * brw τ (List.ofFn p.2 ++ [p.1]))
      (((brwDiffDegreeBound (m + 1) + r : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  classical
  refine Cslib.Probability.IsDeltaUniversalHash.of_card_le fun p₁ p₂ hne d => ?_
  let Y₁ : List F := List.ofFn p₁.2 ++ [p₁.1]
  let Y₂ : List F := List.ofFn p₂.2 ++ [p₂.1]
  have hlen₁ : Y₁.length = m + 1 := by simp [Y₁]
  have hlen₂ : Y₂.length = m + 1 := by simp [Y₂]
  have hYne : Y₁ ≠ Y₂ := by
    intro heq
    apply hne
    have hlast : p₁.1 = p₂.1 := by
      have hget := congrArg (fun l : List F => l[m]?) heq
      simpa [Y₁, Y₂] using hget
    have hinit : p₁.2 = p₂.2 := by
      funext i
      have hget := congrArg (fun l : List F => l[i.val]?) heq
      simpa [Y₁, Y₂] using hget
    exact Prod.ext hlast hinit
  have ⟨hP_ne, hP_deg⟩ :=
    brwPoly_sub_ne_zero_and_natDegree_le (hlen₁.trans hlen₂.symm) hYne
  rw [hlen₁] at hP_deg
  let P : F[X] := brwPoly Y₁ - brwPoly Y₂
  have hP_deg' : P.natDegree ≤ brwDiffDegreeBound (m + 1) := hP_deg
  let Q : F[X] := X ^ r * P - C d
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hXrP : X ^ r * P = C d := sub_eq_zero.mp hQ0
    have hP_nz_coeff : ∃ j : ℕ, P.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne (by ext j; simpa [P] using h j)
    obtain ⟨j, hj⟩ := hP_nz_coeff
    have hcoeff := congrArg (fun p : F[X] => p.coeff (j + r)) hXrP
    have h1 : (X ^ r * P).coeff (j + r) = P.coeff j := by
      rw [mul_comm, coeff_mul_X_pow]
    have h2 : (C d : F[X]).coeff (j + r) = 0 := coeff_C_of_ne_zero (by omega)
    rw [h1, h2] at hcoeff
    exact hj hcoeff
  have hQ_deg : Q.natDegree ≤ brwDiffDegreeBound (m + 1) + r := by
    calc Q.natDegree
        ≤ max (X ^ r * P).natDegree (C d).natDegree := natDegree_sub_le _ _
      _ ≤ max ((X ^ r : F[X]).natDegree + P.natDegree) 0 := by
          gcongr
          · exact natDegree_mul_le
          · simp
      _ = r + P.natDegree := by simp
      _ ≤ brwDiffDegreeBound (m + 1) + r := by omega
  have hsub :
      (Finset.univ.filter fun τ : F =>
        τ ^ r * brw τ Y₁ - τ ^ r * brw τ Y₂ = d) ⊆ Q.roots.toFinset := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot]
    simp only [Q, P, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_brwPoly]
    rw [mul_sub, hτ, sub_self]
  calc (Finset.univ.filter fun τ : F =>
          τ ^ r * brw τ Y₁ - τ ^ r * brw τ Y₂ = d).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ brwDiffDegreeBound (m + 1) + r := hQ_deg

/-- **AXU (`Δ`-universality) of `fastBrwHash`** (`main.tex` lines 226, 382): for `m` tail message
blocks plus tweak `T` (`m + 1` hashed blocks) and uniform `τ ∈ F`, `fastBrwHash` is
`(brwDiffDegreeBound (m + 1) + 1) / |F|`-`Δ`-universal (for `m = 254`, i.e., 255 hashed blocks,
`255 / |F|`). -/
theorem isDeltaUniversalHash_fastBrwHash {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Cslib.Probability.IsDeltaUniversalHash
      (Cslib.Probability.PMF.uniformOfFintype F)
      (fun τ (p : F × (Fin m → F)) => fastBrwHash τ p.1 (List.ofFn p.2))
      (((brwDiffDegreeBound (m + 1) + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  simpa [fastBrwHash, pow_one] using isDeltaUniversalHash_pow_mul_brw (F := F) m 1 (by omega)

/-- **AXU (`Δ`-universality) of `fastBrwHash'`** (`main.tex` lines 226, 383): for `m` tail message
blocks plus tweak `T` (`m + 1` hashed blocks) and uniform `τ ∈ F`, `fastBrwHash'` is
`(brwDiffDegreeBound (m + 1) + 2) / |F|`-`Δ`-universal (for `m = 254`, i.e., 255 hashed blocks,
`256 / |F|`). -/
theorem isDeltaUniversalHash_fastBrwHash' {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Cslib.Probability.IsDeltaUniversalHash
      (Cslib.Probability.PMF.uniformOfFintype F)
      (fun τ (p : F × (Fin m → F)) => fastBrwHash' τ p.1 (List.ofFn p.2))
      (((brwDiffDegreeBound (m + 1) + 2 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  isDeltaUniversalHash_pow_mul_brw (F := F) m 2 (by omega)

end Papers.arxiv_2408_14113
