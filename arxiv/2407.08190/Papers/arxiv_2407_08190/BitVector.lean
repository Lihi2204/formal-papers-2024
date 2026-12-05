module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Cleary, Joseph Winjum, Jordan Dood,
   Shunsuke Inenaga, "Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed
   Strings", arXiv:2407.08190, https://arxiv.org/abs/2407.08190. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Foundations.Data.BitString.Positions
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bitvector Rank/Select and Elias–Fano Sparse Bitvectors

This module formalizes bitvector `rank` and `select` queries on `Cslib.BitString`, the word-aligned
standard bitvector space formula (`main.tex:524-526`), and the Okanohara–Sadakane (2007)
Elias–Fano sparse bitvector (`main.tex:528-529`), proving exact `rank`/`select` equivalence,
exact bit-space bound `b * (2 + log₂(N / b))`, `O(1)` `select`, and `⌊log₂(N / b)⌋ + 1`
binary-search probe complexity for `rank` via `Cslib.Query.lowerBoundQ`.

## Main definitions

* `Papers.arxiv_2407_08190.rank1`: 1-based inclusive prefix count of `1`-bits in a bitvector.
* `Papers.arxiv_2407_08190.select1`, `select1Zero`: 1-based and 0-based positions of the `r`-th
  `1`-bit.
* `Papers.arxiv_2407_08190.standardBitVectorBits`: standard 64-bit word-aligned space formula
  `64 * ⌈|B| / 64 + 1⌉` (`main.tex:525`).
* `Papers.arxiv_2407_08190.SparseBitVector`: Elias–Fano representation (`ofBitString`, `efSelect`,
  `efSelectZero`, `efRank`, `bitSize`).

## Main results

* `Papers.arxiv_2407_08190.rank1_select1`, `rank1_select1_interval`: fundamental `rank`/`select`
  interval identities.
* `Papers.arxiv_2407_08190.SparseBitVector.efSelect_eq_select1`,
  `SparseBitVector.efRank_eq_rank1`: exact correctness of Elias–Fano `select` and `rank`.
* `Papers.arxiv_2407_08190.SparseBitVector.bitSize_le`: exact Okanohara–Sadakane space bound
  `(sv.bitSize : ℝ) ≤ b * (2 + Real.logb 2 (N / b))` (`main.tex:529`).
* `Papers.arxiv_2407_08190.SparseBitVector.efRank_probes_le`: binary-search probe bound
  `≤ Nat.log 2 (N / b) + 1` (`main.tex:529`).
-/

public section

namespace Papers.arxiv_2407_08190

/-! ### Bitvector `rank` and `select` on `Cslib.BitString` -/

/-- 1-based inclusive `rank(B, p)`: number of `1`-bits in the 1-based prefix `B[1..p]`
(i.e. 0-based positions `< p`). -/
@[expose] def rank1 {N : ℕ} (B : Cslib.BitString N) (p : ℕ) : ℕ :=
  ((Cslib.BitString.positions B).filter fun i ↦ decide (i.val < p)).length

/-- `rank1 B 0 = 0`. -/
@[simp] theorem rank1_zero {N : ℕ} (B : Cslib.BitString N) : rank1 B 0 = 0 := by
  simp [rank1]

/-- `rank1 B p ≤ weight B`. -/
theorem rank1_le_weight {N : ℕ} (B : Cslib.BitString N) (p : ℕ) :
    rank1 B p ≤ Cslib.BitString.weight B := by
  rw [rank1, ← Cslib.BitString.length_positions]
  exact List.length_filter_le _ _

/-- `rank1 B N = weight B`. -/
@[simp] theorem rank1_full {N : ℕ} (B : Cslib.BitString N) :
    rank1 B N = Cslib.BitString.weight B := by
  rw [rank1, ← Cslib.BitString.length_positions]
  congr 1
  exact List.filter_eq_self.mpr fun i _ ↦ decide_eq_true i.isLt

private theorem length_filter_le_of_imp {α : Type*} (l : List α) (P Q : α → Bool)
    (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    have iht := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    cases hp : P a
    · cases hq : Q a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
    · have hq : Q a = true := h a List.mem_cons_self hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega

/-- `rank1 B` is monotone in `p`. -/
theorem monotone_rank1 {N : ℕ} (B : Cslib.BitString N) : Monotone (rank1 B) := by
  intro p q hpq
  refine length_filter_le_of_imp _ _ _ fun i _ hi ↦ ?_
  simp only [decide_eq_true_eq] at hi ⊢
  omega

/-- 0-based position of the `r`-th `1`-bit (for 1-based `1 ≤ r ≤ weight B`), matching SDSL
`select_1(r)` (`main.tex:548`). -/
@[expose] def select1Zero {N : ℕ} (B : Cslib.BitString N) (r : ℕ) : ℕ :=
  if h : 1 ≤ r ∧ r ≤ Cslib.BitString.weight B then
    ((Cslib.BitString.positions B)[r - 1]'(by
      rw [Cslib.BitString.length_positions]; omega)).val
  else 0

/-- 1-based position of the `r`-th `1`-bit (for 1-based `1 ≤ r ≤ weight B`), matching the 1-based
indexing convention of `main.tex:113, 407`. -/
@[expose] def select1 {N : ℕ} (B : Cslib.BitString N) (r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ Cslib.BitString.weight B then select1Zero B r + 1 else 0

/-- For `1 ≤ r ≤ weight B`, `select1Zero B r` returns the `(r - 1)`-th index in `positions B`. -/
theorem select1Zero_eq_positions_getElem {N : ℕ} (B : Cslib.BitString N) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ Cslib.BitString.weight B) :
    select1Zero B r =
      ((Cslib.BitString.positions B)[r - 1]'(by
        rw [Cslib.BitString.length_positions]; omega)).val := by
  simp [select1Zero, hr1, hrw]

/-- For `1 ≤ r ≤ weight B`, `select1 B r = select1Zero B r + 1`. -/
theorem select1_eq_select1Zero_add_one {N : ℕ} (B : Cslib.BitString N) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ Cslib.BitString.weight B) :
    select1 B r = select1Zero B r + 1 := by
  simp [select1, hr1, hrw]

/-- For `1 ≤ r ≤ weight B`, `select1Zero B r < N`. -/
theorem select1Zero_lt {N : ℕ} (B : Cslib.BitString N) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ Cslib.BitString.weight B) :
    select1Zero B r < N := by
  simp only [select1Zero, hr1, hrw, and_self, ↓reduceDIte]
  exact ((Cslib.BitString.positions B)[r - 1]'(by
    rw [Cslib.BitString.length_positions]; omega)).isLt

/-- For `1 ≤ r ≤ weight B`, `B` has a `1`-bit at `select1Zero B r`. -/
theorem bit_select1Zero {N : ℕ} (B : Cslib.BitString N) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ Cslib.BitString.weight B) :
    B ⟨select1Zero B r, select1Zero_lt B hr1 hrw⟩ = true := by
  have hmem : ((Cslib.BitString.positions B)[r - 1]'(by
      rw [Cslib.BitString.length_positions]; omega)) ∈ Cslib.BitString.positions B :=
    List.getElem_mem _
  have h := (Cslib.BitString.mem_positions (x := B)).mp hmem
  convert h using 2
  ext
  simp [select1Zero, hr1, hrw]

/-- Filtering a list by a prefix-closed predicate keeps exactly that prefix. -/
private theorem filter_eq_take_of_iff {α : Type*} (l : List α) (P : α → Bool) (k : ℕ)
    (hk : k ≤ l.length)
    (hiff : ∀ (i : ℕ) (hi : i < l.length), P (l[i]'hi) = true ↔ i < k) :
    l.filter P = l.take k := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero =>
      have ha : P a = false := by
        cases hpa : P a
        · rfl
        · have := (hiff 0 (by simp)).mp hpa
          omega
      simp only [List.filter_cons, ha, List.take_zero]
      have hall : ∀ x ∈ t, P x = false := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        cases hpx : P t[i]
        · rfl
        · have := (hiff (i + 1) (by simp; omega)).mp hpx
          omega
      exact List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hall x hx]
    | succ k' =>
      have ha : P a = true := (hiff 0 (by simp)).mpr (Nat.zero_lt_succ k')
      simp only [List.filter_cons, ha, ↓reduceIte, List.take_succ_cons]
      congr 1
      refine ih k' (by omega) fun i hi ↦ ?_
      have h := hiff (i + 1) (by simp; omega)
      simpa using h

/-- `select1Zero` is strictly increasing on `1 ≤ r₁ < r₂ ≤ weight B`. -/
theorem select1Zero_strictMono {N : ℕ} (B : Cslib.BitString N) {r₁ r₂ : ℕ}
    (hr1 : 1 ≤ r₁) (hlt : r₁ < r₂) (hr2 : r₂ ≤ Cslib.BitString.weight B) :
    select1Zero B r₁ < select1Zero B r₂ := by
  have h1 : r₁ ≤ Cslib.BitString.weight B := by omega
  have h2 : 1 ≤ r₂ := by omega
  simp only [select1Zero, hr1, h1, h2, hr2, and_self, ↓reduceDIte]
  have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
  exact hp (r₁ - 1) (r₂ - 1) (by rw [Cslib.BitString.length_positions]; omega)
    (by rw [Cslib.BitString.length_positions]; omega) (by omega)

/-- Exact prefix characterization of `rank1 B p`: `rank1 B p = r` when `p` falls between the
`r`-th and `(r+1)`-th `1`-bit. -/
theorem rank1_eq_of_bounds {N : ℕ} (B : Cslib.BitString N) {p r : ℕ}
    (hr : r ≤ Cslib.BitString.weight B)
    (hlo : 1 ≤ r → select1Zero B r < p)
    (hhi : r < Cslib.BitString.weight B → p ≤ select1Zero B (r + 1)) :
    rank1 B p = r := by
  have hlen : (Cslib.BitString.positions B).length = Cslib.BitString.weight B :=
    Cslib.BitString.length_positions B
  have hfilt : (Cslib.BitString.positions B).filter (fun i ↦ decide (i.val < p)) =
      (Cslib.BitString.positions B).take r := by
    refine filter_eq_take_of_iff _ _ r (by omega) fun i hi ↦ ?_
    simp only [decide_eq_true_eq]
    have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
    constructor
    · intro hlt
      by_contra hge
      have hri : r ≤ i := by omega
      have hrw : r < Cslib.BitString.weight B := by omega
      have hsel := hhi hrw
      have hsel_eq : select1Zero B (r + 1) =
          ((Cslib.BitString.positions B)[r]'(by omega)).val := by
        simp [select1Zero, show 1 ≤ r + 1 by omega, show r + 1 ≤ Cslib.BitString.weight B by omega]
      rw [hsel_eq] at hsel
      rcases Nat.eq_or_lt_of_le hri with rfl | hlt'
      · omega
      · have hpos : ((Cslib.BitString.positions B)[r]'(by omega)).val <
            ((Cslib.BitString.positions B)[i]'hi).val := hp r i (by omega) hi hlt'
        omega
    · intro hir
      have hr1 : 1 ≤ r := by omega
      have hsel := hlo hr1
      have hsel_eq : select1Zero B r =
          ((Cslib.BitString.positions B)[r - 1]'(by omega)).val := by
        simp [select1Zero, hr1, hr]
      rw [hsel_eq] at hsel
      rcases Nat.eq_or_lt_of_le (show i ≤ r - 1 by omega) with rfl | hlt'
      · exact hsel
      · have hpos : ((Cslib.BitString.positions B)[i]'hi).val <
            ((Cslib.BitString.positions B)[r - 1]'(by omega)).val :=
          hp i (r - 1) hi (by omega) hlt'
        omega
  rw [rank1, hfilt, List.length_take, hlen]
  omega

/-- Fundamental `rank`/`select` identity: `rank1 B (select1 B r) = r` for `1 ≤ r ≤ weight B`. -/
theorem rank1_select1 {N : ℕ} (B : Cslib.BitString N) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ Cslib.BitString.weight B) :
    rank1 B (select1 B r) = r := by
  rw [select1_eq_select1Zero_add_one B hr1 hrw]
  refine rank1_eq_of_bounds B hrw (fun _ ↦ Nat.lt_succ_self _) fun hlt ↦ ?_
  exact select1Zero_strictMono B hr1 (Nat.lt_succ_self r) hlt

/-- If `B 0 = true` and `1 ≤ p`, then `1 ≤ rank1 B p ≤ weight B`, `select1Zero B (rank1 B p) < p`,
and if `rank1 B p < weight B` then `p ≤ select1Zero B (rank1 B p + 1)`. -/
theorem rank1_select1_interval {N : ℕ} (hN : 0 < N) (B : Cslib.BitString N)
    (hB0 : B ⟨0, hN⟩ = true) {p : ℕ} (hp1 : 1 ≤ p) :
    let r := rank1 B p
    1 ≤ r ∧ r ≤ Cslib.BitString.weight B ∧
      select1Zero B r < p ∧
      (r < Cslib.BitString.weight B → p ≤ select1Zero B (r + 1)) := by
  have hmem0 : (⟨0, hN⟩ : Fin N) ∈ Cslib.BitString.positions B :=
    (Cslib.BitString.mem_positions (x := B)).mpr hB0
  have hfilt_ne : ((Cslib.BitString.positions B).filter fun i ↦ decide (i.val < p)) ≠ [] := by
    refine List.ne_nil_of_mem (List.mem_filter.mpr ⟨hmem0, decide_eq_true (by simp; omega)⟩)
  have hr1 : 1 ≤ rank1 B p := List.length_pos_of_ne_nil hfilt_ne
  have hrw : rank1 B p ≤ Cslib.BitString.weight B := rank1_le_weight B p
  have hp_mono := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
  have hlen : (Cslib.BitString.positions B).length = Cslib.BitString.weight B :=
    Cslib.BitString.length_positions B
  have hlo : select1Zero B (rank1 B p) < p := by
    by_contra hge
    push Not at hge
    have hsel_eq : select1Zero B (rank1 B p) =
        ((Cslib.BitString.positions B)[rank1 B p - 1]'(by omega)).val := by
      simp [select1Zero, hr1, hrw]
    rw [hsel_eq] at hge
    have hsplit : Cslib.BitString.positions B =
        (Cslib.BitString.positions B).take (rank1 B p - 1) ++
        (Cslib.BitString.positions B).drop (rank1 B p - 1) := (List.take_append_drop _ _).symm
    have hdrop_nil : ((Cslib.BitString.positions B).drop (rank1 B p - 1)).filter
        (fun i ↦ decide (i.val < p)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      simp only [decide_eq_true_eq, not_lt]
      rcases Nat.eq_or_lt_of_le (Nat.le_add_right (rank1 B p - 1) idx) with heq | hlt'
      · have heq' : (rank1 B p - 1) + idx = rank1 B p - 1 := heq.symm
        simp only [heq']
        exact hge
      · have hlt := hp_mono (rank1 B p - 1) ((rank1 B p - 1) + idx) (by omega)
          (by rw [List.length_drop] at hidx; omega) hlt'
        exact le_trans hge (Nat.le_of_lt hlt)
    have hle : rank1 B p ≤ rank1 B p - 1 := by
      calc
        rank1 B p = (((Cslib.BitString.positions B).take (rank1 B p - 1)).filter
            fun i ↦ decide (i.val < p)).length := by
          conv_lhs => unfold rank1; rw [hsplit, List.filter_append, hdrop_nil, List.append_nil]
        _ ≤ ((Cslib.BitString.positions B).take (rank1 B p - 1)).length := List.length_filter_le _ _
        _ = rank1 B p - 1 := by rw [List.length_take, hlen]; omega
    omega
  have hhi : rank1 B p < Cslib.BitString.weight B → p ≤ select1Zero B (rank1 B p + 1) := by
    intro hltw
    by_contra hgt
    push Not at hgt
    have hsel_eq : select1Zero B (rank1 B p + 1) =
        ((Cslib.BitString.positions B)[rank1 B p]'(by omega)).val := by
      simp [select1Zero, show 1 ≤ rank1 B p + 1 by omega,
        show rank1 B p + 1 ≤ Cslib.BitString.weight B by omega]
    rw [hsel_eq] at hgt
    have htake_sub : ∀ x ∈ (Cslib.BitString.positions B).take (rank1 B p + 1),
        decide (x.val < p) = true := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      rw [List.length_take, hlen] at hidx
      have hidx_le : idx ≤ rank1 B p := by omega
      simp only [decide_eq_true_eq]
      rcases Nat.eq_or_lt_of_le hidx_le with rfl | hlt'
      · exact hgt
      · exact lt_trans (hp_mono idx (rank1 B p) (by omega) (by omega) hlt') hgt
    have hsplit : Cslib.BitString.positions B =
        (Cslib.BitString.positions B).take (rank1 B p + 1) ++
        (Cslib.BitString.positions B).drop (rank1 B p + 1) := (List.take_append_drop _ _).symm
    have hge_len : rank1 B p + 1 ≤ rank1 B p := by
      calc
        rank1 B p + 1 = ((Cslib.BitString.positions B).take (rank1 B p + 1)).length := by
          rw [List.length_take, hlen]; omega
        _ = (((Cslib.BitString.positions B).take (rank1 B p + 1)).filter
              fun i ↦ decide (i.val < p)).length := by
          rw [List.filter_eq_self.mpr htake_sub]
        _ ≤ ((Cslib.BitString.positions B).filter fun i ↦ decide (i.val < p)).length := by
          conv_rhs => rw [hsplit, List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        _ = rank1 B p := rfl
    omega
  exact ⟨hr1, hrw, hlo, hhi⟩

/-! ### Standard Bitvector Space Formula (`main.tex:525`) -/

/-- Standard 64-bit word-aligned bitvector bit size `64 * ⌈|B| / 64 + 1⌉` (`main.tex:525`). -/
@[expose] def standardBitVectorBits (len : ℕ) : ℕ :=
  64 * ((len + 63) / 64 + 1)

/-- The standard bitvector formula stores at least `len + 64` bits and at most `len + 127` bits. -/
theorem standardBitVectorBits_bounds (len : ℕ) :
    len + 64 ≤ standardBitVectorBits len ∧ standardBitVectorBits len ≤ len + 127 := by
  unfold standardBitVectorBits
  omega

/-! ### Elias–Fano Sparse Bitvector (`main.tex:528-529`, Okanohara & Sadakane 2007) -/

/-- Number of low bits per element in Elias–Fano: `ℓ = ⌊log₂(N / b)⌋`. -/
@[expose] def efLowWidth (N b : ℕ) : ℕ :=
  Nat.log 2 (N / b)

/-- 0-based index of the `k`-th `true` entry in a `List Bool` (0-based `k`). -/
@[expose] def listSelect1 (bits : List Bool) (k : ℕ) : ℕ :=
  ((List.range bits.length).filter fun j ↦ bits.getD j false).getD k 0

/-- 0-based index of the `k`-th `false` entry in a `List Bool` (0-based `k`), or `none`. -/
@[expose] def listSelect0 (bits : List Bool) (k : ℕ) : Option ℕ :=
  ((List.range bits.length).filter fun j ↦ !(bits.getD j false))[k]?

/-- Elias–Fano sparse bitvector representation (`OkanoharaALENEX07`, `main.tex:528-529`). -/
@[ext] structure SparseBitVector where
  /-- Universe length `|B| = N`. -/
  universeSize : ℕ
  /-- Number of set bits `b`. -/
  numOnes : ℕ
  /-- Number of low bits `ℓ = ⌊log₂(N / b)⌋` stored per set bit. -/
  lowWidth : ℕ
  /-- Low-bits array of length `b` (each entry `< 2 ^ lowWidth`). -/
  lowBits : List ℕ
  /-- Unary high-bits array of length `b + ⌊(N - 1) / 2 ^ lowWidth⌋`. -/
  highBits : List Bool

namespace SparseBitVector

/-- Build the Elias–Fano sparse bitvector from a `Cslib.BitString N` (`b = weight B`). -/
def ofBitString {N : ℕ} (B : Cslib.BitString N) : SparseBitVector :=
  let b := Cslib.BitString.weight B
  let ℓ := efLowWidth N b
  let step := 2 ^ ℓ
  let xs := (Cslib.BitString.positions B).map Fin.val
  let H := if b = 0 then 0 else b + (N - 1) / step
  { universeSize := N
    numOnes := b
    lowWidth := ℓ
    lowBits := xs.map fun x ↦ x % step
    highBits := (List.range H).map fun j ↦
      decide (∃ k : Fin xs.length, xs[k.val] / step + k.val = j) }

/-- Total number of bits stored in the Elias–Fano arrays: `b * ℓ + |highBits|`. -/
@[expose] def bitSize (sv : SparseBitVector) : ℕ :=
  sv.numOnes * sv.lowWidth + sv.highBits.length

/-- Bucket start index in `0..numOnes` for high-bit value `h`: number of `1`-bits in `highBits`
strictly before the `h`-th `0`-bit (computed in `O(1)` via `select₀`). -/
@[expose] def highBucketStart (sv : SparseBitVector) (h : ℕ) : ℕ :=
  if h = 0 then 0
  else match listSelect0 sv.highBits (h - 1) with
    | some z => z + 1 - h
    | none => sv.numOnes

/-- `O(1)` 0-based `select` on a `SparseBitVector`: one `select₁` on `highBits` plus one array
lookup in `lowBits` (`main.tex:529`). -/
@[expose] def efSelectZero (sv : SparseBitVector) (r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ sv.numOnes then
    (listSelect1 sv.highBits (r - 1) - (r - 1)) * 2 ^ sv.lowWidth + sv.lowBits.getD (r - 1) 0
  else 0

/-- `O(1)` 1-based `select` on a `SparseBitVector` (`main.tex:529`). -/
@[expose] def efSelect (sv : SparseBitVector) (r : ℕ) : ℕ :=
  if 1 ≤ r ∧ r ≤ sv.numOnes then sv.efSelectZero r + 1 else 0

/-- Binary-search `rank` query on a `SparseBitVector` using `Cslib.Algorithms.Lean.lowerBound` over
the bucket `[highBucketStart h, highBucketStart (h + 1))` (`main.tex:529`). -/
@[expose] def efRank (sv : SparseBitVector) (p : ℕ) : ℕ :=
  if p = 0 then 0
  else
    let target := p - 1
    let step := 2 ^ sv.lowWidth
    let h := target / step
    let loT := target % step
    let bLo := sv.highBucketStart h
    let bHi := sv.highBucketStart (h + 1)
    Cslib.Algorithms.Lean.lowerBound (fun k ↦ decide (sv.lowBits.getD k 0 ≤ loT)) bLo bHi

/-- Query tree for `efRank` using `Cslib.Query.lowerBoundQ` for formal probe-count bounds. -/
@[expose] def efRankQuery (sv : SparseBitVector) (p : ℕ) :
    Cslib.FreeM Cslib.Query.ProbeQuery ℕ :=
  if p = 0 then pure 0
  else
    let target := p - 1
    let h := target / 2 ^ sv.lowWidth
    Cslib.Query.lowerBoundQ (sv.highBucketStart h) (sv.highBucketStart (h + 1))

/-- Probe oracle reading `sv.lowBits[k] ≤ (p - 1) % 2 ^ sv.lowWidth`. -/
@[expose] def efRankOracle (sv : SparseBitVector) (p : ℕ) :
    {ι : Type} → Cslib.Query.ProbeQuery ι → ι :=
  Cslib.Query.ProbeQuery.oracleOf fun k ↦
    decide (sv.lowBits.getD k 0 ≤ (p - 1) % 2 ^ sv.lowWidth)

/-- Evaluating `efRankQuery` under `efRankOracle` equals `efRank`. -/
theorem eval_efRankQuery (sv : SparseBitVector) (p : ℕ) :
    (sv.efRankQuery p).eval (sv.efRankOracle p) = sv.efRank p := by
  unfold efRankQuery efRank
  split_ifs with hp
  · rfl
  · rw [Cslib.Query.eval_lowerBoundQ]
    rfl

/-! #### Correctness of `ofBitString` -/

private theorem highBits_getD_iff {N : ℕ} (B : Cslib.BitString N)
    (hb : 0 < Cslib.BitString.weight B) {j : ℕ} (hj : j < (ofBitString B).highBits.length) :
    (ofBitString B).highBits.getD j false = true ↔
      ∃ k : Fin (Cslib.BitString.weight B),
        ((Cslib.BitString.positions B)[k.val]'(by
          rw [Cslib.BitString.length_positions]; exact k.isLt)).val /
            2 ^ efLowWidth N (Cslib.BitString.weight B) + k.val = j := by
  have hb0 : Cslib.BitString.weight B ≠ 0 := by omega
  have hget : (ofBitString B).highBits.getD j false = (ofBitString B).highBits[j]'hj := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hget]
  simp only [ofBitString, hb0, ↓reduceIte, List.getElem_map, List.getElem_range,
    decide_eq_true_eq]
  have hlen_xs : ((Cslib.BitString.positions B).map Fin.val).length = Cslib.BitString.weight B := by
    rw [List.length_map, Cslib.BitString.length_positions]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k.val, hlen_xs ▸ k.isLt⟩, ?_⟩
    simpa [List.getElem_map] using hk
  · rintro ⟨k, hk⟩
    refine ⟨⟨k.val, hlen_xs.symm ▸ k.isLt⟩, ?_⟩
    simpa [List.getElem_map] using hk

private theorem highPos_strictMono {N : ℕ} (B : Cslib.BitString N) :
    let step := 2 ^ efLowWidth N (Cslib.BitString.weight B)
    StrictMono fun k : Fin (Cslib.BitString.weight B) ↦
      ((Cslib.BitString.positions B)[k.val]'(by
        rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step + k.val := by
  intro step k₁ k₂ hlt
  have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
  have hpos_lt : ((Cslib.BitString.positions B)[k₁.val]'(by
        rw [Cslib.BitString.length_positions]; exact k₁.isLt)).val <
      ((Cslib.BitString.positions B)[k₂.val]'(by
        rw [Cslib.BitString.length_positions]; exact k₂.isLt)).val :=
    hp k₁.val k₂.val (by rw [Cslib.BitString.length_positions]; exact k₁.isLt)
      (by rw [Cslib.BitString.length_positions]; exact k₂.isLt) hlt
  have hdiv : ((Cslib.BitString.positions B)[k₁.val]'(by
        rw [Cslib.BitString.length_positions]; exact k₁.isLt)).val / step ≤
      ((Cslib.BitString.positions B)[k₂.val]'(by
        rw [Cslib.BitString.length_positions]; exact k₂.isLt)).val / step :=
    Nat.div_le_div_right (Nat.le_of_lt hpos_lt)
  have hk : k₁.val < k₂.val := hlt
  dsimp only
  omega

private theorem filter_range_eq_map_of_strictMono (H m : ℕ) (f : Fin m → ℕ)
    (hf_mono : StrictMono f) (hf_lt : ∀ k : Fin m, f k < H)
    (P : ℕ → Bool) (hP : ∀ j < H, P j = true ↔ ∃ k : Fin m, f k = j) :
    (List.range H).filter P = (List.finRange m).map f := by
  have h1 : ((List.range H).filter P).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter P
  have h2 : ((List.finRange m).map f).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_map, List.getElem_finRange]
    exact hf_mono hij
  have hperm : ((List.range H).filter P).Perm ((List.finRange m).map f) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter P) ?_).mpr ?_
    · exact (List.nodup_finRange m).map hf_mono.injective
    · intro j
      simp only [List.mem_filter, List.mem_range, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨hj, hp⟩
        exact (hP j hj).mp hp
      · rintro ⟨k, rfl⟩
        exact ⟨hf_lt k, (hP (f k) (hf_lt k)).mpr ⟨k, rfl⟩⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt1 hlt2 ↦ absurd (lt_trans hlt1 hlt2) (lt_irrefl _))
    h1 h2

private theorem listSelect1_ofBitString {N : ℕ} (B : Cslib.BitString N)
    (hb : 0 < Cslib.BitString.weight B) {k : ℕ} (hk : k < Cslib.BitString.weight B) :
    listSelect1 (ofBitString B).highBits k =
      ((Cslib.BitString.positions B)[k]'(by
        rw [Cslib.BitString.length_positions]; exact hk)).val /
        2 ^ efLowWidth N (Cslib.BitString.weight B) + k := by
  have hb0 : Cslib.BitString.weight B ≠ 0 := by omega
  set b := Cslib.BitString.weight B
  set step := 2 ^ efLowWidth N b
  let f : Fin b → ℕ := fun i ↦
    ((Cslib.BitString.positions B)[i.val]'(by
      rw [Cslib.BitString.length_positions]; exact i.isLt)).val / step + i.val
  have hf_lt : ∀ i : Fin b, f i < (ofBitString B).highBits.length := by
    intro i
    have hlen : (ofBitString B).highBits.length = b + (N - 1) / step := by
      simp [ofBitString, b, step, hb0]
    have hxi : ((Cslib.BitString.positions B)[i.val]'(by
        rw [Cslib.BitString.length_positions]; exact i.isLt)).val < N :=
      ((Cslib.BitString.positions B)[i.val]'(by
        rw [Cslib.BitString.length_positions]; exact i.isLt)).isLt
    have hdiv : ((Cslib.BitString.positions B)[i.val]'(by
        rw [Cslib.BitString.length_positions]; exact i.isLt)).val / step ≤ (N - 1) / step :=
      Nat.div_le_div_right (by omega)
    have hi : i.val < b := i.isLt
    dsimp [f]
    omega
  have hfilt : (List.range (ofBitString B).highBits.length).filter
      (fun j ↦ (ofBitString B).highBits.getD j false) = (List.finRange b).map f :=
    filter_range_eq_map_of_strictMono _ b f (highPos_strictMono B) hf_lt
      (fun j ↦ (ofBitString B).highBits.getD j false)
      (fun j hj ↦ highBits_getD_iff B hb hj)
  rw [listSelect1, hfilt]
  have hlen : ((List.finRange b).map f).length = b := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp [f]

/-- Exact correctness of Elias–Fano 0-based `select` (`main.tex:529`). -/
theorem efSelectZero_eq_select1Zero {N : ℕ} (B : Cslib.BitString N) (r : ℕ) :
    (ofBitString B).efSelectZero r = select1Zero B r := by
  unfold efSelectZero select1Zero
  have hnum : (ofBitString B).numOnes = Cslib.BitString.weight B := rfl
  rw [hnum]
  split_ifs with h
  · have hb : 0 < Cslib.BitString.weight B := by omega
    have hsel := listSelect1_ofBitString B hb (k := r - 1) (by omega)
    have hlw : (ofBitString B).lowWidth = efLowWidth N (Cslib.BitString.weight B) := rfl
    rw [hsel, hlw, Nat.add_sub_cancel]
    have hlow_len : (ofBitString B).lowBits.length = Cslib.BitString.weight B := by
      simp [ofBitString, Cslib.BitString.length_positions]
    have hlow : (ofBitString B).lowBits.getD (r - 1) 0 =
        ((Cslib.BitString.positions B)[r - 1]'(by
          rw [Cslib.BitString.length_positions]; omega)).val %
          2 ^ efLowWidth N (Cslib.BitString.weight B) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp [ofBitString]
    rw [hlow, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  · rfl

/-- Exact correctness of Elias–Fano 1-based `select` (`main.tex:529`). -/
theorem efSelect_eq_select1 {N : ℕ} (B : Cslib.BitString N) (r : ℕ) :
    (ofBitString B).efSelect r = select1 B r := by
  unfold efSelect select1
  have hnum : (ofBitString B).numOnes = Cslib.BitString.weight B := rfl
  rw [hnum, efSelectZero_eq_select1Zero]

/-- Number of `1`-bits with high part strictly less than `h`. -/
private def highCountLt {N : ℕ} (B : Cslib.BitString N) (h : ℕ) : ℕ :=
  ((List.finRange (Cslib.BitString.weight B)).filter fun k ↦
    decide (((Cslib.BitString.positions B)[k.val]'(by
      rw [Cslib.BitString.length_positions]; exact k.isLt)).val /
        2 ^ efLowWidth N (Cslib.BitString.weight B) < h)).length

private theorem highCountLt_le_weight {N : ℕ} (B : Cslib.BitString N) (h : ℕ) :
    highCountLt B h ≤ Cslib.BitString.weight B := by
  unfold highCountLt
  exact le_trans (List.length_filter_le _ _) (by simp)

private theorem monotone_highCountLt {N : ℕ} (B : Cslib.BitString N) :
    Monotone (highCountLt B) := by
  intro h₁ h₂ hle
  refine length_filter_le_of_imp _ _ _ fun k _ hk ↦ ?_
  simp only [decide_eq_true_eq] at hk ⊢
  omega

private theorem filter_finRange_downward (b : ℕ) (P : Fin b → Bool)
    (hdown : ∀ i j : Fin b, i < j → P j = true → P i = true) :
    (List.finRange b).filter P = (List.finRange b).take ((List.finRange b).filter P).length := by
  set c := ((List.finRange b).filter P).length
  have hc_le : c ≤ b := le_trans (List.length_filter_le _ _) (by simp)
  refine filter_eq_take_of_iff (List.finRange b) P c
    (by simp only [List.length_finRange]; exact hc_le) fun i hi ↦ ?_
  simp only [List.getElem_finRange]
  have hib : i < b := by simpa using hi
  constructor
  · intro hPi
    by_contra hge
    have hci : c ≤ i := by omega
    have hall : ∀ j < i + 1, ∀ (hj : j < b), P ⟨j, hj⟩ = true := by
      intro j hji hj
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
      · exact hPi
      · exact hdown ⟨j, hj⟩ ⟨i, hib⟩ hlt hPi
    have hge' : i + 1 ≤ c := by
      have htake : ((List.finRange b).take (i + 1)).filter P = (List.finRange b).take (i + 1) := by
        refine List.filter_eq_self.mpr fun x hx ↦ ?_
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_take, List.getElem_finRange]
        rw [List.length_take, List.length_finRange] at hidx
        exact hall idx (by omega) (by omega)
      have hsplit : List.finRange b =
          (List.finRange b).take (i + 1) ++ (List.finRange b).drop (i + 1) :=
        (List.take_append_drop _ _).symm
      calc
        i + 1 = ((List.finRange b).take (i + 1)).length := by
          rw [List.length_take, List.length_finRange]; omega
        _ = (((List.finRange b).take (i + 1)).filter P).length := by rw [htake]
        _ ≤ ((List.finRange b).filter P).length := by
          conv_rhs => rw [hsplit, List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        _ = c := rfl
    omega
  · intro hic
    by_contra hPi
    have hfalse : ∀ j ≥ i, ∀ (hj : j < b), P ⟨j, hj⟩ = false := by
      intro j hji hj
      cases hpj : P ⟨j, hj⟩
      · rfl
      · exfalso
        rcases Nat.eq_or_lt_of_le hji with rfl | hlt
        · exact hPi hpj
        · exact hPi (hdown ⟨i, hib⟩ ⟨j, hj⟩ hlt hpj)
    have hsplit : List.finRange b = (List.finRange b).take i ++ (List.finRange b).drop i :=
      (List.take_append_drop _ _).symm
    have hdrop_nil : ((List.finRange b).drop i).filter P = [] := by
      refine List.filter_eq_nil_iff.mpr fun x hx ↦ ?_
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop, List.getElem_finRange]
      simp [hfalse (i + idx) (Nat.le_add_right _ _) (by
        rw [List.length_drop, List.length_finRange] at hidx; omega)]
    have hle' : c ≤ i := by
      calc
        c = ((List.finRange b).filter P).length := rfl
        _ = (((List.finRange b).take i).filter P).length := by
          conv_lhs => rw [hsplit, List.filter_append, hdrop_nil, List.append_nil]
        _ ≤ ((List.finRange b).take i).length := List.length_filter_le _ _
        _ = i := by rw [List.length_take, List.length_finRange]; omega
    omega

private theorem mem_finRange_take_iff {b c : ℕ} (hc : c ≤ b) (k : Fin b) :
    k ∈ (List.finRange b).take c ↔ k.val < c := by
  rw [List.mem_iff_getElem]
  simp only [List.length_take, List.length_finRange, List.getElem_take, List.getElem_finRange]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hval := congrArg Fin.val heq
    simp only [Fin.val_cast] at hval
    omega
  · intro hk
    exact ⟨k.val, by omega, by ext; simp⟩

private theorem highCountLt_prefix_iff {N : ℕ} (B : Cslib.BitString N) (h : ℕ)
    (k : Fin (Cslib.BitString.weight B)) :
    ((Cslib.BitString.positions B)[k.val]'(by
        rw [Cslib.BitString.length_positions]; exact k.isLt)).val /
          2 ^ efLowWidth N (Cslib.BitString.weight B) < h ↔
      k.val < highCountLt B h := by
  let b := Cslib.BitString.weight B
  let step := 2 ^ efLowWidth N b
  have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
  let P : Fin b → Bool := fun i ↦
    decide (((Cslib.BitString.positions B)[i.val]'(by
      rw [Cslib.BitString.length_positions]; exact i.isLt)).val / step < h)
  have hdown : ∀ i j : Fin b, i < j → P j = true → P i = true := by
    intro i j hij hPj
    simp only [P, decide_eq_true_eq] at hPj ⊢
    have hle := Nat.div_le_div_right (c := step) (Nat.le_of_lt (hp i.val j.val
      (by rw [Cslib.BitString.length_positions]; exact i.isLt)
      (by rw [Cslib.BitString.length_positions]; exact j.isLt) hij))
    exact lt_of_le_of_lt hle hPj
  have heq := filter_finRange_downward b P hdown
  have hmem : k ∈ (List.finRange b).filter P ↔ k ∈ (List.finRange b).take (highCountLt B h) := by
    rw [heq]; rfl
  rw [List.mem_filter, mem_finRange_take_iff (highCountLt_le_weight B h)] at hmem
  simpa [P, List.mem_finRange] using hmem

private theorem highBucketStart_eq_highCountLt {N : ℕ} (B : Cslib.BitString N)
    (hb : 0 < Cslib.BitString.weight B) (h : ℕ) :
    (ofBitString B).highBucketStart h = highCountLt B h := by
  have hb0 : Cslib.BitString.weight B ≠ 0 := by omega
  let b := Cslib.BitString.weight B
  let step := 2 ^ efLowWidth N b
  let H := b + (N - 1) / step
  have hlenH : (ofBitString B).highBits.length = H := by
    simp [ofBitString, b, step, H, hb0]
  cases h with
  | zero =>
    simp only [highBucketStart, ↓reduceIte, highCountLt]
    have hnil : (List.finRange b).filter (fun k ↦ decide (((Cslib.BitString.positions B)[k.val]'(by
        rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step < 0)) = [] := by
      simp
    rw [hnil]; rfl
  | succ h' =>
    simp only [highBucketStart, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    let g : Fin ((N - 1) / step) → ℕ := fun t ↦ t.val + highCountLt B (t.val + 1)
    have hg_mono : StrictMono g := by
      intro t₁ t₂ hlt
      have hcnt : highCountLt B (t₁.val + 1) ≤ highCountLt B (t₂.val + 1) :=
        monotone_highCountLt B (by exact Nat.add_le_add_right (Nat.le_of_lt hlt) 1)
      have ht : t₁.val < t₂.val := hlt
      dsimp [g]
      omega
    have hg_lt : ∀ t : Fin ((N - 1) / step), g t < H := by
      intro t
      have hc := highCountLt_le_weight B (t.val + 1)
      have ht := t.isLt
      dsimp [g, H, b]
      omega
    have hfilt0 : (List.range (ofBitString B).highBits.length).filter
        (fun j ↦ !((ofBitString B).highBits.getD j false)) =
        (List.finRange ((N - 1) / step)).map g := by
      rw [hlenH]
      refine filter_range_eq_map_of_strictMono H ((N - 1) / step) g hg_mono hg_lt
        (fun j ↦ !((ofBitString B).highBits.getD j false)) ?_
      intro j hj
      have hj' : j < (ofBitString B).highBits.length := by rw [hlenH]; exact hj
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, highBits_getD_iff B hb hj']
      constructor
      · intro hnot
        let Q : Fin b → Bool := fun k ↦
          decide (((Cslib.BitString.positions B)[k.val]'(by
            rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step + k.val < j)
        have hQdown : ∀ i k : Fin b, i < k → Q k = true → Q i = true := by
          intro i k hik hQk
          simp only [Q, decide_eq_true_eq] at hQk ⊢
          exact lt_trans (highPos_strictMono B hik) hQk
        set c := ((List.finRange b).filter Q).length
        have hc_le : c ≤ b := le_trans (List.length_filter_le _ _) (by simp)
        have hQiff : ∀ k : Fin b,
            ((Cslib.BitString.positions B)[k.val]'(by
              rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step + k.val < j ↔
              k.val < c := by
          intro k
          have heq := filter_finRange_downward b Q hQdown
          have hmem : k ∈ (List.finRange b).filter Q ↔ k ∈ (List.finRange b).take c := by
            rw [heq]
          rw [List.mem_filter, mem_finRange_take_iff hc_le] at hmem
          simpa [Q, List.mem_finRange] using hmem
        have hcj : c ≤ j := by
          cases hc_eq : c with
          | zero => exact Nat.zero_le _
          | succ c' =>
            have hlt := (hQiff ⟨c', by omega⟩).mpr (by change c' < c; omega)
            have hle' : c' < j := Nat.lt_of_le_of_lt (Nat.le_add_left c' _) hlt
            omega
        let t := j - c
        have hcnt_eq : highCountLt B (t + 1) = c := by
          have hset : ∀ k : Fin b, k.val < highCountLt B (t + 1) ↔ k.val < c := by
            intro k
            rw [← highCountLt_prefix_iff B (t + 1) k]
            constructor
            · intro hlt
              by_contra hge
              have hck : c ≤ k.val := by omega
              have hge_j : j ≤ ((Cslib.BitString.positions B)[k.val]'(by
                  rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step + k.val := by
                by_contra hlt_j
                exact absurd ((hQiff k).mp (by omega)) (by omega)
              have hne_j : ((Cslib.BitString.positions B)[k.val]'(by
                  rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step + k.val ≠ j :=
                fun heq ↦ hnot ⟨k, heq⟩
              rcases Nat.eq_or_lt_of_le hck with heqc | hltc
              · dsimp only [b, step, t] at hlt hge_j hne_j ⊢; omega
              · have hc_ge : j ≤ ((Cslib.BitString.positions B)[c]'(by
                    rw [Cslib.BitString.length_positions]; omega)).val / step + c := by
                  by_contra hlt_j
                  have hlt' := (hQiff ⟨c, by omega⟩).mp (by dsimp only; omega)
                  exact absurd hlt' (Nat.lt_irrefl c)
                have hc_ne : ((Cslib.BitString.positions B)[c]'(by
                    rw [Cslib.BitString.length_positions]; omega)).val / step + c ≠ j :=
                  fun heq ↦ hnot ⟨⟨c, by omega⟩, heq⟩
                have hdiv_le : ((Cslib.BitString.positions B)[c]'(by
                    rw [Cslib.BitString.length_positions]; omega)).val / step ≤
                    ((Cslib.BitString.positions B)[k.val]'(by
                      rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step :=
                  Nat.div_le_div_right (Nat.le_of_lt (List.pairwise_iff_getElem.mp
                    (Cslib.BitString.pairwise_positions B) c k.val
                    (by rw [Cslib.BitString.length_positions]; omega)
                    (by rw [Cslib.BitString.length_positions]; exact k.isLt) hltc))
                dsimp only [b, step, t] at hlt hc_ge hc_ne hdiv_le ⊢
                omega
            · intro hkc
              have hcpos : 0 < c := by omega
              have hlast := (hQiff ⟨c - 1, by omega⟩).mpr (by dsimp only; omega)
              dsimp only at hlast
              have hdiv_le : ((Cslib.BitString.positions B)[k.val]'(by
                  rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step ≤
                  ((Cslib.BitString.positions B)[c - 1]'(by
                    rw [Cslib.BitString.length_positions]; omega)).val / step := by
                rcases Nat.eq_or_lt_of_le (show k.val ≤ c - 1 by omega) with heq | hlt
                · simp [heq]
                · exact Nat.div_le_div_right (Nat.le_of_lt (List.pairwise_iff_getElem.mp
                    (Cslib.BitString.pairwise_positions B) k.val (c - 1)
                    (by rw [Cslib.BitString.length_positions]; exact k.isLt)
                    (by rw [Cslib.BitString.length_positions]; omega) hlt))
              dsimp only [b, step, t] at hlast hdiv_le ⊢
              omega
          have hc1 := highCountLt_le_weight B (t + 1)
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd ((hset ⟨highCountLt B (t + 1), by omega⟩).mpr hlt) (Nat.lt_irrefl _)
          · exact absurd ((hset ⟨c, by omega⟩).mp hgt) (Nat.lt_irrefl _)
        have ht_lt : t < (N - 1) / step := by
          by_cases hcb : c < b
          · have hc_ge : j ≤ ((Cslib.BitString.positions B)[c]'(by
                rw [Cslib.BitString.length_positions]; exact hcb)).val / step + c := by
              by_contra hlt_j
              have hlt' := (hQiff ⟨c, hcb⟩).mp (by dsimp only; omega)
              exact absurd hlt' (Nat.lt_irrefl c)
            have hc_ne : ((Cslib.BitString.positions B)[c]'(by
                rw [Cslib.BitString.length_positions]; exact hcb)).val / step + c ≠ j :=
              fun heq ↦ hnot ⟨⟨c, hcb⟩, heq⟩
            have hxi : ((Cslib.BitString.positions B)[c]'(by
                rw [Cslib.BitString.length_positions]; exact hcb)).val < N :=
              ((Cslib.BitString.positions B)[c]'(by
                rw [Cslib.BitString.length_positions]; exact hcb)).isLt
            have hdiv : ((Cslib.BitString.positions B)[c]'(by
                rw [Cslib.BitString.length_positions]; exact hcb)).val / step ≤ (N - 1) / step :=
              Nat.div_le_div_right (by omega)
            dsimp only [t]
            omega
          · have hceq : c = b := by omega
            dsimp only [H, t] at hj ⊢
            omega
        exact ⟨⟨t, ht_lt⟩, by dsimp [g]; rw [hcnt_eq]; dsimp only [t]; omega⟩
      · rintro ⟨t, rfl⟩ ⟨k, hk⟩
        dsimp only [g] at hk
        by_cases hkc : k.val < highCountLt B (t.val + 1)
        · have hdiv := (highCountLt_prefix_iff B (t.val + 1) k).mpr hkc
          dsimp only [b, step] at hk hdiv ⊢
          omega
        · have hdiv : ¬ (((Cslib.BitString.positions B)[k.val]'(by
              rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step < t.val + 1) :=
            fun hlt ↦ hkc ((highCountLt_prefix_iff B (t.val + 1) k).mp hlt)
          dsimp only [b, step] at hk hdiv ⊢
          omega
    rw [listSelect0, hfilt0]
    by_cases hlt : h' < (N - 1) / step
    · rw [List.getElem?_eq_getElem
        (by simp only [List.length_map, List.length_finRange]; exact hlt)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, g]
      omega
    · rw [List.getElem?_eq_none (by simp; omega)]
      have hnum : (ofBitString B).numOnes = b := rfl
      rw [hnum]
      symm
      unfold highCountLt
      have hall : ∀ k ∈ List.finRange b,
          decide (((Cslib.BitString.positions B)[k.val]'(by
            rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step < h' + 1) = true := by
        intro k _
        simp only [decide_eq_true_eq]
        have hxi := ((Cslib.BitString.positions B)[k.val]'(by
          rw [Cslib.BitString.length_positions]; exact k.isLt)).isLt
        have hdiv : ((Cslib.BitString.positions B)[k.val]'(by
            rw [Cslib.BitString.length_positions]; exact k.isLt)).val / step ≤ (N - 1) / step :=
          Nat.div_le_div_right (by omega)
        omega
      rw [List.filter_eq_self.mpr hall, List.length_finRange]

/-- Exact correctness of Elias–Fano `rank`: `(ofBitString B).efRank p = rank1 B p` for all `p`
(`main.tex:529`). -/
theorem efRank_eq_rank1 {N : ℕ} (B : Cslib.BitString N) (p : ℕ) :
    (ofBitString B).efRank p = rank1 B p := by
  by_cases hp0 : p = 0
  · subst hp0; simp [efRank]
  by_cases hb0 : Cslib.BitString.weight B = 0
  · have hr0 : rank1 B p = 0 := Nat.eq_zero_of_le_zero (hb0 ▸ rank1_le_weight B p)
    rw [hr0]
    unfold efRank
    simp only [hp0, ↓reduceIte]
    have hlo0 : (ofBitString B).highBucketStart ((p - 1) / 2 ^ (ofBitString B).lowWidth) = 0 := by
      unfold highBucketStart listSelect0 ofBitString
      simp [hb0]
    have hhi0 :
        (ofBitString B).highBucketStart ((p - 1) / 2 ^ (ofBitString B).lowWidth + 1) = 0 := by
      unfold highBucketStart listSelect0 ofBitString
      simp [hb0]
    rw [hlo0, hhi0, Cslib.Algorithms.Lean.lowerBound_of_le _ (le_refl 0)]
  have hb : 0 < Cslib.BitString.weight B := by omega
  let b := Cslib.BitString.weight B
  let step := 2 ^ efLowWidth N b
  have hstep_pos : 0 < step := Nat.two_pow_pos _
  let target := p - 1
  let h := target / step
  let loT := target % step
  have hlo_eq : (ofBitString B).highBucketStart h = highCountLt B h :=
    highBucketStart_eq_highCountLt B hb h
  have hhi_eq : (ofBitString B).highBucketStart (h + 1) = highCountLt B (h + 1) :=
    highBucketStart_eq_highCountLt B hb (h + 1)
  have hlo_le_hi : highCountLt B h ≤ highCountLt B (h + 1) :=
    monotone_highCountLt B (Nat.le_succ h)
  have hhi_le_b : highCountLt B (h + 1) ≤ b := highCountLt_le_weight B (h + 1)
  have hlow_getD : ∀ k (hk : k < b),
      (ofBitString B).lowBits.getD k 0 =
        ((Cslib.BitString.positions B)[k]'(by
          rw [Cslib.BitString.length_positions]; exact hk)).val % step := by
    intro k hk
    have hlen : (ofBitString B).lowBits.length = b := by
      simp [ofBitString, b, Cslib.BitString.length_positions]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [ofBitString, b, step]
  have hdiv_bucket : ∀ k (hlo : highCountLt B h ≤ k) (hhi : k < highCountLt B (h + 1)),
      ((Cslib.BitString.positions B)[k]'(by
        rw [Cslib.BitString.length_positions]; omega)).val / step = h := by
    intro k hlo hhi
    have hlt := (highCountLt_prefix_iff B (h + 1) ⟨k, by omega⟩).mpr hhi
    have hge : ¬ (((Cslib.BitString.positions B)[k]'(by
        rw [Cslib.BitString.length_positions]; omega)).val / step < h) :=
      fun h' ↦ absurd ((highCountLt_prefix_iff B h ⟨k, by omega⟩).mp h') (by
        change ¬ (k < highCountLt B h); omega)
    dsimp only [b, step] at hlt hge ⊢
    omega
  let pred : ℕ → Bool := fun k ↦ decide ((ofBitString B).lowBits.getD k 0 ≤ loT)
  have hmono : ∀ m m', highCountLt B h ≤ m → m ≤ m' → m' < highCountLt B (h + 1) →
      pred m' = true → pred m = true := by
    intro m m' hmlo hmm' hm'hi hpm'
    simp only [pred, decide_eq_true_eq] at hpm' ⊢
    rw [hlow_getD m (by omega)]
    rw [hlow_getD m' (by omega)] at hpm'
    have hd1 := hdiv_bucket m hmlo (by omega)
    have hd2 := hdiv_bucket m' (by omega) hm'hi
    have hpos_le : ((Cslib.BitString.positions B)[m]'(by
        rw [Cslib.BitString.length_positions]; omega)).val ≤
        ((Cslib.BitString.positions B)[m']'(by
          rw [Cslib.BitString.length_positions]; omega)).val := by
      rcases Nat.eq_or_lt_of_le hmm' with rfl | hlt
      · exact le_refl _
      · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
          m m' (by rw [Cslib.BitString.length_positions]; omega)
          (by rw [Cslib.BitString.length_positions]; omega) hlt)
    have h1 := Nat.div_add_mod ((Cslib.BitString.positions B)[m]'(by
        rw [Cslib.BitString.length_positions]; omega)).val step
    have h2 := Nat.div_add_mod ((Cslib.BitString.positions B)[m']'(by
        rw [Cslib.BitString.length_positions]; omega)).val step
    rw [hd1] at h1
    rw [hd2] at h2
    omega
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec pred hmono
  set r := Cslib.Algorithms.Lean.lowerBound pred (highCountLt B h) (highCountLt B (h + 1))
  have hr_lo : highCountLt B h ≤ r := hspec.1
  have hr_hi : r ≤ highCountLt B (h + 1) := by
    have := hspec.2.1
    rw [max_eq_right hlo_le_hi] at this
    exact this
  have hef_eq : (ofBitString B).efRank p = r := by
    unfold efRank
    simp only [hp0, ↓reduceIte]
    change Cslib.Algorithms.Lean.lowerBound pred
      ((ofBitString B).highBucketStart h) ((ofBitString B).highBucketStart (h + 1)) = r
    rw [hlo_eq, hhi_eq]
  rw [hef_eq]
  symm
  refine rank1_eq_of_bounds B (by omega) ?_ ?_
  · intro hr1
    have hsel : select1Zero B r = ((Cslib.BitString.positions B)[r - 1]'(by
        rw [Cslib.BitString.length_positions]; omega)).val := by
      have hrle : r ≤ Cslib.BitString.weight B := by omega
      simp [select1Zero, hr1, hrle]
    rw [hsel]
    have hdm := Nat.div_add_mod ((Cslib.BitString.positions B)[r - 1]'(by
        rw [Cslib.BitString.length_positions]; omega)).val step
    have hdmT := Nat.div_add_mod target step
    by_cases hlt_lo : r - 1 < highCountLt B h
    · have hdiv := (highCountLt_prefix_iff B h ⟨r - 1, by omega⟩).mpr hlt_lo
      have hmod := Nat.mod_lt ((Cslib.BitString.positions B)[r - 1]'(by
          rw [Cslib.BitString.length_positions]; omega)).val hstep_pos
      have hmul : step * (((Cslib.BitString.positions B)[r - 1]'(by
          rw [Cslib.BitString.length_positions]; omega)).val / step + 1) ≤ step * h :=
        Nat.mul_le_mul_left step hdiv
      rw [Nat.mul_add, Nat.mul_one] at hmul
      dsimp only [target, h, loT, step] at hdm hdmT hmod hmul ⊢
      omega
    · have hge_lo : highCountLt B h ≤ r - 1 := by omega
      have hdiv := hdiv_bucket (r - 1) hge_lo (by omega)
      have htrue := hspec.2.2.1 (r - 1) hge_lo (by omega)
      simp only [pred, decide_eq_true_eq] at htrue
      rw [hlow_getD (r - 1) (by omega)] at htrue
      rw [hdiv] at hdm
      dsimp only [target, h, loT, step] at hdm hdmT htrue ⊢
      omega
  · intro hr_lt_b
    have hsel : select1Zero B (r + 1) = ((Cslib.BitString.positions B)[r]'(by
        rw [Cslib.BitString.length_positions]; omega)).val := by
      have hrle : r + 1 ≤ Cslib.BitString.weight B := by omega
      simp [select1Zero, show 1 ≤ r + 1 by omega, hrle]
    rw [hsel]
    have hdm := Nat.div_add_mod ((Cslib.BitString.positions B)[r]'(by
        rw [Cslib.BitString.length_positions]; omega)).val step
    have hdmT := Nat.div_add_mod target step
    by_cases hlt_hi : r < highCountLt B (h + 1)
    · have hdiv := hdiv_bucket r hr_lo hlt_hi
      have hfalse := hspec.2.2.2 r (le_refl r) hlt_hi
      simp only [pred, decide_eq_false_iff_not, not_le] at hfalse
      rw [hlow_getD r (by omega)] at hfalse
      rw [hdiv] at hdm
      dsimp only [target, h, loT, step] at hdm hdmT hfalse ⊢
      omega
    · have hge_hi : highCountLt B (h + 1) ≤ r := by omega
      have hdiv : ¬ (((Cslib.BitString.positions B)[r]'(by
          rw [Cslib.BitString.length_positions]; omega)).val / step < h + 1) :=
        fun h' ↦ absurd ((highCountLt_prefix_iff B (h + 1) ⟨r, hr_lt_b⟩).mp h') (by omega)
      have hmodT := Nat.mod_lt target hstep_pos
      have hmul : step * (h + 1) ≤ step * (((Cslib.BitString.positions B)[r]'(by
          rw [Cslib.BitString.length_positions]; omega)).val / step) :=
        Nat.mul_le_mul_left step (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      dsimp only [target, h, loT, step] at hdm hdmT hmodT hmul ⊢
      omega

/-- Bucket width bound: every Elias–Fano bucket has at most `2 ^ ℓ` elements. -/
theorem bucket_width_le {N : ℕ} (B : Cslib.BitString N) (h : ℕ) :
    (ofBitString B).highBucketStart (h + 1) - (ofBitString B).highBucketStart h ≤
      2 ^ (ofBitString B).lowWidth := by
  by_cases hb0 : Cslib.BitString.weight B = 0
  · have h1 : (ofBitString B).highBucketStart (h + 1) = 0 := by
      unfold highBucketStart listSelect0 ofBitString; simp [hb0]
    rw [h1]; simp
  have hb : 0 < Cslib.BitString.weight B := by omega
  rw [highBucketStart_eq_highCountLt B hb (h + 1), highBucketStart_eq_highCountLt B hb h]
  let b := Cslib.BitString.weight B
  let step := 2 ^ efLowWidth N b
  have hstep_pos : 0 < step := Nat.two_pow_pos _
  let bLo := highCountLt B h
  let bHi := highCountLt B (h + 1)
  have hhi_le : bHi ≤ b := highCountLt_le_weight B (h + 1)
  let f : Fin (bHi - bLo) → Fin step := fun i ↦
    ⟨((Cslib.BitString.positions B)[bLo + i.val]'(by
        rw [Cslib.BitString.length_positions]; omega)).val % step,
      Nat.mod_lt _ hstep_pos⟩
  have hfinj : Function.Injective f := by
    intro i₁ i₂ heq
    have hmod_eq : ((Cslib.BitString.positions B)[bLo + i₁.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val % step =
        ((Cslib.BitString.positions B)[bLo + i₂.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val % step :=
      congrArg Fin.val heq
    have hdiv : ∀ i : Fin (bHi - bLo),
        ((Cslib.BitString.positions B)[bLo + i.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val / step = h := by
      intro i
      have hi_lt : bLo + i.val < bHi := by have := i.isLt; omega
      have hlt := (highCountLt_prefix_iff B (h + 1) ⟨bLo + i.val, by omega⟩).mpr hi_lt
      have hge : ¬ (((Cslib.BitString.positions B)[bLo + i.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val / step < h) :=
        fun h' ↦ absurd ((highCountLt_prefix_iff B h ⟨bLo + i.val, by omega⟩).mp h') (by
          change ¬ (bLo + i.val < bLo); omega)
      dsimp only [b, step] at hlt hge ⊢
      omega
    have hval_eq : ((Cslib.BitString.positions B)[bLo + i₁.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val =
        ((Cslib.BitString.positions B)[bLo + i₂.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val := by
      have h1 := Nat.div_add_mod ((Cslib.BitString.positions B)[bLo + i₁.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val step
      have h2 := Nat.div_add_mod ((Cslib.BitString.positions B)[bLo + i₂.val]'(by
          rw [Cslib.BitString.length_positions]; omega)).val step
      rw [hdiv i₁] at h1
      rw [hdiv i₂] at h2
      omega
    have hp := List.pairwise_iff_getElem.mp (Cslib.BitString.pairwise_positions B)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h' ↦ hne (Fin.ext h')) with hlt | hgt
    · have := hp (bLo + i₁.val) (bLo + i₂.val)
        (by rw [Cslib.BitString.length_positions]; omega)
        (by rw [Cslib.BitString.length_positions]; omega) (by omega)
      omega
    · have := hp (bLo + i₂.val) (bLo + i₁.val)
        (by rw [Cslib.BitString.length_positions]; omega)
        (by rw [Cslib.BitString.length_positions]; omega) (by omega)
      omega
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_fin] at hcard
  exact hcard

/-- Exact binary-search probe complexity of Elias–Fano `rank`: at most
`⌊log₂(N / b)⌋ + 1 = O(log(|B| / b))` probes (`main.tex:529`). -/
theorem efRank_probes_le {N : ℕ} (B : Cslib.BitString N) (p : ℕ) :
    ((ofBitString B).efRankQuery p).countQueries ((ofBitString B).efRankOracle p) ≤
      Nat.log 2 (N / Cslib.BitString.weight B) + 1 := by
  unfold efRankQuery
  split_ifs with hp
  · simp [Cslib.FreeM.countQueries]
  · set h := (p - 1) / 2 ^ (ofBitString B).lowWidth
    calc
      (Cslib.Query.lowerBoundQ _ _).countQueries _
          ≤ Nat.log 2 ((ofBitString B).highBucketStart (h + 1) -
              (ofBitString B).highBucketStart h) + 1 :=
        Cslib.Query.countQueries_lowerBoundQ_le _ _ _
      _ ≤ Nat.log 2 (2 ^ (ofBitString B).lowWidth) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (bucket_width_le B _)) 1
      _ = Nat.log 2 (N / Cslib.BitString.weight B) + 1 := by
        rw [Nat.log_pow (by decide : 1 < 2)]
        rfl

private theorem two_rpow_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ u ≤ 1 + u := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (show 0 ≤ 1 - u by linarith) hu0 (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_one] at hconv
  rw [mul_comm]
  linarith

/-- Exact Okanohara–Sadakane (2007) sparse bitvector space bound (`main.tex:529`):
when `0 < b`, the Elias–Fano representation requires at most `b * (2 + log₂(N / b))` bits. -/
theorem bitSize_le {N : ℕ} (B : Cslib.BitString N) (hb : 0 < Cslib.BitString.weight B) :
    ((ofBitString B).bitSize : ℝ) ≤
      (Cslib.BitString.weight B : ℝ) *
        (2 + Real.logb 2 ((N : ℝ) / (Cslib.BitString.weight B : ℝ))) := by
  set b := Cslib.BitString.weight B
  have hb0 : b ≠ 0 := by omega
  have hb_le_N : b ≤ N := Cslib.BitString.weight_le_length B
  have hN_pos : 0 < N := by omega
  set ℓ := efLowWidth N b
  have hdiv_pos : 1 ≤ N / b := Nat.div_pos hb_le_N hb
  have hpow_le : 2 ^ ℓ ≤ N / b := Nat.pow_log_le_self 2 (by omega)
  have hdiv_lt : N / b < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N / b)
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpow_pos_r : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hN_div_b_ge : (2 : ℝ) ^ ℓ ≤ (N : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hb_pos_r]
    have hmul : 2 ^ ℓ * b ≤ N := le_trans (Nat.mul_le_mul_right b hpow_le) (Nat.div_mul_le_self N b)
    exact_mod_cast hmul
  have hN_div_b_lt : (N : ℝ) / (b : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by
    rw [div_lt_iff₀ hb_pos_r]
    have hmul : N < 2 ^ (ℓ + 1) * b := Nat.lt_mul_of_div_lt hdiv_lt hb
    exact_mod_cast hmul
  have hratio_pos : (0 : ℝ) < (N : ℝ) / (b : ℝ) := by positivity
  set u : ℝ := Real.logb 2 ((N : ℝ) / (b : ℝ)) - (ℓ : ℝ)
  have hlog_ge : (ℓ : ℝ) ≤ Real.logb 2 ((N : ℝ) / (b : ℝ)) := by
    have h0 : Real.logb 2 ((2 : ℝ) ^ ℓ) = (ℓ : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [← h0]
    exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpow_pos_r hN_div_b_ge
  have hlog_lt : Real.logb 2 ((N : ℝ) / (b : ℝ)) < (ℓ : ℝ) + 1 := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (ℓ + 1)) = (ℓ : ℝ) + 1 := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      push_cast
      rfl
    rw [← h1]
    exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hratio_pos hN_div_b_lt
  have hu0 : 0 ≤ u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have h2u : (2 : ℝ) ^ u = (N : ℝ) / ((b : ℝ) * (2 : ℝ) ^ ℓ) := by
    have hsum : (2 : ℝ) ^ (u + (ℓ : ℝ)) = (N : ℝ) / (b : ℝ) := by
      have : u + (ℓ : ℝ) = Real.logb 2 ((N : ℝ) / (b : ℝ)) := by ring
      rw [this, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hratio_pos]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at hsum
    rw [eq_div_iff (by positivity), ← mul_assoc, mul_comm ((2 : ℝ) ^ u) (b : ℝ), mul_assoc, hsum]
    field_simp
  have hbit_eq : (ofBitString B).bitSize = b * ℓ + (b + (N - 1) / 2 ^ ℓ) := by
    simp [bitSize, ofBitString, b, ℓ, hb0]
  have hdiv_real : (((N - 1) / 2 ^ ℓ : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ ℓ := by
    rw [le_div_iff₀ hpow_pos_r]
    have hnat : (N - 1) / 2 ^ ℓ * 2 ^ ℓ ≤ N :=
      le_trans (Nat.div_mul_le_self (N - 1) (2 ^ ℓ)) (Nat.sub_le N 1)
    exact_mod_cast hnat
  have h2u_le : (2 : ℝ) ^ u ≤ 1 + u := two_rpow_le_one_add hu0 hu1
  have hN_div_pow : (N : ℝ) / (2 : ℝ) ^ ℓ = (b : ℝ) * (2 : ℝ) ^ u := by
    rw [h2u]
    field_simp
  calc
    ((ofBitString B).bitSize : ℝ)
        = (b : ℝ) * (ℓ : ℝ) + (b : ℝ) + (((N - 1) / 2 ^ ℓ : ℕ) : ℝ) := by
          rw [hbit_eq]; push_cast; ring
    _ ≤ (b : ℝ) * (ℓ : ℝ) + (b : ℝ) + (N : ℝ) / (2 : ℝ) ^ ℓ := by linarith
    _ = (b : ℝ) * ((ℓ : ℝ) + 1 + (2 : ℝ) ^ u) := by rw [hN_div_pow]; ring
    _ ≤ (b : ℝ) * ((ℓ : ℝ) + 1 + (1 + u)) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hb_pos_r)
    _ = (b : ℝ) * (2 + Real.logb 2 ((N : ℝ) / (b : ℝ))) := by
          dsimp [u]; ring

end SparseBitVector

end Papers.arxiv_2407_08190
