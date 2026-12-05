module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.SideDistance
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Computing `h(u)` in `O(|A| · |u|)` Time on the Word RAM

Formalization of Section 4.1 (`subsec-algo-h`), Corollary `coro-algo-h` of Philippe Schnoebelen
and Isa Vialard, "On the piecewise complexity of words" (`arXiv:2412.16560`).

## Main definitions

* `FinWord`: a word `u : List (Fin k)` over a finite non-empty alphabet `Fin k` (`k : ℕ+`).
* `encodeFinWord`: length-free word-RAM input list `k :: u.map Fin.val` (placed by `Data.init` at
  addresses `1 .. |u| + 1` with total length `|u| + 1` at address `0`).
* `hTableCode`, `hTableProgram`: structured and flat standard word-RAM programs computing `h(u)`
  via the dynamic-programming equations `(R4)` and `(L4)`.

## Main results

* `piecewiseComplexity_eq_sup_take_drop`: characterization of `h(u)` as the maximum of
  `r(u.take i, a) + ℓ(a, u.drop i) + 1` over `0 ≤ i ≤ |u|` and `a : A`.
* `hTableCode_exec`: exact correctness and `O(|A| · (|u| + 1))` instruction bound for `hTableCode`.
* `piecewiseComplexity_uniformComputableInTimeLogWord` (Corollary `coro-algo-h`): `h(u)` is
  uniformly computable on the standard word RAM in `O(|A| · (|u| + 1))` instructions under the
  transdichotomous word-size assumption `w ≥ 3 · (⌊log₂(|A| + |u| + 1)⌋ + 1)`, hence in linear
  time `O(|u| + 1)` for any fixed finite alphabet `A`.
-/

public section

namespace Papers.arxiv_2412_16560

open Cslib.WordRAM

universe u

section DPCharacterization

/-- Characterization of `h(u)` over all prefix/suffix splits `i ∈ {0, …, |u|}` and letters
`a : A`, directly matching Corollary `coro-algo-h` and Proposition `prop-hu-delta-u-u1au2`. -/
theorem piecewiseComplexity_eq_sup_take_drop {A : Type u} [Fintype A] [Nonempty A] (u : List A) :
    piecewiseComplexity u =
      Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
        fun i : Fin (u.length + 1) ↦
          Finset.univ.sup' Finset.univ_nonempty fun a : A ↦
            rightDistLetter (u.take i.1) a + leftDistLetter a (u.drop i.1) + 1 := by
  apply le_antisymm
  · obtain ⟨u₁, u₂, a, hu_eq, hh⟩ := exists_split_piecewiseComplexity u
    rw [hh]
    have hi_le : u₁.length ≤ u.length := by
      have := congrArg List.length hu_eq; simp at this; omega
    have htake : u.take u₁.length = u₁ := by rw [hu_eq, List.take_left]
    have hdrop : u.drop u₁.length = u₂ := by rw [hu_eq, List.drop_left]
    have h1 := Finset.le_sup' (f := fun b : A ↦
      rightDistLetter (u.take u₁.length) b + leftDistLetter b (u.drop u₁.length) + 1)
      (Finset.mem_univ a)
    have h2 := Finset.le_sup' (f := fun i : Fin (u.length + 1) ↦
      Finset.univ.sup' Finset.univ_nonempty fun b : A ↦
        rightDistLetter (u.take i.1) b + leftDistLetter b (u.drop i.1) + 1)
      (Finset.mem_univ ⟨u₁.length, Nat.lt_succ_of_le hi_le⟩)
    dsimp only at h1 h2
    have h12 := h1.trans h2
    rw [htake, hdrop] at h12
    exact h12
  · refine Finset.sup'_le _ _ fun i _ ↦ Finset.sup'_le _ _ fun a _ ↦ ?_
    exact sideDist_add_one_le_piecewiseComplexity (List.take_append_drop i.1 u).symm a

/-- Trivial upper bound `r(u, a) ≤ |u|`, proved directly from `(R4)`. -/
theorem rightDistLetter_le_length {A : Type u} (u : List A) (a : A) :
    rightDistLetter u a ≤ u.length := by
  classical
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u' b ih =>
    rw [rightDistLetter_concat, List.length_append, List.length_singleton]
    split_ifs
    · omega
    · exact (min_le_right _ _).trans (by omega)

/-- Trivial upper bound `ℓ(a, u) ≤ |u|`. -/
theorem leftDistLetter_le_length {A : Type u} (a : A) (u : List A) :
    leftDistLetter a u ≤ u.length := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, ← List.length_reverse]
  exact rightDistLetter_le_length u.reverse a

end DPCharacterization

section FinWordInput

/-- A word over a finite non-empty alphabet `Fin k` (`k ≥ 1`). -/
abbrev FinWord := Σ k : ℕ+, List (Fin k.1)

/-- Standard word-RAM input encoding for `⟨k, u⟩ : FinWord`: `[k, u[0], …, u[n-1]]`.
Under `Data.init`, cell `0` holds `n + 1`, cell `1` holds `k`, and cell `2 + i` holds `u[i]`. -/
def encodeFinWord (_ : ℕ) (inst : FinWord) : List ℕ :=
  inst.1.1 :: inst.2.map Fin.val

theorem encodeFinWord_eq (w : ℕ) (inst : FinWord) :
    encodeFinWord w inst = inst.1.1 :: inst.2.map Fin.val := by rfl

/-- Input size parameter `|A| + |u| + 1` for logarithmic word-size thresholds. -/
def finWordSize (inst : FinWord) : ℕ :=
  inst.1.1 + inst.2.length + 1

theorem finWordSize_eq (inst : FinWord) :
    finWordSize inst = inst.1.1 + inst.2.length + 1 := by rfl

/-- Word-RAM target function: piecewise complexity `h(u)` of a `FinWord`. -/
noncomputable def finWordPiecewiseComplexity (inst : FinWord) : ℕ :=
  piecewiseComplexity inst.2

theorem finWordPiecewiseComplexity_eq (inst : FinWord) :
    finWordPiecewiseComplexity inst = piecewiseComplexity inst.2 := by rfl

end FinWordInput

namespace HTable

private abbrev rZero : Fin 18 := 0
private abbrev rOne : Fin 18 := 1
private abbrev rTwo : Fin 18 := 2
private abbrev rK : Fin 18 := 3
private abbrev rN : Fin 18 := 4
private abbrev rRBase : Fin 18 := 5
private abbrev rLBase : Fin 18 := 6
private abbrev rI : Fin 18 := 7
private abbrev rA : Fin 18 := 8
private abbrev rRowPtr : Fin 18 := 9
private abbrev rNextPtr : Fin 18 := 10
private abbrev rB : Fin 18 := 11
private abbrev rVal1 : Fin 18 := 12
private abbrev rVal2 : Fin 18 := 13
private abbrev rAddr : Fin 18 := 14
/-- Output register holding the computed piecewise complexity `h(u)`. -/
abbrev rAns : Fin 18 := 15
private abbrev rStep : Fin 18 := 16
private abbrev rLimit : Fin 18 := 17

/-- Zero `k` consecutive cells starting at `rRowPtr`. -/
def zeroRowCode : Code .standard 18 :=
  ram[
    rA ← #0;
    while rA < rK do [
      rAddr ← rRowPtr + rA;
      *rAddr ← rZero;
      rA ← rA + rOne
    ]
  ]

/-- Single `(R4)` update step for one letter `a` in row `rNextPtr` from row `rRowPtr`. -/
def rInnerBody : Code .standard 18 :=
  ram[
    rAddr ← rNextPtr + rA;
    if rA = rB then [
      *rAddr ← rVal1
    ] else [
      rVal2 ← rRowPtr + rA;
      rVal2 ← *rVal2;
      if rVal1 < rVal2 then [
        *rAddr ← rVal1
      ] else [
        *rAddr ← rVal2
      ]
    ];
    rA ← rA + rOne
  ]

/-- Advance the `r`-table from prefix length `i` (`rRowPtr`) to `i + 1` (`rNextPtr`). -/
def rOuterBody : Code .standard 18 :=
  ram[
    rAddr ← rTwo + rI;
    rB ← *rAddr;
    rAddr ← rRowPtr + rB;
    rVal1 ← *rAddr;
    rVal1 ← rVal1 + rOne;
    rA ← #0;
    while rA < rK do [ ⟪rInnerBody⟫ ];
    rRowPtr ← rRowPtr + rK;
    rNextPtr ← rNextPtr + rK;
    rI ← rI + rOne
  ]

/-- Scan `a = 0 .. k - 1` at row `rRowPtr` and current `ℓ`-column `rLBase`, updating `rAns`. -/
def maxScanBody : Code .standard 18 :=
  ram[
    rAddr ← rRowPtr + rA;
    rVal1 ← *rAddr;
    rAddr ← rLBase + rA;
    rVal2 ← *rAddr;
    rVal1 ← rVal1 + rVal2;
    rVal1 ← rVal1 + rOne;
    if rAns < rVal1 then [
      rAns ← rVal1
    ] else [
      rAns ← rAns
    ];
    rA ← rA + rOne
  ]

/-- Update `ℓ`-column at `rLBase` in-place via `(L4)` for letter `rB` with saved `rVal1 = ℓ(b)+1`.
-/
def lUpdateBody : Code .standard 18 :=
  ram[
    rAddr ← rLBase + rA;
    if rA = rB then [
      *rAddr ← rVal1
    ] else [
      rVal2 ← *rAddr;
      if rVal1 < rVal2 then [
        *rAddr ← rVal1
      ] else [
        *rAddr ← rVal2
      ]
    ];
    rA ← rA + rOne
  ]

/-- One iteration of the backward scan (`step = 0 .. n`, `i = n - step`):
update `rAns` over `a ∈ Fin k`, then if `0 < i`, step `i ← i - 1` and update `ℓ` via `(L4)`. -/
def backwardBody : Code .standard 18 :=
  ram[
    rA ← #0;
    while rA < rK do [ ⟪maxScanBody⟫ ];
    if rZero < rI then [
      rI ← rI - rOne;
      rRowPtr ← rRowPtr - rK;
      rAddr ← rTwo + rI;
      rB ← *rAddr;
      rAddr ← rLBase + rB;
      rVal1 ← *rAddr;
      rVal1 ← rVal1 + rOne;
      rA ← #0;
      while rA < rK do [ ⟪lUpdateBody⟫ ]
    ] else [
      rAddr ← rZero
    ];
    rStep ← rStep + rOne
  ]

/-- Complete structured word-RAM program computing `h(u)` in `O(|A| · (|u| + 1))` instructions. -/
def code : Code .standard 18 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rLimit ← *rZero;
    rK ← *rOne;
    rN ← rLimit - rOne;
    rRBase ← rLimit + rOne;
    rAddr ← rLimit * rK;
    rLBase ← rRBase + rAddr;
    rRowPtr ← rRBase;
    ⟪zeroRowCode⟫;
    rI ← #0;
    rRowPtr ← rRBase;
    rNextPtr ← rRBase + rK;
    while rI < rN do [ ⟪rOuterBody⟫ ];
    rRowPtr ← rLBase;
    ⟪zeroRowCode⟫;
    rRowPtr ← rLBase - rK;
    rI ← rN;
    rAns ← #1;
    rStep ← #0;
    while rStep < rLimit do [ ⟪backwardBody⟫ ]
  ]

/-- Flat assembled word-RAM program halting with `h(u)` in register `rAns`. -/
def program : Program .standard 18 :=
  code.program rAns

/-- Memory predicate: input cells `0 .. n + 1` hold `[n + 1, k, u[0], …, u[n-1]]`. -/
private def HoldsInput (k : ℕ+) (u : List (Fin k.1)) (mem : ℕ → ℕ) : Prop :=
  mem 0 = u.length + 1 ∧ mem 1 = k.1 ∧
    ∀ j (hj : j < u.length), mem (2 + j) = (u[j]'hj).val

/-- Memory predicate: rows `0 .. m` of the `r`-table hold `r(u.take i, a)`. -/
private def HoldsRTows (k : ℕ+) (u : List (Fin k.1)) (rBase m : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i ≤ m, ∀ (a : Fin k.1), mem (rBase + i * k.1 + a.1) = rightDistLetter (u.take i) a

/-- Memory predicate: the `ℓ`-column at `lBase` holds `ℓ(a, u.drop i)`. -/
private def HoldsLCol (k : ℕ+) (u : List (Fin k.1)) (lBase i : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (a : Fin k.1), mem (lBase + a.1) = leftDistLetter a (u.drop i)

/-- Maximum of `r(u.take j, a) + ℓ(a, u.drop j) + 1` over `j ∈ {i, …, n}` and `a : Fin k`. -/
private noncomputable def suffixMaxH {k : ℕ+} (u : List (Fin k.1)) (i : ℕ) : ℕ :=
  Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩
    fun j : Fin (u.length + 1) ↦
      if i ≤ j.1 then
        Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
          rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1
      else 1

private theorem suffixMaxH_zero {k : ℕ+} (u : List (Fin k.1)) :
    suffixMaxH u 0 = piecewiseComplexity u := by
  have : Nonempty (Fin k.1) := ⟨⟨0, k.2⟩⟩
  rw [suffixMaxH, piecewiseComplexity_eq_sup_take_drop]
  simp

private theorem suffixMaxH_row_step {k : ℕ+} (u : List (Fin k.1)) (i : ℕ) (hi : i ≤ u.length) :
    let rowMax := Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
      rightDistLetter (u.take i) a + leftDistLetter a (u.drop i) + 1
    max (suffixMaxH u (i + 1)) rowMax = suffixMaxH u i := by
  dsimp only
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [suffixMaxH, suffixMaxH]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hj := Finset.le_sup' (f := fun j : Fin (u.length + 1) ↦
        if i ≤ j.1 then
          Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
            rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1
        else 1) (Finset.mem_univ j)
      by_cases h1 : i + 1 ≤ j.1
      · have h2 : i ≤ j.1 := by omega
        simpa [h1, h2] using hj
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i ≤ j.1
        · simp only [h2, ↓reduceIte] at hj
          have hge1 : 1 ≤ Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
              rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1 := by
            have h0 := Finset.le_sup' (f := fun a : Fin k.1 ↦
              rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1)
              (Finset.mem_univ ⟨0, k.2⟩)
            omega
          exact hge1.trans hj
        · simpa [h2] using hj
    · rw [suffixMaxH]
      have hi_lt : i < u.length + 1 := Nat.lt_succ_of_le hi
      have hj := Finset.le_sup' (f := fun j : Fin (u.length + 1) ↦
        if i ≤ j.1 then
          Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
            rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1
        else 1) (Finset.mem_univ ⟨i, hi_lt⟩)
      simpa using hj
  · rw [suffixMaxH]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    by_cases hij : i ≤ j.1
    · simp only [hij, ↓reduceIte]
      by_cases heq : j.1 = i
      · simp only [heq]
        exact le_max_right _ _
      · have hgt : i + 1 ≤ j.1 := by omega
        have hj := Finset.le_sup' (f := fun j : Fin (u.length + 1) ↦
          if i + 1 ≤ j.1 then
            Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
              rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1
          else 1) (Finset.mem_univ j)
        simp only [hgt, ↓reduceIte] at hj
        exact hj.trans (le_max_left _ _)
    · simp only [hij, ↓reduceIte]
      have h0 := Finset.le_sup' (f := fun a : Fin k.1 ↦
        rightDistLetter (u.take i) a + leftDistLetter a (u.drop i) + 1)
        (Finset.mem_univ ⟨0, k.2⟩)
      exact (show 1 ≤ _ by omega).trans (le_max_right _ _)

private theorem suffixMaxH_succ_length {k : ℕ+} (u : List (Fin k.1)) :
    suffixMaxH u (u.length + 1) = 1 := by
  rw [suffixMaxH]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hlt : ¬ (u.length + 1 ≤ j.1) := by omega
    simp [hlt]
  · have h0 := Finset.le_sup' (f := fun j : Fin (u.length + 1) ↦
      if u.length + 1 ≤ j.1 then
        Finset.univ.sup' ⟨⟨0, k.2⟩, Finset.mem_univ _⟩ fun a : Fin k.1 ↦
          rightDistLetter (u.take j.1) a + leftDistLetter a (u.drop j.1) + 1
      else 1) (Finset.mem_univ ⟨0, Nat.zero_lt_succ _⟩)
    have hne : ¬ (u.length + 1 ≤ (0 : ℕ)) := by omega
    simp only [hne, ↓reduceIte] at h0
    exact h0

/-- Execute `zeroRowCode`: zeroes `mem[base .. base + k - 1]` in `5 * k + 3` instructions. -/
private theorem exec_zeroRowCode {w base k : ℕ} (x : Data 18)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hk : x.regs rK = k)
    (hptr : x.regs rRowPtr = base) (hfit : Fits w (base + k)) :
    ∃ y, ExecWithin w zeroRowCode x y (5 * k + 3) ∧
      (∀ j < k, y.mem (base + j) = 0) ∧
      (∀ addr, ¬(base ≤ addr ∧ addr < base + k) → y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → y.regs reg = x.regs reg) := by
  unfold zeroRowCode
  wram_exec
  let P (a : ℕ) (s : Data 18) : Prop :=
    (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → s.regs reg = x.regs reg) ∧
    (∀ j < a, s.mem (base + j) = 0) ∧
    (∀ addr, ¬(base ≤ addr ∧ addr < base + a) → s.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_count (index := rA) (limit := rK) (N := k) (T := 3) P
    (fun s hs ↦ (hs.1 rK (by decide) (by decide)).trans hk) ?_ (by wram_simp; exact Nat.zero_le _)
    ?_) ?_
  · intro s hs hlt
    have hs0 : s.regs rZero = 0 := (hs.1 rZero (by decide) (by decide)).trans h0
    have hs1 : s.regs rOne = 1 := (hs.1 rOne (by decide) (by decide)).trans h1
    have hsp : s.regs rRowPtr = base := (hs.1 rRowPtr (by decide) (by decide)).trans hptr
    have hfa : Fits w (base + s.regs rA) := hfit.of_le (by omega)
    have hfa1 : Fits w (s.regs rA + 1) := hfit.of_le (by omega)
    wram_exec [hs0, hs1, hsp]
    dsimp only [P]
    obtain ⟨hm1, hm2⟩ := prefix_write_step (e := fun _ ↦ 0) hs.2.1 hs.2.2 rfl
    refine ⟨⟨fun reg h1' h2' ↦ by wram_simp [h1', h2', hs.1 reg h1' h2'], hm1, hm2⟩, by wram_simp⟩
  · dsimp only [P]
    refine ⟨fun reg h1' _ ↦ by wram_simp [h1'], fun _ h ↦ by wram_simp at h, fun _ _ ↦ rfl⟩
  · rintro y ⟨⟨hreg, hm1, hm2⟩, _⟩
    exact ⟨by wram_simp; omega, hm1, hm2, hreg⟩

/-- Execute `rOuterBody` once for position `i < u.length`: computes row `i + 1` of the `r`-table
from row `i` in `12 * k + 14` instructions. -/
private theorem exec_rOuterBody {w : ℕ} {k : ℕ+} {u : List (Fin k.1)} {rBase i : ℕ}
    (x : Data 18) (hi : i < u.length)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2) (hk : x.regs rK = k.1)
    (hI : x.regs rI = i) (hrow : x.regs rRowPtr = rBase + i * k.1)
    (hnext : x.regs rNextPtr = rBase + (i + 1) * k.1)
    (hbr : u.length + 2 ≤ rBase)
    (hin : HoldsInput k u x.mem)
    (hrows : HoldsRTows k u rBase i x.mem)
    (hfit : Fits w (rBase + (u.length + 1) * k.1 + k.1)) :
    ∃ y, ExecWithin w rOuterBody x y (12 * k.1 + 14) ∧
      (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → reg ≠ rB → reg ≠ rVal1 → reg ≠ rVal2 →
        reg ≠ rRowPtr → reg ≠ rNextPtr → reg ≠ rI → y.regs reg = x.regs reg) ∧
      y.regs rI = i + 1 ∧
      y.regs rRowPtr = rBase + (i + 1) * k.1 ∧
      y.regs rNextPtr = rBase + (i + 2) * k.1 ∧
      HoldsInput k u y.mem ∧
      HoldsRTows k u rBase (i + 1) y.mem ∧
      (∀ addr, ¬(rBase + (i + 1) * k.1 ≤ addr ∧ addr < rBase + (i + 2) * k.1) →
        y.mem addr = x.mem addr) := by
  have h1_le_k : 1 ≤ k.1 := k.2
  have hb_val : x.mem (2 + i) = (u[i]'hi).val := hin.2.2 i hi
  have hrb_val : x.mem (rBase + i * k.1 + (u[i]'hi).val) =
      rightDistLetter (u.take i) (u[i]'hi) := hrows i le_rfl (u[i]'hi)
  have hrb_le : rightDistLetter (u.take i) (u[i]'hi) ≤ u.length := by
    calc rightDistLetter (u.take i) (u[i]'hi) ≤ (u.take i).length :=
          rightDistLetter_le_length _ _
      _ ≤ u.length := by simp
  have hf_in : Fits w (2 + i) := hfit.of_le (by omega)
  have hf_rb_addr : Fits w (rBase + i * k.1 + (u[i]'hi).val) :=
    hfit.of_le (by
      have h1' : (i + 1) * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
      have h2' : i * k.1 + (u[i]'hi).val < (i + 1) * k.1 := by
        rw [Nat.add_mul, Nat.one_mul]; have := (u[i]'hi).2; omega
      omega)
  have hf_rb1 : Fits w (rightDistLetter (u.take i) (u[i]'hi) + 1) :=
    hfit.of_le (by nlinarith)
  unfold rOuterBody
  wram_exec [h1, h2, hI, hrow, hb_val, hrb_val]
  let rowBase := rBase + i * k.1
  let nextBase := rBase + (i + 1) * k.1
  let bFin : Fin k.1 := u[i]'hi
  let rb1 : ℕ := rightDistLetter (u.take i) bFin + 1
  have htake_succ : u.take (i + 1) = u.take i ++ [bFin] := by
    rw [List.take_add_one]; simp [hi, bFin]
  let P (a : ℕ) (s : Data 18) : Prop :=
    (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → reg ≠ rB → reg ≠ rVal1 → reg ≠ rVal2 →
      s.regs reg = x.regs reg) ∧
    s.regs rB = bFin.1 ∧ s.regs rVal1 = rb1 ∧
    (∀ j (hj : j < a), ∀ (hj' : j < k.1),
      s.mem (nextBase + j) = rightDistLetter (u.take (i + 1)) ⟨j, hj'⟩) ∧
    (∀ addr, ¬(nextBase ≤ addr ∧ addr < nextBase + a) → s.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_count (index := rA) (limit := rK) (N := k.1) (T := 10) P
    (fun s hs ↦ (hs.1 rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk)
    ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro s hs hlt
    obtain ⟨hreg, hsb, hsv1, hwr, hout⟩ := hs
    have hs1 : s.regs rOne = 1 :=
      (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
    have hsrow : s.regs rRowPtr = rowBase :=
      (hreg rRowPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow
    have hsnext : s.regs rNextPtr = nextBase :=
      (hreg rNextPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnext
    have hmul_le : (i + 1) * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
    have hf_na : Fits w (nextBase + s.regs rA) := hfit.of_le (by dsimp only [nextBase]; omega)
    have hf_ra : Fits w (rowBase + s.regs rA) := hfit.of_le (by
      dsimp only [rowBase]; rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega)
    have hf_a1 : Fits w (s.regs rA + 1) := hfit.of_le (by omega)
    have ha_old : s.mem (rowBase + s.regs rA) =
        rightDistLetter (u.take i) ⟨s.regs rA, hlt⟩ := by
      have hne :
          ¬(nextBase ≤ rowBase + s.regs rA ∧ rowBase + s.regs rA < nextBase + s.regs rA) := by
        dsimp only [rowBase, nextBase]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hout _ hne]
      exact hrows i le_rfl ⟨s.regs rA, hlt⟩
    unfold rInnerBody
    by_cases hab : s.regs rA = bFin.1
    · wram_exec [hs1, hsrow, hsnext, hsb, hsv1, hab]
      dsimp only [P]
      refine ⟨⟨fun reg h1' h2' h3' h4' h5' ↦ by
        wram_simp [h1', h2', h3', h4', h5', hreg reg h1' h2' h3' h4' h5'],
        by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_⟩, by wram_simp [hab]⟩
      · intro j hj hj'
        by_cases hja : j = s.regs rA
        · subst hja
          wram_simp [hab]
          rw [htake_succ, rightDistLetter_concat_self]
        · wram_simp [hab]
          exact hwr j (by omega) hj'
      · intro addr hna
        wram_simp [hab]
        exact hout addr (by omega)
    · wram_exec [hs1, hsrow, hsnext, hsb, hsv1, ha_old]
      · dsimp only [P]
        refine ⟨⟨fun reg h1' h2' h3' h4' h5' ↦ by
          wram_simp [h1', h2', h3', h4', h5', hreg reg h1' h2' h3' h4' h5'],
          by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_⟩, by wram_simp⟩
        · intro j hj hj'
          by_cases hja : j = s.regs rA
          · subst hja
            wram_simp
            rw [htake_succ]
            have hne_fin : (⟨s.regs rA, hj'⟩ : Fin k.1) ≠ bFin := fun h ↦ hab (congrArg Fin.val h)
            rw [rightDistLetter_concat_of_ne _ hne_fin]
            dsimp only [rb1] at *
            omega
          · wram_simp
            exact hwr j (by omega) hj'
        · intro addr hna
          wram_simp
          exact hout addr (by omega)
      · dsimp only [P]
        refine ⟨⟨fun reg h1' h2' h3' h4' h5' ↦ by
          wram_simp [h1', h2', h3', h4', h5', hreg reg h1' h2' h3' h4' h5'],
          by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_⟩, by wram_simp⟩
        · intro j hj hj'
          by_cases hja : j = s.regs rA
          · subst hja
            wram_simp
            rw [htake_succ]
            have hne_fin : (⟨s.regs rA, hj'⟩ : Fin k.1) ≠ bFin := fun h ↦ hab (congrArg Fin.val h)
            rw [rightDistLetter_concat_of_ne _ hne_fin]
            dsimp only [rb1] at *
            omega
          · wram_simp
            exact hwr j (by omega) hj'
        · intro addr hna
          wram_simp
          exact hout addr (by omega)
  · dsimp only [P]
    refine ⟨fun reg h1' h2' h3' h4' h5' ↦ by wram_simp [h1', h2', h3', h4', h5'],
      by wram_simp; rfl, by wram_simp; rfl, fun _ h _ ↦ by wram_simp at h, fun _ _ ↦ rfl⟩
  · rintro y ⟨⟨hreg, _, _, hwr, hout⟩, _⟩
    have hy1 : y.regs rOne = 1 :=
      (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
    have hyk : y.regs rK = k.1 :=
      (hreg rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk
    have hyI : y.regs rI = i :=
      (hreg rI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI
    have hyrow : y.regs rRowPtr = rowBase :=
      (hreg rRowPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow
    have hynext : y.regs rNextPtr = nextBase :=
      (hreg rNextPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hnext
    have hmul_le : (i + 1) * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
    have hf_row' : Fits w (rowBase + k.1) := hfit.of_le (by
      dsimp only [rowBase]; rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega)
    have hf_next' : Fits w (nextBase + k.1) := hfit.of_le (by dsimp only [nextBase]; omega)
    have hf_i1 : Fits w (i + 1) := hfit.of_le (by nlinarith)
    wram_exec [hy1, hyk, hyI, hyrow, hynext]
    have hnext_eq : rBase + (i + 1) * k.1 + k.1 = rBase + (i + 2) * k.1 := by
      have : (i + 2) * k.1 = (i + 1) * k.1 + k.1 := by
        rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    have hrow_eq : rBase + i * k.1 + k.1 = rBase + (i + 1) * k.1 := by
      have : (i + 1) * k.1 = i * k.1 + k.1 := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hout' : ∀ addr, ¬(rBase + (i + 1) * k.1 ≤ addr ∧ addr < rBase + (i + 2) * k.1) →
        y.mem addr = x.mem addr := fun addr hna ↦ hout addr (by dsimp only [nextBase]; omega)
    refine ⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' ↦ by
        wram_simp [h1', h2', h3', h4', h5', h6', h7', h8', hreg reg h1' h2' h3' h4' h5'],
      by wram_simp, by wram_simp [rowBase, hrow_eq], by wram_simp [nextBase, hnext_eq],
      ⟨by wram_simp [hout' 0 (by omega), hin.1],
       by wram_simp [hout' 1 (by omega), hin.2.1],
       fun j hj ↦ by wram_simp [hout' (2 + j) (by omega), hin.2.2 j hj]⟩,
      ?_, fun addr hna ↦ by wram_simp [hout' addr hna]⟩
    intro r hr a
    wram_simp
    by_cases hri : r = i + 1
    · subst hri
      exact hwr a.1 a.2 a.2
    · have hne : ¬(rBase + (i + 1) * k.1 ≤ rBase + r * k.1 + a.1 ∧
          rBase + r * k.1 + a.1 < rBase + (i + 2) * k.1) := by
        have h1' : r * k.1 + a.1 < (r + 1) * k.1 := by
          rw [Nat.add_mul, Nat.one_mul]; have := a.2; omega
        have h2' : (r + 1) * k.1 ≤ (i + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
        omega
      rw [hout' _ hne]
      exact hrows r (by omega) a

/-- Execute `backwardBody` once at `step ≤ u.length` (`i = u.length - step`):
updates `rAns` to `suffixMaxH u i` and (when `i > 0`) updates `rLBase` to `HoldsLCol` for `i - 1`,
in `22 * k + 20` instructions. -/
private theorem exec_backwardBody {w : ℕ} {k : ℕ+} {u : List (Fin k.1)} {rBase lBase step : ℕ}
    (x : Data 18) (hstep : step ≤ u.length)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (hk : x.regs rK = k.1) (hlb : x.regs rLBase = lBase)
    (hstep_reg : x.regs rStep = step)
    (hI : x.regs rI = u.length - step)
    (hrow : x.regs rRowPtr = rBase + (u.length - step) * k.1)
    (hans : x.regs rAns = suffixMaxH u (u.length - step + 1))
    (hbr : u.length + 2 ≤ rBase)
    (hl_eq : lBase = rBase + (u.length + 1) * k.1)
    (hin : HoldsInput k u x.mem)
    (hrows : HoldsRTows k u rBase u.length x.mem)
    (hlcol : HoldsLCol k u lBase (u.length - step) x.mem)
    (hfit : Fits w (lBase + k.1)) :
    ∃ y, ExecWithin w backwardBody x y (22 * k.1 + 20) ∧
      (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → reg ≠ rB → reg ≠ rVal1 → reg ≠ rVal2 →
        reg ≠ rRowPtr → reg ≠ rI → reg ≠ rAns → reg ≠ rStep → y.regs reg = x.regs reg) ∧
      y.regs rStep = step + 1 ∧
      y.regs rI = u.length - (step + 1) ∧
      y.regs rRowPtr = rBase + (u.length - (step + 1)) * k.1 ∧
      y.regs rAns = suffixMaxH u (u.length - step) ∧
      HoldsInput k u y.mem ∧
      HoldsRTows k u rBase u.length y.mem ∧
      HoldsLCol k u lBase (u.length - (step + 1)) y.mem := by
  set i := u.length - step
  have hi_le : i ≤ u.length := Nat.sub_le _ _
  have h1_le_k : 1 ≤ k.1 := k.2
  -- Phase 1: scan `a = 0 .. k - 1` updating `rAns`
  unfold backwardBody
  wram_exec
  let rowF (a : Fin k.1) : ℕ :=
    rightDistLetter (u.take i) a + leftDistLetter a (u.drop i) + 1
  let P1 (a : ℕ) (s : Data 18) : Prop :=
    (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → reg ≠ rVal1 → reg ≠ rVal2 → reg ≠ rAns →
      s.regs reg = x.regs reg) ∧
    s.mem = x.mem ∧
    suffixMaxH u (i + 1) ≤ s.regs rAns ∧
    (∀ j (hj : j < a), ∀ (hj' : j < k.1), rowF ⟨j, hj'⟩ ≤ s.regs rAns) ∧
    s.regs rAns ≤ suffixMaxH u i
  have hmax_le_n1 : ∀ a : Fin k.1, rowF a ≤ u.length + 1 := by
    intro a
    have hr := rightDistLetter_le_length (u.take i) a
    have hl := leftDistLetter_le_length a (u.drop i)
    simp only [List.length_take, List.length_drop] at hr hl
    dsimp only [rowF]; omega
  refine WP.of_spec (ExecWithin.loop_count (index := rA) (limit := rK) (N := k.1) (T := 10) P1
    (fun s hs ↦ (hs.1 rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk)
    ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro s hs hlt
    obtain ⟨hreg, hsmem, hge0, hge_j, hle_all⟩ := hs
    have hs1 : s.regs rOne = 1 :=
      (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
    have hsrow : s.regs rRowPtr = rBase + i * k.1 :=
      (hreg rRowPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow
    have hslb : s.regs rLBase = lBase :=
      (hreg rLBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlb
    have hf_ra : Fits w (rBase + i * k.1 + s.regs rA) := hfit.of_le (by
      have h1' : i * k.1 + s.regs rA < (i + 1) * k.1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2' : (i + 1) * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
      omega)
    have hf_la : Fits w (lBase + s.regs rA) := hfit.of_le (by omega)
    have hr_val : s.mem (rBase + i * k.1 + s.regs rA) =
        rightDistLetter (u.take i) ⟨s.regs rA, hlt⟩ := by
      rw [hsmem]; exact hrows i hi_le ⟨s.regs rA, hlt⟩
    have hl_val : s.mem (lBase + s.regs rA) = leftDistLetter ⟨s.regs rA, hlt⟩ (u.drop i) := by
      rw [hsmem]; exact hlcol ⟨s.regs rA, hlt⟩
    have hsum_le : rightDistLetter (u.take i) ⟨s.regs rA, hlt⟩ +
        leftDistLetter ⟨s.regs rA, hlt⟩ (u.drop i) + 1 ≤ u.length + 1 :=
      hmax_le_n1 ⟨s.regs rA, hlt⟩
    have hf_s1 : Fits w (rightDistLetter (u.take i) ⟨s.regs rA, hlt⟩ +
        leftDistLetter ⟨s.regs rA, hlt⟩ (u.drop i)) := hfit.of_le (by omega)
    have hf_s2 : Fits w (rightDistLetter (u.take i) ⟨s.regs rA, hlt⟩ +
        leftDistLetter ⟨s.regs rA, hlt⟩ (u.drop i) + 1) := hfit.of_le (by omega)
    have hf_a1 : Fits w (s.regs rA + 1) := hfit.of_le (by omega)
    have hrow_le_suf : rowF ⟨s.regs rA, hlt⟩ ≤ suffixMaxH u i := by
      have h1' := Finset.le_sup' (f := rowF) (Finset.mem_univ ⟨s.regs rA, hlt⟩)
      rw [← suffixMaxH_row_step u i hi_le]
      exact h1'.trans (le_max_right _ _)
    unfold maxScanBody
    wram_exec [hs1, hsrow, hslb, hr_val, hl_val]
    · dsimp only [P1]
      refine ⟨⟨fun reg h1' h2' h3' h4' h5' ↦ by
        wram_simp [h1', h2', h3', h4', h5', hreg reg h1' h2' h3' h4' h5'],
        by wram_simp [hsmem], by wram_simp; omega, ?_, by wram_simp; exact hrow_le_suf⟩,
        by wram_simp⟩
      intro j hj hj'
      by_cases hja : j = s.regs rA
      · subst hja; wram_simp; exact le_rfl
      · have := hge_j j (by omega) hj'; wram_simp; omega
    · dsimp only [P1]
      refine ⟨⟨fun reg h1' h2' h3' h4' h5' ↦ by
        wram_simp [h1', h2', h3', h4', h5', hreg reg h1' h2' h3' h4' h5'],
        by wram_simp [hsmem], by wram_simp; omega, ?_, by wram_simp; exact hle_all⟩,
        by wram_simp⟩
      intro j hj hj'
      by_cases hja : j = s.regs rA
      · subst hja; wram_simp; dsimp only [rowF]; omega
      · have := hge_j j (by omega) hj'; wram_simp; exact this
  · dsimp only [P1]
    have hle0 : suffixMaxH u (i + 1) ≤ suffixMaxH u i := by
      rw [← suffixMaxH_row_step u i hi_le]; exact le_max_left _ _
    refine ⟨fun reg h1' _ _ _ _ ↦ by wram_simp [h1'], rfl, by wram_simp [hans]; exact le_rfl,
      fun _ h _ ↦ by wram_simp at h, by wram_simp [hans, hle0]⟩
  · rintro y1 ⟨⟨hreg1, hm1, hge0, hge_j, hle_all⟩, _⟩
    have hy1_ans : y1.regs rAns = suffixMaxH u i := by
      apply le_antisymm hle_all
      rw [← suffixMaxH_row_step u i hi_le]
      exact max_le hge0 (Finset.sup'_le _ _ fun a _ ↦ hge_j a.1 a.2 a.2)
    have hy0 : y1.regs rZero = 0 :=
      (hreg1 rZero (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
    have hy1 : y1.regs rOne = 1 :=
      (hreg1 rOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
    have hy2 : y1.regs rTwo = 2 :=
      (hreg1 rTwo (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2
    have hyk : y1.regs rK = k.1 :=
      (hreg1 rK (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk
    have hylb : y1.regs rLBase = lBase :=
      (hreg1 rLBase (by decide) (by decide) (by decide) (by decide) (by decide)).trans hlb
    have hyI : y1.regs rI = i :=
      (hreg1 rI (by decide) (by decide) (by decide) (by decide) (by decide)).trans hI
    have hyrow : y1.regs rRowPtr = rBase + i * k.1 :=
      (hreg1 rRowPtr (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrow
    have hystep : y1.regs rStep = step :=
      (hreg1 rStep (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstep_reg
    have hf_step1 : Fits w (step + 1) := hfit.of_le (by omega)
    by_cases hi0 : 0 < i
    · have him1_lt : i - 1 < u.length := by omega
      have hstep1_eq : u.length - (step + 1) = i - 1 := by omega
      have hdrop_cons : u.drop (i - 1) = u[i - 1]'him1_lt :: u.drop i := by
        have h1' : i - 1 + 1 = i := by omega
        rw [List.drop_eq_getElem_cons him1_lt, h1']
      let bFin : Fin k.1 := u[i - 1]'him1_lt
      let lb1 : ℕ := leftDistLetter bFin (u.drop i) + 1
      have hrow_sub : k.1 ≤ rBase + i * k.1 := by
        have : 1 * k.1 ≤ i * k.1 := Nat.mul_le_mul_right k.1 hi0
        omega
      have hrow_sub_eq : rBase + i * k.1 - k.1 = rBase + (i - 1) * k.1 := by
        have : i * k.1 = (i - 1) * k.1 + k.1 := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        omega
      have hb_val : y1.mem (2 + (i - 1)) = bFin.val := by rw [hm1]; exact hin.2.2 (i - 1) him1_lt
      have hlb_val : y1.mem (lBase + bFin.val) = leftDistLetter bFin (u.drop i) := by
        rw [hm1]; exact hlcol bFin
      have hlb1_le : lb1 ≤ u.length + 1 := by
        have := leftDistLetter_le_length bFin (u.drop i)
        simp only [List.length_drop] at this
        dsimp only [lb1]; omega
      have hf_in : Fits w (2 + (i - 1)) := hfit.of_le (by omega)
      have hf_la : Fits w (lBase + bFin.val) := hfit.of_le (by have := bFin.2; omega)
      have hf_lb1 : Fits w lb1 := hfit.of_le (by omega)
      have hf_row_sub : Fits w (rBase + i * k.1 - k.1) := hfit.of_le (by
        have : i * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
        omega)
      wram_exec [hy0, hy1, hy2, hyk, hylb, hyI, hyrow, hb_val, hlb_val]
      let P2 (a : ℕ) (s : Data 18) : Prop :=
        (∀ reg : Fin 18, reg ≠ rA → reg ≠ rAddr → reg ≠ rB → reg ≠ rVal1 → reg ≠ rVal2 →
          reg ≠ rRowPtr → reg ≠ rI → reg ≠ rAns → s.regs reg = x.regs reg) ∧
        s.regs rI = i - 1 ∧ s.regs rRowPtr = rBase + (i - 1) * k.1 ∧
        s.regs rAns = suffixMaxH u i ∧ s.regs rB = bFin.1 ∧ s.regs rVal1 = lb1 ∧
        (∀ j (hj : j < a), ∀ (hj' : j < k.1),
          s.mem (lBase + j) = leftDistLetter ⟨j, hj'⟩ (u.drop (i - 1))) ∧
        (∀ j (hj : a ≤ j), ∀ (hj' : j < k.1),
          s.mem (lBase + j) = leftDistLetter ⟨j, hj'⟩ (u.drop i)) ∧
        (∀ addr, ¬(lBase ≤ addr ∧ addr < lBase + k.1) → s.mem addr = x.mem addr)
      refine WP.of_spec (ExecWithin.loop_count (index := rA) (limit := rK) (N := k.1) (T := 8) P2
        (fun s hs ↦ (hs.1 rK (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide)).trans hk)
        ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
      · intro s hs hlt
        obtain ⟨hreg, hsI, hsrow, hsans, hsb, hsv1, hdone, htodo, hout⟩ := hs
        have hs1 : s.regs rOne = 1 :=
          (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans h1
        have hslb : s.regs rLBase = lBase :=
          (hreg rLBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hlb
        have hf_addr : Fits w (lBase + s.regs rA) := hfit.of_le (by omega)
        have hf_a1 : Fits w (s.regs rA + 1) := hfit.of_le (by omega)
        have hold_val : s.mem (lBase + s.regs rA) =
            leftDistLetter ⟨s.regs rA, hlt⟩ (u.drop i) := htodo (s.regs rA) le_rfl hlt
        unfold lUpdateBody
        by_cases hab : s.regs rA = bFin.1
        · wram_exec [hs1, hslb, hsb, hsv1, hab]
          dsimp only [P2]
          refine ⟨⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' ↦ by
            wram_simp [h1', h2', h3', h4', h5', h6', h7', h8',
              hreg reg h1' h2' h3' h4' h5' h6' h7' h8'],
            by wram_simp [hsI], by wram_simp [hsrow], by wram_simp [hsans],
            by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_, ?_⟩, by wram_simp [hab]⟩
          · intro j hj hj'
            by_cases hja : j = s.regs rA
            · subst hja
              wram_simp [hab]
              rw [hdrop_cons, leftDistLetter_cons_self]
            · wram_simp [hab]
              exact hdone j (by omega) hj'
          · intro j hj hj'
            wram_simp [hab]
            exact htodo j (by omega) hj'
          · intro addr hna
            wram_simp [hab]
            exact hout addr hna
        · wram_exec [hs1, hslb, hsb, hsv1, hold_val]
          · dsimp only [P2]
            refine ⟨⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' ↦ by
              wram_simp [h1', h2', h3', h4', h5', h6', h7', h8',
                hreg reg h1' h2' h3' h4' h5' h6' h7' h8'],
              by wram_simp [hsI], by wram_simp [hsrow], by wram_simp [hsans],
              by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_, ?_⟩, by wram_simp⟩
            · intro j hj hj'
              by_cases hja : j = s.regs rA
              · subst hja
                wram_simp
                rw [hdrop_cons]
                have hne_fin : (⟨s.regs rA, hj'⟩ : Fin k.1) ≠ bFin :=
                  fun h ↦ hab (congrArg Fin.val h)
                rw [leftDistLetter_cons_of_ne hne_fin]
                dsimp only [lb1] at *
                omega
              · wram_simp
                exact hdone j (by omega) hj'
            · intro j hj hj'
              wram_simp
              exact htodo j (by omega) hj'
            · intro addr hna
              wram_simp
              exact hout addr hna
          · dsimp only [P2]
            refine ⟨⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' ↦ by
              wram_simp [h1', h2', h3', h4', h5', h6', h7', h8',
                hreg reg h1' h2' h3' h4' h5' h6' h7' h8'],
              by wram_simp [hsI], by wram_simp [hsrow], by wram_simp [hsans],
              by wram_simp [hsb], by wram_simp [hsv1], ?_, ?_, ?_⟩, by wram_simp⟩
            · intro j hj hj'
              by_cases hja : j = s.regs rA
              · subst hja
                wram_simp
                rw [hdrop_cons]
                have hne_fin : (⟨s.regs rA, hj'⟩ : Fin k.1) ≠ bFin :=
                  fun h ↦ hab (congrArg Fin.val h)
                rw [leftDistLetter_cons_of_ne hne_fin]
                dsimp only [lb1] at *
                omega
              · wram_simp
                exact hdone j (by omega) hj'
            · intro j hj hj'
              wram_simp
              exact htodo j (by omega) hj'
            · intro addr hna
              wram_simp
              exact hout addr hna
      · dsimp only [P2]
        refine ⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' ↦ by
          wram_simp [h1', h2', h3', h4', h5', h6', h7', h8',
            hreg1 reg h1' h2' h4' h5' h8'],
          by wram_simp, by wram_simp [hrow_sub_eq], by wram_simp [hy1_ans],
          by wram_simp, by wram_simp; rfl,
          fun _ h _ ↦ by wram_simp at h, fun j _ hj' ↦ by wram_simp [hm1, hlcol ⟨j, hj'⟩],
          fun _ _ ↦ by wram_simp [hm1]⟩
      · rintro y2 ⟨⟨hreg2, hy2I, hy2row, hy2ans, _, _, hdone2, _, hout2⟩, _⟩
        have hy2_1 : y2.regs rOne = 1 :=
          (hreg2 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans h1
        have hy2_step : y2.regs rStep = step :=
          (hreg2 rStep (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hstep_reg
        wram_exec [hy2_1, hy2_step]
        refine ⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' h9' ↦ by
            wram_simp [h1', h2', h3', h4', h5', h6', h7', h8', h9',
              hreg2 reg h1' h2' h3' h4' h5' h6' h7' h8'],
          by wram_simp, by wram_simp [hy2I, hstep1_eq], by wram_simp [hy2row, hstep1_eq],
          by wram_simp [hy2ans],
          ⟨by wram_simp [hout2 0 (by omega), hin.1],
           by wram_simp [hout2 1 (by omega), hin.2.1],
           fun j hj ↦ by wram_simp [hout2 (2 + j) (by omega), hin.2.2 j hj]⟩,
          ?_, fun a ↦ by wram_simp [hstep1_eq, hdone2 a.1 a.2 a.2]⟩
        intro r hr a
        wram_simp
        have hne : ¬(lBase ≤ rBase + r * k.1 + a.1 ∧ rBase + r * k.1 + a.1 < lBase + k.1) := by
          have h1' : r * k.1 + a.1 < (r + 1) * k.1 := by
            rw [Nat.add_mul, Nat.one_mul]; have := a.2; omega
          have h2' : (r + 1) * k.1 ≤ (u.length + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
          omega
        rw [hout2 _ hne]
        exact hrows r hr a
    · have hi_zero : i = 0 := by omega
      have hstep1_eq : u.length - (step + 1) = 0 := by omega
      wram_exec [hy0, hy1, hyI, hystep]
      refine ⟨fun reg h1' h2' h3' h4' h5' h6' h7' h8' h9' ↦ by
          wram_simp [h1', h2', h3', h4', h5', h6', h7', h8', h9',
            hreg1 reg h1' h2' h4' h5' h8'],
        by wram_simp, by wram_simp [hyI, hi_zero, hstep1_eq],
        by wram_simp [hyrow, hi_zero, hstep1_eq], by wram_simp [hy1_ans],
        by wram_simp [hm1]; exact hin, by wram_simp [hm1]; exact hrows,
        by wram_simp [hm1, hstep1_eq, ← hi_zero]; exact hlcol⟩

/-- Execution theorem for `HTable.code`: on `Data.init (encodeFinWord w ⟨k, u⟩)`, halts with
`piecewiseComplexity u` in `rAns` within `36 * k * (|u| + 1) + 45 * |u| + 60` instructions. -/
theorem exec {w : ℕ} (inst : FinWord)
    (hfit : Fits w ((inst.2.length + 2) * (inst.1.1 + 1) + 2)) :
    ∃ y, ExecWithin w code (.init (encodeFinWord w inst)) y
        (36 * inst.1.1 * (inst.2.length + 1) + 45 * inst.2.length + 60) ∧
      y.regs rAns = piecewiseComplexity inst.2 := by
  rcases inst with ⟨k, u⟩
  dsimp only at hfit ⊢
  let n := u.length
  let rBase := n + 2
  let lBase := rBase + (n + 1) * k.1
  have hk_pos : 1 ≤ k.1 := k.2
  have hlbase_le : lBase + k.1 ≤ (n + 2) * (k.1 + 1) := by
    dsimp only [lBase, rBase]; nlinarith
  have hfit_l : Fits w (lBase + k.1) := hfit.of_le (by dsimp only [lBase, rBase, n]; nlinarith)
  have hinit_in : HoldsInput k u (Data.init (encodeFinWord w ⟨k, u⟩) : Data 18).mem := by
    refine ⟨by simp [Data.init, encodeFinWord], by simp [Data.init, encodeFinWord], ?_⟩
    intro j hj
    simp only [Data.init, encodeFinWord, List.getD_eq_getElem?_getD,
      show 2 + j ≠ 0 by omega, ↓reduceIte, show 2 + j - 1 = j + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
  have hf_n1 : Fits w (n + 1) := hfit.of_le (by dsimp only [n]; nlinarith)
  have hf_rbase : Fits w rBase := hfit.of_le (by dsimp only [rBase, n]; nlinarith)
  have hf_prod : Fits w ((n + 1) * k.1) := hfit.of_le (by dsimp only [n]; nlinarith)
  have hf_lbase : Fits w lBase := hfit.of_le (by dsimp only [lBase, rBase, n]; nlinarith)
  have hf_rbase_k : Fits w (rBase + k.1) := hfit.of_le (by dsimp only [rBase, n]; nlinarith)
  unfold code
  wram_exec [hinit_in.1, hinit_in.2.1]
  -- Step 1: zero row 0 of `r`-table
  wram_call (exec_zeroRowCode (base := rBase) (k := k.1)) with y1 ⟨hy1_z, hy1_out, hy1_reg⟩
  have hy1_in : HoldsInput k u y1.mem := by
    refine ⟨?_, ?_, fun j hj ↦ ?_⟩
    · rw [hy1_out 0 (by omega)]; exact hinit_in.1
    · rw [hy1_out 1 (by omega)]; exact hinit_in.2.1
    · rw [hy1_out (2 + j) (by omega)]; exact hinit_in.2.2 j hj
  have hy1_r0 : HoldsRTows k u rBase 0 y1.mem := by
    intro i hi a
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [Nat.zero_mul, Nat.add_zero] using hy1_z a.1 a.2
  wram_exec [hy1_reg rK (by decide) (by decide), hy1_reg rRBase (by decide) (by decide)]
  -- Step 2: fill rows 1 .. n of `r`-table
  let PR (i : ℕ) (s : Data 18) : Prop :=
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rTwo = 2 ∧
    s.regs rK = k.1 ∧ s.regs rN = n ∧ s.regs rRBase = rBase ∧
    s.regs rLBase = lBase ∧ s.regs rLimit = n + 1 ∧
    s.regs rRowPtr = rBase + i * k.1 ∧ s.regs rNextPtr = rBase + (i + 1) * k.1 ∧
    HoldsInput k u s.mem ∧ HoldsRTows k u rBase i s.mem
  refine WP.of_spec (ExecWithin.loop_count (index := rI) (limit := rN) (N := n)
    (T := 12 * k.1 + 14) PR (fun s hs ↦ hs.2.2.2.2.1) ?_ (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro s hs hlt
    obtain ⟨h0, h1, h2, hk, hn, hrb, hlb, hlim, hrow, hnext, hin, hrows⟩ := hs
    obtain ⟨z, hz, hzreg, hzI, hzrow, hznext, hzin, hzrows, _⟩ :=
      exec_rOuterBody (w := w) (k := k) (u := u) (rBase := rBase) (i := s.regs rI) s hlt
        h1 h2 hk rfl hrow hnext le_rfl hin hrows hfit_l
    refine ⟨z, hz, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzrow, hznext, hzin, hzrows⟩, hzI⟩
    · exact (hzreg rZero (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans h0
    · exact (hzreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans h1
    · exact (hzreg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans h2
    · exact (hzreg rK (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hk
    · exact (hzreg rN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hn
    · exact (hzreg rRBase (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hrb
    · exact (hzreg rLBase (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hlb
    · exact (hzreg rLimit (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans hlim
  · dsimp only [PR]
    refine ⟨by wram_simp [hy1_reg rZero (by decide) (by decide)],
      by wram_simp [hy1_reg rOne (by decide) (by decide)],
      by wram_simp [hy1_reg rTwo (by decide) (by decide)],
      by wram_simp [hy1_reg rK (by decide) (by decide)],
      by wram_simp [hy1_reg rN (by decide) (by decide)]; rfl,
      by wram_simp [hy1_reg rRBase (by decide) (by decide)]; rfl,
      by wram_simp [hy1_reg rLBase (by decide) (by decide)]; rfl,
      by wram_simp [hy1_reg rLimit (by decide) (by decide)]; rfl,
      by wram_simp [hy1_reg rRBase (by decide) (by decide)]; dsimp only [rBase, n]; omega,
      by wram_simp [hy1_reg rRBase (by decide) (by decide), hy1_reg rK (by decide) (by decide)]
         dsimp only [rBase, n]; omega,
      hy1_in, hy1_r0⟩
  · rintro y2 ⟨⟨hy2_0, hy2_1, hy2_2, hy2_k, hy2_n, _, hy2_lb, hy2_lim, _, _, hy2_in, hy2_rows⟩, _⟩
    wram_exec [hy2_lb]
    -- Step 3: zero `ℓ`-column at `lBase`
    wram_call (exec_zeroRowCode (base := lBase) (k := k.1)) with y3 ⟨hy3_z, hy3_out, hy3_reg⟩
    have hy3_in : HoldsInput k u y3.mem := by
      refine ⟨?_, ?_, fun j hj ↦ ?_⟩
      · rw [hy3_out 0 (by omega)]; exact hy2_in.1
      · rw [hy3_out 1 (by omega)]; exact hy2_in.2.1
      · rw [hy3_out (2 + j) (by omega)]; exact hy2_in.2.2 j hj
    have hy3_rows : HoldsRTows k u rBase n y3.mem := by
      intro i hi a
      have hne : ¬(lBase ≤ rBase + i * k.1 + a.1 ∧ rBase + i * k.1 + a.1 < lBase + k.1) := by
        have h1' : i * k.1 + a.1 < (i + 1) * k.1 := by
          rw [Nat.add_mul, Nat.one_mul]; have := a.2; omega
        have h2' : (i + 1) * k.1 ≤ (n + 1) * k.1 := Nat.mul_le_mul_right k.1 (by omega)
        omega
      rw [hy3_out _ hne]
      exact hy2_rows i hi a
    have hy3_lcol : HoldsLCol k u lBase n y3.mem := by
      intro a
      rw [hy3_z a.1 a.2]
      simp [n]
    have hy3_lb : y3.regs rLBase = lBase := (hy3_reg rLBase (by decide) (by decide)).trans hy2_lb
    have hy3_k : y3.regs rK = k.1 := (hy3_reg rK (by decide) (by decide)).trans hy2_k
    have hy3_n : y3.regs rN = n := (hy3_reg rN (by decide) (by decide)).trans hy2_n
    have hlsub : k.1 ≤ lBase := by
      have : k.1 ≤ (n + 1) * k.1 := Nat.le_mul_of_pos_left k.1 (Nat.succ_pos n)
      omega
    have hlsub_eq : lBase - k.1 = rBase + n * k.1 := by
      dsimp only [lBase]
      have : (n + 1) * k.1 = n * k.1 + k.1 := by rw [Nat.add_mul, Nat.one_mul]
      omega
    wram_exec [hy3_lb, hy3_k, hy3_n]
    -- Step 4: backward scan for `step = 0 .. n`
    let PB (step : ℕ) (s : Data 18) : Prop :=
      s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rTwo = 2 ∧
      s.regs rK = k.1 ∧ s.regs rLBase = lBase ∧ s.regs rLimit = n + 1 ∧
      s.regs rI = n - step ∧ s.regs rRowPtr = rBase + (n - step) * k.1 ∧
      s.regs rAns = suffixMaxH u (n + 1 - step) ∧
      HoldsInput k u s.mem ∧ HoldsRTows k u rBase n s.mem ∧ HoldsLCol k u lBase (n - step) s.mem
    refine WP.of_spec (ExecWithin.loop_count (index := rStep) (limit := rLimit) (N := n + 1)
      (T := 22 * k.1 + 20) PB (fun s hs ↦ hs.2.2.2.2.2.1) ?_
      (by wram_simp) ?_) ?_
    · intro s hs hlt
      obtain ⟨h0, h1, h2, hk, hlb, hlim, hI, hrow, hans, hin, hrows, hlcol⟩ := hs
      have hstep_le : s.regs rStep ≤ u.length := by omega
      have hsub_eq : n + 1 - s.regs rStep = u.length - s.regs rStep + 1 := by omega
      rw [hsub_eq] at hans
      obtain ⟨z, hz, hzreg, hzstep, hzI, hzrow, hzans, hzin, hzrows, hzlcol⟩ :=
        exec_backwardBody (w := w) (k := k) (u := u) (rBase := rBase) (lBase := lBase)
          (step := s.regs rStep) s hstep_le h0 h1 h2 hk hlb rfl hI hrow hans le_rfl rfl
          hin hrows hlcol hfit_l
      have hsub_eq' : n + 1 - (s.regs rStep + 1) = u.length - s.regs rStep := by omega
      refine ⟨z, hz, ⟨?_, ?_, ?_, ?_, ?_, ?_, hzI, hzrow, by rwa [hsub_eq'],
        hzin, hzrows, hzlcol⟩, hzstep⟩
      · exact (hzreg rZero (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans h0
      · exact (hzreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans h1
      · exact (hzreg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans h2
      · exact (hzreg rK (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hk
      · exact (hzreg rLBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hlb
      · exact (hzreg rLimit (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans hlim
    · dsimp only [PB]
      refine ⟨by wram_simp [(hy3_reg rZero (by decide) (by decide)).trans hy2_0],
        by wram_simp [(hy3_reg rOne (by decide) (by decide)).trans hy2_1],
        by wram_simp [(hy3_reg rTwo (by decide) (by decide)).trans hy2_2],
        by wram_simp [hy3_k], by wram_simp [hy3_lb],
        by wram_simp [(hy3_reg rLimit (by decide) (by decide)).trans hy2_lim],
        by wram_simp, by wram_simp [hlsub_eq],
        by wram_simp; exact (suffixMaxH_succ_length u).symm, hy3_in, hy3_rows, hy3_lcol⟩
    · rintro y4 ⟨hy4, _⟩
      have hans_end : y4.regs rAns = piecewiseComplexity u := by
        have h := hy4.2.2.2.2.2.2.2.2.1
        rw [Nat.sub_self, suffixMaxH_zero] at h
        exact h
      refine ⟨?_, hans_end⟩
      wram_simp
      clear hy4 hans_end PB hy3_in hy3_rows hy3_lcol hy3_z hy3_out hy3_reg hy3_lb hy3_k hy3_n
        hy2_0 hy2_1 hy2_2 hy2_k hy2_n hy2_lb hy2_lim hy2_in hy2_rows PR hy1_z hy1_out hy1_reg
        hy1_in hy1_r0 hinit_in hlsub hlsub_eq hfit hfit_l hf_n1 hf_rbase hf_prod hf_lbase
        hf_rbase_k hlbase_le
      nlinarith

end HTable

/-- Corollary `coro-algo-h`: for any finite non-empty alphabet `A` and word `u ∈ A*`, the
piecewise complexity `h(u)` is uniformly computable on the standard word RAM in
`O(|A| · (|u| + 1))` instructions under the transdichotomous word-size assumption
`w ≥ 3 · (⌊log₂(|A| + |u| + 1)⌋ + 1)`. -/
theorem piecewiseComplexity_uniformComputableInTimeLogWord :
    UniformComputableInTimeLogWord .standard finWordPiecewiseComplexity encodeFinWord finWordSize
      (fun inst _ ↦ 36 * inst.1.1 * (inst.2.length + 1) + 45 * inst.2.length + 61) := by
  refine ⟨3, by omega, ?_⟩
  refine UniformComputableInTime.of_code HTable.code HTable.rAns
    (inputAdmissible_of_widthIndependent (fun inst ↦ encodeFinWord 0 inst)
      (fun inst ↦ logWidth 3 (finWordSize inst))) ?_
  intro inst w hw _
  have hfit : Fits w ((inst.2.length + 2) * (inst.1.1 + 1) + 2) := by
    have hlt : (inst.2.length + 2) * (inst.1.1 + 1) + 2 < (finWordSize inst + 1) ^ 3 := by
      rw [finWordSize_eq, pow_three]
      have hk : 1 ≤ inst.1.1 := inst.1.2
      nlinarith
    exact (fits_of_lt_pow hlt).mono hw
  exact HTable.exec inst hfit

/-- Fixed-alphabet specialization of Corollary `coro-algo-h`: for any fixed finite non-empty
alphabet `Fin k`, `h(u)` is computable in linear time `O(|u| + 1)` on the standard word RAM. -/
theorem piecewiseComplexity_fixedAlphabet_linearTime (k : ℕ+) :
    UniformComputableInTimeLogWord .standard (fun u : List (Fin k.1) ↦ piecewiseComplexity u)
      (fun w u ↦ encodeFinWord w ⟨k, u⟩) (fun u ↦ finWordSize ⟨k, u⟩)
      (fun u _ ↦ (36 * k.1 + 45) * u.length + (36 * k.1 + 61)) := by
  refine ⟨3, by omega, ?_⟩
  refine UniformComputableInTime.of_code HTable.code HTable.rAns
    (inputAdmissible_of_widthIndependent (fun u ↦ encodeFinWord 0 ⟨k, u⟩)
      (fun u ↦ logWidth 3 (finWordSize ⟨k, u⟩))) ?_
  intro u w hw _
  have hfit : Fits w ((u.length + 2) * (k.1 + 1) + 2) := by
    have hlt : (u.length + 2) * (k.1 + 1) + 2 < (finWordSize ⟨k, u⟩ + 1) ^ 3 := by
      rw [finWordSize_eq, pow_three]
      dsimp only
      have hk : 1 ≤ k.1 := k.2
      nlinarith
    exact (fits_of_lt_pow hlt).mono hw
  obtain ⟨y, hy, hans⟩ := HTable.exec ⟨k, u⟩ hfit
  dsimp only at hy hans ⊢
  exact ⟨y, hy.mono (by simp only [Nat.add_eq]; nlinarith), hans⟩

end Papers.arxiv_2412_16560
