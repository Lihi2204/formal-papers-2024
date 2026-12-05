module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12435.SeriesEval

import PaperLib.Combinatorics.Enumerative.WeakComposition
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Ones-Runs Refinement and Recurrence for `31-2`

This module formalizes the combinatorial decomposition, ones-runs recurrence, and trivariate
generating function setup for the `31-2` vincular pattern in Section 3.3 of Toufik Mansour and
Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`), proved
under standard Lean axioms:

- **Ones count, runs-of-ones statistic, and refined cells** (`onesCount`, `onesRuns`,
  `catalanAvoid21_312_cell`, `w312`, `c21_312_eq_one_add_sum_w312`): decomposition of `C_n(31-2)`
  into `1^n` together with cells `W_{n, a, b}` (`1 ≤ b ≤ a ≤ n - 1`).
- **Combinatorial recurrence** (`w312_two_one_one`, `w312_rec`): insertion of `a` ones across `b`
  allowable sites of binary and non-binary `31-2`-avoiding Catalan words of length `n - a`.
- **Trivariate generating function setup** (`w312Trivar`, `sum_w312_le_four_pow_nat`,
  `summable_and_abs_w312Trivar_le`): convergent real series `w(t; x, y)` on `|t| < 1 / 16`,
  `|x| ≤ 3 / 2`, `|y| ≤ 3 / 2`.

## Source correspondence

- `main.tex`, Section 3.3 (lines 697–755):
  `\eqref{31-2key}` and Lemma 3.10.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Ones count, maximal runs of ones, and cell decomposition -/

/-- Number of entries equal to `1` in a word `w : List ℕ`. -/
def onesCount (w : List ℕ) : ℕ := w.count 1

theorem onesCount_def (w : List ℕ) : onesCount w = w.count 1 := by unfold onesCount; rfl
@[simp, grind =] theorem onesCount_nil : onesCount [] = 0 := by unfold onesCount; rfl
@[simp, grind =] theorem onesCount_cons (x : ℕ) (w : List ℕ) :
    onesCount (x :: w) = (if x = 1 then 1 else 0) + onesCount w := by
  rw [onesCount_def, onesCount_def, List.count_cons]
  by_cases h : x = 1 <;> simp [h, Nat.add_comm]
@[simp] theorem onesCount_append (u v : List ℕ) :
    onesCount (u ++ v) = onesCount u + onesCount v := by simp [onesCount_def, List.count_append]
@[simp] theorem onesCount_replicate_one (n : ℕ) : onesCount (List.replicate n 1) = n := by
  simp [onesCount_def]

/-- Number of maximal contiguous runs of `1`s in `w : List ℕ`, counted via rightmost `1`s. -/
def onesRuns : List ℕ → ℕ
  | [] => 0 | [x] => if x = 1 then 1 else 0
  | x :: y :: xs => (if x = 1 ∧ y ≠ 1 then 1 else 0) + onesRuns (y :: xs)

theorem onesRuns_def (w : List ℕ) :
    onesRuns w = match w with
      | [] => 0 | [x] => if x = 1 then 1 else 0
      | x :: y :: xs => (if x = 1 ∧ y ≠ 1 then 1 else 0) + onesRuns (y :: xs) := by
  conv_lhs => unfold onesRuns
  rcases w with _ | ⟨_, _ | _⟩ <;> rfl

@[simp, grind =] theorem onesRuns_nil : onesRuns [] = 0 := by unfold onesRuns; rfl
@[simp, grind =] theorem onesRuns_singleton (x : ℕ) :
    onesRuns [x] = if x = 1 then 1 else 0 := by unfold onesRuns; rfl
@[simp, grind =] theorem onesRuns_cons_cons (x y : ℕ) (xs : List ℕ) :
    onesRuns (x :: y :: xs) = (if x = 1 ∧ y ≠ 1 then 1 else 0) + onesRuns (y :: xs) := by
  conv_lhs => unfold onesRuns

private lemma onesRuns_cons_of_ne_one {x : ℕ} (hx : x ≠ 1) (ws : List ℕ) :
    onesRuns (x :: ws) = onesRuns ws := by cases ws <;> simp [hx]

private lemma onesRuns_replicate_one_append {g : ℕ} {v : List ℕ} (hv : v.head? ≠ some 1) :
    onesRuns (List.replicate g 1 ++ v) = (if g = 0 then 0 else 1) + onesRuns v := by
  induction g with
  | zero => simp
  | succ g ih => cases g with
    | zero => cases v with | nil => simp | cons y _ => simp [show y ≠ 1 by simpa using hv]
    | succ _ => simpa [List.replicate_succ, onesRuns_cons_cons] using ih

private def adjOnes : List ℕ → ℕ
  | [] | [_] => 0 | x :: y :: xs => (if x = 1 ∧ y = 1 then 1 else 0) + adjOnes (y :: xs)

private lemma onesRuns_add_adjOnes : ∀ w : List ℕ, onesRuns w + adjOnes w = onesCount w
  | [] | [_] => by simp [adjOnes]
  | x :: y :: xs => by
    rw [onesRuns_cons_cons, adjOnes, onesCount_cons, ← onesRuns_add_adjOnes (y :: xs)]
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy] <;> omega

theorem onesRuns_le_onesCount (w : List ℕ) : onesRuns w ≤ onesCount w := by
  have := onesRuns_add_adjOnes w; omega

theorem one_le_onesRuns_iff {w : List ℕ} : 1 ≤ onesRuns w ↔ 1 ≤ onesCount w := by
  induction w with
  | nil => simp
  | cons x xs ih => cases xs with | nil => simp | cons y ys =>
    by_cases hx : x = 1
    · subst hx; by_cases hy : y = 1 <;>
        [(subst hy; simp [ih.mpr (by simp : 1 ≤ onesCount (1 :: ys))]); simp [hy]]
    · simp [onesRuns_cons_of_ne_one hx, hx, ih]

/-- Explicit avoidance characterization of `31-2`: there are no indices `i + 1 < k < w.length`
with `w[i + 1] < w[k] < w[i]`. -/
theorem avoidsVincular21_312_iff (w : List ℕ) :
    AvoidsVincular21 3 1 2 w ↔
      ∀ i k : ℕ, (hik : i + 1 < k) → (hk : k < w.length) →
        ¬ (w[i + 1] < w[k] ∧ w[k] < w[i]) := by
  refine ⟨fun hav i k hik hk ⟨h1, h2⟩ ↦ hav ⟨i, k, hik, hk, ?_⟩, fun h ⟨i, k, hik, hk, _, _, _,
    h20, h12, _⟩ ↦ h i k hik hk ⟨h12.mpr (by omega), h20.mpr (by omega)⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> omega

/-- Subset `W_{n, a, b}` of `C_n(31-2)` consisting of words with `onesCount w = a` and
`onesRuns w = b` for `2 ≤ n` and `1 ≤ b ≤ a ≤ n - 1` (and `∅` outside this parameter domain). -/
def catalanAvoid21_312_cell (n a b : ℕ) : Finset (List ℕ) :=
  if 2 ≤ n ∧ 1 ≤ b ∧ b ≤ a ∧ a ≤ n - 1 then
    (catalanAvoid21 3 1 2 n).filter (fun w ↦ onesCount w = a ∧ onesRuns w = b) else ∅

theorem catalanAvoid21_312_cell_def (n a b : ℕ) :
    catalanAvoid21_312_cell n a b = if 2 ≤ n ∧ 1 ≤ b ∧ b ≤ a ∧ a ≤ n - 1 then
      (catalanAvoid21 3 1 2 n).filter (fun w ↦ onesCount w = a ∧ onesRuns w = b) else ∅ := by
  unfold catalanAvoid21_312_cell; rfl

theorem mem_catalanAvoid21_312_cell_iff {n a b : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid21_312_cell n a b ↔ (2 ≤ n ∧ 1 ≤ b ∧ b ≤ a ∧ a ≤ n - 1) ∧
      w ∈ catalanAvoid21 3 1 2 n ∧ onesCount w = a ∧ onesRuns w = b := by
  rw [catalanAvoid21_312_cell_def]; split_ifs with h <;> simp [h, and_assoc]

/-- Cardinality `w_n(a, b) = |W_{n, a, b}|` counting `31-2`-avoiding Catalan words of length `n`
with `a` ones and `b` maximal runs of ones. -/
def w312 (n a b : ℕ) : ℕ := (catalanAvoid21_312_cell n a b).card

theorem w312_def (n a b : ℕ) : w312 n a b = (catalanAvoid21_312_cell n a b).card := by
  unfold w312; rfl

theorem w312_eq_zero_of_outside {n a b : ℕ} (h : ¬ (2 ≤ n ∧ 1 ≤ b ∧ b ≤ a ∧ a ≤ n - 1)) :
    w312 n a b = 0 := by
  rw [w312_def, catalanAvoid21_312_cell_def, ite_eq_right_iff.mpr fun h' ↦ (h h').elim,
    card_empty]

private lemma isStepWord_replicate_one (k : ℕ) : IsStepWord (List.replicate k 1) :=
  ⟨fun x hx ↦ by rw [List.eq_of_mem_replicate hx], fun _ _ ↦ by simp⟩

private lemma replicate_one_mem_catalanAvoid21_312 {n : ℕ} (hn : 1 ≤ n) :
    List.replicate n 1 ∈ catalanAvoid21 3 1 2 n := by
  refine mem_catalanAvoid21_iff.mpr ⟨List.length_replicate, ⟨isStepWord_replicate_one n,
    fun _ ↦ by rcases n with _ | _ <;> [omega; simp]⟩, ?_⟩
  rw [avoidsVincular21_312_iff]; intro _ _ _ _ ⟨h1, _⟩; simp at h1

private lemma sum_erase_replicate_one_catalanAvoid21_312 {M : Type*} [AddCommMonoid M] {m : ℕ}
    (hm : 1 ≤ m) (f : List ℕ → M) :
    ∑ w ∈ (catalanAvoid21 3 1 2 m).erase (List.replicate m 1), f w =
      ∑ c ∈ Icc 1 (m - 1), ∑ d ∈ Icc 1 c, ∑ w ∈ catalanAvoid21_312_cell m c d, f w := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [show (catalanAvoid21 3 1 2 1).erase (List.replicate 1 1) = ∅ by decide]; simp
  · have hpart : (catalanAvoid21 3 1 2 m).erase (List.replicate m 1) = (Icc 1 (m - 1)).biUnion
        fun c ↦ (Icc 1 c).biUnion fun d ↦ catalanAvoid21_312_cell m c d := by
      ext w; simp only [mem_erase, mem_biUnion, mem_Icc, mem_catalanAvoid21_312_cell_iff]
      refine ⟨fun ⟨hne_r, hwm⟩ ↦ ?_, fun ⟨_, _, _, _, _, hwm, hca, _⟩ ↦
        ⟨fun heq ↦ by subst heq; rw [onesCount_replicate_one] at hca; omega, hwm⟩⟩
      obtain ⟨hlen, hcat, _⟩ := mem_catalanAvoid21_iff.mp hwm
      have hne : w ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen; omega
      have hc1 : 1 ≤ onesCount w :=
        onesCount_def w ▸ List.count_pos_iff.mpr (hcat.2 hne ▸ List.head_mem hne)
      have hc_le : onesCount w ≤ m := hlen ▸ (onesCount_def w ▸ List.count_le_length)
      have hc_ne : onesCount w ≠ m := fun heq ↦ hne_r <| hlen ▸ (List.eq_replicate_iff.mpr ⟨rfl,
        fun b hb ↦ ((List.count_eq_length.mp (by rw [← onesCount_def, heq, hlen])) b hb).symm⟩)
      exact ⟨onesCount w, ⟨hc1, by omega⟩, onesRuns w, ⟨one_le_onesRuns_iff.mpr hc1,
        onesRuns_le_onesCount w⟩, ⟨by omega, one_le_onesRuns_iff.mpr hc1,
        onesRuns_le_onesCount w, by omega⟩, hwm, rfl, rfl⟩
    rw [hpart, sum_biUnion fun _ _ _ _ hc ↦ disjoint_left.mpr fun w h1 h2 ↦ by
      simp only [mem_biUnion, mem_catalanAvoid21_312_cell_iff] at h1 h2
      obtain ⟨_, _, h1⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hc (h1.2.2.1.symm.trans h2.2.2.1)]
    exact sum_congr rfl fun c _ ↦ sum_biUnion fun _ _ _ _ hd ↦ disjoint_left.mpr fun w h1 h2 ↦
      hd ((mem_catalanAvoid21_312_cell_iff.mp h1).2.2.2.symm.trans
        (mem_catalanAvoid21_312_cell_iff.mp h2).2.2.2)

/-- Parameter refinement of `c_n(31-2)` separating `1^n` from words with `1 ≤ a ≤ n - 1` ones and
`1 ≤ b ≤ a` runs of ones. -/
theorem c21_312_eq_one_add_sum_w312 {n : ℕ} (hn : 1 ≤ n) :
    c21 3 1 2 n = 1 + ∑ a ∈ Finset.Icc 1 (n - 1), ∑ b ∈ Finset.Icc 1 a, w312 n a b := by
  change (catalanAvoid21 3 1 2 n).card = _
  have := card_erase_add_one (replicate_one_mem_catalanAvoid21_312 hn)
  have hsum := sum_erase_replicate_one_catalanAvoid21_312 hn (fun _ ↦ (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, ← w312_def] at hsum; omega

/-- Initial value `w_2(1, 1) = 1`, witnessed uniquely by `[1, 2]`. -/
theorem w312_two_one_one : w312 2 1 1 = 1 := by decide

/-! ### Combinatorial bijection and recurrence for `w_n(a, b)` -/

private def No312 : List ℕ → Prop
  | [] | [_] => True | x :: y :: zs => (∀ z ∈ zs, ¬ (y < z ∧ z < x)) ∧ No312 (y :: zs)

private lemma avoidsVincular21_312_iff_no312 : ∀ w : List ℕ, AvoidsVincular21 3 1 2 w ↔ No312 w
  | [] | [_] => by simp [No312, avoidsVincular21_312_iff]
  | x :: y :: zs => by
    rw [avoidsVincular21_312_iff, No312, ← avoidsVincular21_312_iff_no312 (y :: zs),
      avoidsVincular21_312_iff]
    refine ⟨fun h ↦ ⟨fun z hz ↦ ?_, fun i k hik hk ↦ ?_⟩, fun ⟨h0, ht⟩ i k hik hk ↦ ?_⟩
    · obtain ⟨m, _, rfl⟩ := List.getElem_of_mem hz
      exact h 0 (m + 2) (by omega) (by simp; omega)
    · have h' := h (i + 1) (k + 1) (by omega) (by simp only [List.length_cons] at hk ⊢; omega)
      simpa only [List.getElem_cons_succ] using h'
    · cases i with
      | zero =>
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        simp only [List.length_cons] at hk; exact h0 zs[m] (List.getElem_mem (by omega))
      | succ j =>
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h' := ht j m (by omega) (by simp only [List.length_cons] at hk ⊢; omega)
        simpa only [List.getElem_cons_succ] using h'

private lemma no312_replicate_one_append :
    ∀ (k : ℕ) (v : List ℕ), No312 (List.replicate k 1 ++ v) ↔ No312 v
  | 0, _ => by simp
  | k + 1, v => by
    have ih := no312_replicate_one_append k v; rw [List.replicate_succ, List.cons_append]
    rcases h : List.replicate k 1 ++ v with _ | ⟨y, zs⟩
    · rcases List.append_eq_nil_iff.mp h with ⟨_, rfl⟩; simp [No312]
    · rw [No312]; exact ⟨fun ⟨_, h2⟩ ↦ ih.mp (h ▸ h2),
        fun hv ↦ ⟨fun z _ ⟨_, hz1⟩ ↦ by omega, h ▸ ih.mpr hv⟩⟩

private def stripOnesShift (w : List ℕ) : List ℕ := (w.filter (· != 1)).map (· - 1)
private def splitOnesGaps : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | x :: xs => let p := splitOnesGaps xs; if x = 1 then (p.1 + 1, p.2) else (0, p.1 :: p.2)
private def interleaveTail : List ℕ → List ℕ → List ℕ
  | [], _ | _, [] => []
  | x :: xs, g :: gs => (x + 1) :: (List.replicate g 1 ++ interleaveTail xs gs)
private def interleaveOnes (ρ : List ℕ) (g₀ : ℕ) (gs : List ℕ) : List ℕ :=
  List.replicate g₀ 1 ++ interleaveTail ρ gs

private lemma splitOnesGaps_length_and_inv : ∀ {w : List ℕ}, (∀ z ∈ w, 1 ≤ z) →
    (splitOnesGaps w).2.length = (stripOnesShift w).length ∧
      interleaveOnes (stripOnesShift w) (splitOnesGaps w).1 (splitOnesGaps w).2 = w
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, hpos => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    obtain ⟨hlen, hinv⟩ :=
      splitOnesGaps_length_and_inv fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    by_cases hx : x = 1
    · subst hx
      exact ⟨by simpa [splitOnesGaps, stripOnesShift] using hlen, congrArg (1 :: ·) hinv⟩
    · have hst : stripOnesShift (x :: xs) = (x - 1) :: stripOnesShift xs := by
        simp [stripOnesShift, hx]
      exact ⟨by simpa [splitOnesGaps, hx, hst] using hlen, by
        simp only [splitOnesGaps, hx, ↓reduceIte, hst, interleaveOnes, List.replicate_zero,
          List.nil_append, interleaveTail, show x - 1 + 1 = x by omega]
        exact congrArg (x :: ·) hinv⟩

private lemma head?_interleaveTail {ρ : List ℕ} (hpos : ∀ r ∈ ρ, 1 ≤ r) (gs : List ℕ) :
    (interleaveTail ρ gs).head? ≠ some 1 := by
  cases ρ with | nil => simp [interleaveTail] | cons x _ =>
    have := hpos x List.mem_cons_self
    cases gs <;> [simp [interleaveTail]; (simp [interleaveTail]; omega)]

private lemma strip_and_split_replicate_one : ∀ (g : ℕ) (u : List ℕ),
    stripOnesShift (List.replicate g 1 ++ u) = stripOnesShift u ∧
      splitOnesGaps (List.replicate g 1 ++ u) = ((splitOnesGaps u).1 + g, (splitOnesGaps u).2)
  | 0, _ => by simp
  | g + 1, u => by
    obtain ⟨_, h2⟩ := strip_and_split_replicate_one g u
    rw [List.replicate_succ, List.cons_append]
    exact ⟨by simp [stripOnesShift],
      by simp only [splitOnesGaps, ↓reduceIte, h2]; exact Prod.ext (by omega) rfl⟩

private lemma strip_and_split_interleaveTail :
    ∀ {ρ gs : List ℕ}, (∀ r ∈ ρ, 1 ≤ r) → gs.length = ρ.length →
      stripOnesShift (interleaveTail ρ gs) = ρ ∧ splitOnesGaps (interleaveTail ρ gs) = (0, gs)
  | [], [], _, _ => ⟨rfl, rfl⟩
  | x :: xs, g :: gs, hp, hl => by
    have hxne : x + 1 ≠ 1 := by have := hp x List.mem_cons_self; omega
    obtain ⟨hs, hsp⟩ := strip_and_split_interleaveTail
      (fun r hr ↦ hp r (List.mem_cons_of_mem x hr)) (by simpa using hl)
    obtain ⟨hrs, hrsp⟩ := strip_and_split_replicate_one g (interleaveTail xs gs)
    refine ⟨?_, by simp only [interleaveTail, splitOnesGaps, hxne, ↓reduceIte, hrsp, hsp,
      zero_add]⟩
    have hxb : (x + 1 != 1) = true := bne_iff_ne.mpr hxne
    simp only [interleaveTail, stripOnesShift, List.filter_cons, hxb, ↓reduceIte, List.map_cons,
      Nat.add_sub_cancel]; exact congrArg (x :: ·) (hrs.trans hs)

private lemma strip_and_split_interleaveOnes {ρ gs : List ℕ} (g₀ : ℕ)
    (hpos : ∀ r ∈ ρ, 1 ≤ r) (hlen : gs.length = ρ.length) :
    stripOnesShift (interleaveOnes ρ g₀ gs) = ρ ∧
      splitOnesGaps (interleaveOnes ρ g₀ gs) = (g₀, gs) := by
  obtain ⟨hs, hsp⟩ := strip_and_split_interleaveTail hpos hlen
  obtain ⟨hrs, hrsp⟩ := strip_and_split_replicate_one g₀ (interleaveTail ρ gs)
  exact ⟨hrs.trans hs, by rw [interleaveOnes, hrsp, hsp, zero_add]⟩

private lemma length_count_runs_interleaveTail :
    ∀ {ρ gs : List ℕ}, (∀ r ∈ ρ, 1 ≤ r) → gs.length = ρ.length →
      (interleaveTail ρ gs).length = ρ.length + gs.sum ∧
        onesCount (interleaveTail ρ gs) = gs.sum ∧
        onesRuns (interleaveTail ρ gs) = (gs.filter (· != 0)).length
  | [], [], _, _ => ⟨rfl, rfl, rfl⟩
  | x :: xs, g :: gs, hp, hl => by
    have hx1 : 1 ≤ x := hp x List.mem_cons_self
    have hp' : ∀ r ∈ xs, 1 ≤ r := fun r hr ↦ hp r (List.mem_cons_of_mem x hr)
    obtain ⟨hl', hc, hr⟩ := length_count_runs_interleaveTail hp' (by simpa using hl)
    refine ⟨by simp [interleaveTail, hl']; omega, by simp [interleaveTail, hc]; omega, ?_⟩
    rw [interleaveTail, onesRuns_cons_of_ne_one (by omega),
      onesRuns_replicate_one_append (head?_interleaveTail hp' gs), hr]
    by_cases hg : g = 0 <;> [simp [hg]; (simp [hg]; omega)]

private lemma length_count_runs_interleaveOnes {ρ gs : List ℕ} (g₀ : ℕ)
    (hpos : ∀ r ∈ ρ, 1 ≤ r) (hlen : gs.length = ρ.length) :
    (interleaveOnes ρ g₀ gs).length = ρ.length + g₀ + gs.sum ∧
      onesCount (interleaveOnes ρ g₀ gs) = g₀ + gs.sum ∧ onesRuns (interleaveOnes ρ g₀ gs) =
        (if g₀ = 0 then 0 else 1) + (gs.filter (· != 0)).length := by
  obtain ⟨hl, hc, hr⟩ := length_count_runs_interleaveTail hpos hlen
  exact ⟨by simp [interleaveOnes, hl]; omega, by simp [interleaveOnes, hc],
    by rw [interleaveOnes, onesRuns_replicate_one_append (head?_interleaveTail hpos gs), hr]⟩

private lemma mem_interleaveTail_iff : ∀ {ρ gs : List ℕ} {z : ℕ}, gs.length = ρ.length →
    (z ∈ interleaveTail ρ gs ↔ (z = 1 ∧ ∃ g ∈ gs, g ≠ 0) ∨ ∃ r ∈ ρ, z = r + 1)
  | [], [], _, _ => by simp [interleaveTail]
  | x :: xs, g :: gs, z, hlen => by
    have ih := mem_interleaveTail_iff (ρ := xs) (gs := gs) (z := z) (by simpa using hlen)
    simp only [interleaveTail, List.mem_cons, List.mem_append, List.mem_replicate, ne_eq, ih]
    constructor
    · rintro (rfl | ⟨hg, rfl⟩ | ⟨rfl, g', hg', hg'0⟩ | ⟨r, hr, rfl⟩)
      exacts [Or.inr ⟨x, Or.inl rfl, rfl⟩, Or.inl ⟨rfl, g, Or.inl rfl, hg⟩,
        Or.inl ⟨rfl, g', Or.inr hg', hg'0⟩, Or.inr ⟨r, Or.inr hr, rfl⟩]
    · rintro (⟨rfl, g', rfl | hmem, hg'0⟩ | ⟨r, rfl | hmem, rfl⟩)
      exacts [Or.inr (Or.inl ⟨hg'0, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, g', hmem, hg'0⟩)),
        Or.inl rfl, Or.inr (Or.inr (Or.inr ⟨r, hmem, rfl⟩))]

private lemma isStepWord_replicate_one_append {k : ℕ} (hk : 1 ≤ k) {u : ℕ} {us : List ℕ} :
    IsStepWord (List.replicate k 1 ++ u :: us) ↔ u ≤ 2 ∧ IsStepWord (u :: us) := by
  induction k with
  | zero => omega
  | succ k ih => cases k with
    | zero => simpa using isStepWord_cons_cons (a := 1) (b := u) (w := us)
    | succ m => simpa [List.replicate_succ, isStepWord_cons_cons] using ih (Nat.succ_pos m)

private def ValidTailGaps : List ℕ → List ℕ → Prop
  | [_], [_] => True
  | x :: y :: xs, g :: gs => (g ≠ 0 → x = 1 ∧ y = 1) ∧ ValidTailGaps (y :: xs) gs | _, _ => False

private lemma interleaveTail_step_no312_iff :
    ∀ {ρ gs : List ℕ}, ρ ≠ [] → (∀ r ∈ ρ, 1 ≤ r) → gs.length = ρ.length →
      (IsStepWord (interleaveTail ρ gs) ∧ No312 (interleaveTail ρ gs) ↔
        IsStepWord ρ ∧ No312 ρ ∧ ValidTailGaps ρ gs)
  | [], _, hne, _, _ => (hne rfl).elim
  | [x], [g], _, hpos, _ => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    simp only [interleaveTail, List.append_nil, ValidTailGaps, No312, isStepWord_singleton, hx1,
      true_and, iff_true]
    cases g with | zero => simp [No312] | succ k =>
      rw [List.replicate_succ, isStepWord_cons_cons, No312]
      exact ⟨⟨by omega, by omega,
          by rw [← List.replicate_succ]; exact isStepWord_replicate_one _⟩,
        fun z hz ⟨h1z, _⟩ ↦ by rw [List.eq_of_mem_replicate hz] at h1z; omega,
        by simpa [List.replicate_succ] using (no312_replicate_one_append (k + 1) []).mpr trivial⟩
  | x :: y :: xs, g :: gs, _, hpos, hlen => by
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    have hy1 : 1 ≤ y := hpos y (List.mem_cons_of_mem x List.mem_cons_self)
    have hpos' : ∀ r ∈ y :: xs, 1 ≤ r := fun r hr ↦ hpos r (List.mem_cons_of_mem x hr)
    rcases gs with _ | ⟨g₂, gs'⟩; · simp at hlen
    have hlen' : (g₂ :: gs').length = (y :: xs).length := by simpa using hlen
    have hlen'' : gs'.length = xs.length := by simpa using hlen'
    have ih := interleaveTail_step_no312_iff (List.cons_ne_nil y xs) hpos' hlen'
    let tail := List.replicate g₂ 1 ++ interleaveTail xs gs'
    have htail_eq : interleaveTail (y :: xs) (g₂ :: gs') = (y + 1) :: tail := rfl
    cases g with
    | zero =>
      simp only [interleaveTail, List.replicate_zero, List.nil_append, isStepWord_cons_cons,
        No312, ValidTailGaps, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and]
      have hno : (∀ z ∈ tail, ¬ (y + 1 < z ∧ z < x + 1)) ↔ ∀ r ∈ xs, ¬ (y < r ∧ r < x) :=
        ⟨fun hz r hr ⟨hyr, hrx⟩ ↦ hz (r + 1) (List.mem_append_right _
            ((mem_interleaveTail_iff (z := r + 1) hlen'').mpr (Or.inr ⟨r, hr, rfl⟩)))
            ⟨by omega, by omega⟩, fun hr z hz ⟨hyz, hzx⟩ ↦ by
          rcases List.mem_append.mp hz with hrep | ht
          · rw [List.eq_of_mem_replicate hrep] at hyz; omega
          · rcases (mem_interleaveTail_iff hlen'').mp ht with ⟨rfl, _⟩ | ⟨r, hm, rfl⟩ <;>
              [omega; exact hr r hm ⟨by omega, by omega⟩]⟩
      rw [← htail_eq, hno]
      exact ⟨fun ⟨⟨_, _, hst'⟩, h0, hn'⟩ ↦ let ⟨hsr, hnr, hv⟩ := ih.mp ⟨hst', hn'⟩
        ⟨⟨hx1, by omega, hsr⟩, ⟨h0, hnr⟩, hv⟩, fun ⟨⟨_, _, hsr⟩, ⟨h0, hnr⟩, hv⟩ ↦
        let ⟨hst', hn'⟩ := ih.mpr ⟨hsr, hnr, hv⟩; ⟨⟨by omega, by omega, hst'⟩, h0, hn'⟩⟩
    | succ k =>
      have hs := isStepWord_replicate_one_append (Nat.succ_pos k) (u := y + 1) (us := tail)
      have hn := no312_replicate_one_append (k + 1) ((y + 1) :: tail)
      simp only [List.replicate_succ, List.cons_append] at hs hn
      have hs' : IsStepWord (1 :: (List.replicate k 1 ++ (y + 1) :: tail)) ↔
          y = 1 ∧ IsStepWord (interleaveTail (y :: xs) (g₂ :: gs')) := by
        rw [hs, htail_eq]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
      have hn' : No312 (1 :: (List.replicate k 1 ++ (y + 1) :: tail)) ↔
          No312 (interleaveTail (y :: xs) (g₂ :: gs')) := by simpa [htail_eq] using hn
      rw [show interleaveTail (x :: y :: xs) ((k + 1) :: g₂ :: gs') =
          (x + 1) :: 1 :: (List.replicate k 1 ++ (y + 1) :: tail) from rfl,
        isStepWord_cons_cons, No312, hs', hn']
      simp only [ValidTailGaps, isStepWord_cons_cons, No312]; constructor
      · rintro ⟨⟨_, _, rfl, hst'⟩, hno, hn312'⟩
        have hx_eq : x = 1 := by
          by_contra hxne
          exact hno 2 (List.mem_append_right _ List.mem_cons_self) ⟨by omega, by omega⟩
        subst hx_eq; obtain ⟨hst_r, hn312_r, hvg⟩ := ih.mp ⟨hst', hn312'⟩
        exact ⟨⟨by omega, by omega, hst_r⟩, ⟨fun _ _ ⟨_, h2⟩ ↦ by omega, hn312_r⟩,
          ⟨fun _ ↦ ⟨rfl, rfl⟩, hvg⟩⟩
      · rintro ⟨⟨_, _, hst_r⟩, ⟨_, hn312_r⟩, ⟨himp, hvg⟩⟩
        obtain ⟨rfl, rfl⟩ := himp (Nat.succ_ne_zero k)
        obtain ⟨hst', hn312'⟩ := ih.mpr ⟨hst_r, hn312_r, hvg⟩
        exact ⟨⟨by omega, by omega, rfl, hst'⟩, fun _ _ ⟨_, h2⟩ ↦ by omega, hn312'⟩

private lemma interleaveOnes_catalan_avoids312_iff {ρ gs : List ℕ} {g₀ : ℕ}
    (hρ_ne : ρ ≠ []) (hpos : ∀ r ∈ ρ, 1 ≤ r) (hlen : gs.length = ρ.length) :
    IsCatalanWord (interleaveOnes ρ g₀ gs) ∧ AvoidsVincular21 3 1 2 (interleaveOnes ρ g₀ gs) ↔
      1 ≤ g₀ ∧ IsCatalanWord ρ ∧ AvoidsVincular21 3 1 2 ρ ∧ ValidTailGaps ρ gs := by
  rcases ρ with _ | ⟨r₀, rs⟩; · exact (hρ_ne rfl).elim
  rcases gs with _ | ⟨g₁, gs'⟩; · simp at hlen
  rw [avoidsVincular21_312_iff_no312, avoidsVincular21_312_iff_no312]; cases g₀ with
  | zero =>
    simp only [interleaveOnes, List.replicate_zero, List.nil_append, interleaveTail,
      isCatalanWord_cons_iff, Nat.not_le_of_gt Nat.zero_lt_one, false_and, iff_false, not_and]
    intro _ _; have := hpos r₀ List.mem_cons_self; omega
  | succ k =>
    have hs := isStepWord_replicate_one_append (Nat.succ_pos k)
      (u := r₀ + 1) (us := List.replicate g₁ 1 ++ interleaveTail rs gs')
    have hcat : IsCatalanWord (interleaveOnes (r₀ :: rs) (k + 1) (g₁ :: gs')) ↔
        r₀ = 1 ∧ IsStepWord (interleaveTail (r₀ :: rs) (g₁ :: gs')) := by
      simp only [interleaveOnes, interleaveTail, List.replicate_succ, List.cons_append,
        isCatalanWord_cons_iff, true_and] at hs ⊢
      rw [hs]; have := hpos r₀ List.mem_cons_self
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [hcat, interleaveOnes, no312_replicate_one_append, isCatalanWord_cons_iff]
    have hm := interleaveTail_step_no312_iff (List.cons_ne_nil r₀ rs) hpos hlen
    simp only [Nat.le_add_left, true_and]
    exact ⟨fun ⟨⟨rfl, hst⟩, hn⟩ ↦ let ⟨hsr, hnr, hv⟩ := hm.mp ⟨hst, hn⟩; ⟨⟨rfl, hsr⟩, hnr, hv⟩,
      fun ⟨⟨rfl, hsr⟩, hnr, hv⟩ ↦ let ⟨hst, hn⟩ := hm.mpr ⟨hsr, hnr, hv⟩; ⟨⟨rfl, hst⟩, hn⟩⟩

private lemma length_filter_bne_one_add_onesCount :
    ∀ w : List ℕ, (w.filter (· != 1)).length + onesCount w = w.length
  | [] => rfl | x :: xs => by
    have := length_filter_bne_one_add_onesCount xs; by_cases hx : x = 1 <;> simp [hx] <;> omega

private lemma stripOnesShift_mem_catalanAvoid21_312 {n a b : ℕ} {w : List ℕ}
    (hw : w ∈ catalanAvoid21_312_cell n a b) :
    stripOnesShift w ∈ catalanAvoid21 3 1 2 (n - a) := by
  obtain ⟨⟨_, _, _, han⟩, hwm, _, _⟩ := mem_catalanAvoid21_312_cell_iff.mp hw
  obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoid21_iff.mp hwm
  have hρ_len : (stripOnesShift w).length = n - a := by
    rw [stripOnesShift, List.length_map]; have := length_filter_bne_one_add_onesCount w; omega
  have hρ_ne : stripOnesShift w ≠ [] := fun h ↦ by rw [h] at hρ_len; simp at hρ_len; omega
  have hρ_pos : ∀ r ∈ stripOnesShift w, 1 ≤ r := fun r hr ↦ by
    simp only [stripOnesShift, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq] at hr
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hr; have := hcat.1.1 z hz; omega
  obtain ⟨hgs_len, hinv⟩ := splitOnesGaps_length_and_inv hcat.1.1; rw [← hinv] at hcat hav
  obtain ⟨_, hρ_cat, hρ_av, _⟩ :=
    (interleaveOnes_catalan_avoids312_iff hρ_ne hρ_pos hgs_len).mp ⟨hcat, hav⟩
  exact mem_catalanAvoid21_iff.mpr ⟨hρ_len, hρ_cat, hρ_av⟩

/-! #### Counting gap lists via positive compositions and allowed sites -/

private def allowedSites : List ℕ → Finset ℕ
  | [] => ∅ | [_] => {0}
  | x :: y :: xs =>
      (if x = 1 ∧ y = 1 then insert 0 else id) ((allowedSites (y :: xs)).image (· + 1))

private lemma mem_allowedSites_lt : ∀ {ρ : List ℕ} {i : ℕ}, i ∈ allowedSites ρ → i < ρ.length
  | [], _, h => by simp [allowedSites] at h
  | [_], i, h => by simp only [allowedSites, mem_singleton] at h; subst h; simp
  | x :: y :: xs, i, h => by
    have ih := fun j (hj : j ∈ allowedSites (y :: xs)) ↦ mem_allowedSites_lt hj
    simp only [allowedSites] at h; split_ifs at h
    · rcases mem_insert.mp h with rfl | him <;>
        [simp; (obtain ⟨j, hj, rfl⟩ := mem_image.mp him; exact Nat.succ_lt_succ (ih j hj))]
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h; exact Nat.succ_lt_succ (ih j hj)

private lemma card_allowedSites :
    ∀ {ρ : List ℕ}, ρ ≠ [] → (allowedSites ρ).card = adjOnes ρ + 1
  | [], hne => (hne rfl).elim | [_], _ => rfl
  | x :: y :: xs, _ => by
    have ih := card_allowedSites (List.cons_ne_nil y xs)
    have hnot : 0 ∉ (allowedSites (y :: xs)).image (· + 1) := by
      simp only [mem_image]; rintro ⟨_, _, h⟩; omega
    simp only [allowedSites, adjOnes]; split_ifs
    · rw [card_insert_of_notMem hnot, card_image_of_injective _ Nat.succ_injective, ih]; omega
    · rw [id_eq, card_image_of_injective _ Nat.succ_injective, ih]; omega

private def nonzeroIdx : List ℕ → Finset ℕ
  | [] => ∅ | g :: gs => (if g ≠ 0 then insert 0 else id) ((nonzeroIdx gs).image (· + 1))

private lemma validTailGaps_iff_nonzeroIdx :
    ∀ {ρ gs : List ℕ}, ρ ≠ [] → gs.length = ρ.length →
      (ValidTailGaps ρ gs ↔ nonzeroIdx gs ⊆ allowedSites ρ)
  | [], _, hne, _ => (hne rfl).elim
  | [_], [g], _, _ => by
    simp only [ValidTailGaps, nonzeroIdx, allowedSites, image_empty, true_iff]; split_ifs <;> simp
  | x :: y :: xs, g :: gs, _, hlen => by
    have ih := validTailGaps_iff_nonzeroIdx (ρ := y :: xs) (gs := gs)
      (List.cons_ne_nil y xs) (by simpa using hlen)
    simp only [ValidTailGaps, nonzeroIdx, allowedSites, ih]
    refine ⟨fun ⟨hg, hsub⟩ i hi ↦ ?_, fun hsub ↦ ⟨fun hg0 ↦ ?_, fun j hj ↦ ?_⟩⟩
    · have hm : ∀ {j}, j ∈ nonzeroIdx gs → j + 1 ∈ allowedSites (x :: y :: xs) := fun hj ↦ by
        have := hsub hj
        simp only [allowedSites]; split_ifs <;> simp [mem_image, mem_insert, this]
      split_ifs at hi with hg0
      · rcases mem_insert.mp hi with rfl | him
        · simp [hg hg0]
        · obtain ⟨j, hj, rfl⟩ := mem_image.mp him; exact hm hj
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi; exact hm hj
    · have h0 : 0 ∈ allowedSites (x :: y :: xs) := hsub (by simp [hg0])
      simp only [allowedSites] at h0; split_ifs at h0 with hxy
      · exact hxy
      · obtain ⟨_, _, hk⟩ := mem_image.mp h0; omega
    · have h1 : j + 1 ∈ allowedSites (x :: y :: xs) :=
        hsub (by by_cases hg0 : g = 0 <;> simp [hg0, mem_image, hj])
      simp only [allowedSites] at h1; split_ifs at h1
      · rcases mem_insert.mp h1 with _ | him; · omega
        obtain ⟨k, hk, hk1⟩ := mem_image.mp him; exact (by omega : k = j) ▸ hk
      · obtain ⟨k, hk, hk1⟩ := mem_image.mp h1; exact (by omega : k = j) ▸ hk

private def gapsOfPos : ℕ → List ℕ → Finset ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, ks, S => let S' := (S.erase 0).image (· - 1)
      if 0 ∈ S then (ks.headD 0) :: gapsOfPos n ks.tail S' else 0 :: gapsOfPos n ks S'

private lemma gapsOfPos_inv :
    ∀ (gs : List ℕ), gapsOfPos gs.length (gs.filter (· != 0)) (nonzeroIdx gs) = gs
  | [] => rfl
  | g :: gs => by
    have her : ((nonzeroIdx (g :: gs)).erase 0).image (· - 1) = nonzeroIdx gs := by
      ext j; simp only [nonzeroIdx, mem_image, mem_erase]; constructor
      · rintro ⟨_, ⟨ha0, ha⟩, rfl⟩; split_ifs at ha
        · rcases mem_insert.mp ha with rfl | him; · exact (ha0 rfl).elim
          obtain ⟨k, hk, rfl⟩ := mem_image.mp him; simpa using hk
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp ha; simpa using hk
      · intro hj; refine ⟨j + 1, ⟨by omega, ?_⟩, by omega⟩
        split_ifs
        · exact mem_insert_of_mem (mem_image_of_mem _ hj)
        · exact mem_image_of_mem _ hj
    rw [List.length_cons, gapsOfPos, her]; by_cases hg : g = 0
    · subst hg; simp [show 0 ∉ nonzeroIdx (0 :: gs) by simp [nonzeroIdx], gapsOfPos_inv gs]
    · simp [show 0 ∈ nonzeroIdx (g :: gs) by simp [nonzeroIdx, hg], hg, gapsOfPos_inv gs]

private lemma gapsOfPos_props : ∀ (n : ℕ) (ks : List ℕ) (S : Finset ℕ),
    (∀ k ∈ ks, 1 ≤ k) → (∀ i ∈ S, i < n) → S.card = ks.length →
    (gapsOfPos n ks S).length = n ∧ (gapsOfPos n ks S).sum = ks.sum ∧
      (gapsOfPos n ks S).filter (· != 0) = ks ∧ nonzeroIdx (gapsOfPos n ks S) = S
  | 0, ks, S, _, hlt, hcard => by
    have : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hlt i hi; omega
    subst this; cases ks with | nil => exact ⟨rfl, rfl, rfl, rfl⟩ | cons => simp at hcard
  | n + 1, ks, S, hpos, hlt, hcard => by
    let S' := (S.erase 0).image (· - 1)
    have hlt' : ∀ i ∈ S', i < n := fun i hi ↦ by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      have := hlt a (mem_of_mem_erase ha); have := ne_of_mem_erase ha; omega
    have hS'_card : S'.card = if 0 ∈ S then S.card - 1 else S.card := by
      rw [card_image_of_injOn fun a ha b hb hab ↦ by
        have := ne_of_mem_erase ha; have := ne_of_mem_erase hb; omega]
      split_ifs with h0 <;> [exact card_erase_of_mem h0; rw [erase_eq_of_notMem h0]]
    have hS'_lift : S'.image (· + 1) = S.erase 0 := by
      ext a; simp only [S', mem_image, mem_erase]; constructor
      · rintro ⟨j, ⟨b, ⟨hb0, hb⟩, rfl⟩, rfl⟩; exact ⟨by omega, (by omega : b - 1 + 1 = b) ▸ hb⟩
      · rintro ⟨ha0, ha⟩; exact ⟨a - 1, ⟨a, ⟨ha0, ha⟩, rfl⟩, by omega⟩
    by_cases h0 : 0 ∈ S
    · rcases ks with _ | ⟨k, ks'⟩
      · have := card_pos.mpr ⟨0, h0⟩; rw [List.length_nil] at hcard; omega
      · have hk1 : 1 ≤ k := hpos k List.mem_cons_self
        obtain ⟨hl, hs, hf, hnz⟩ := gapsOfPos_props n ks' S'
          (fun x hx ↦ hpos x (List.mem_cons_of_mem k hx)) hlt'
          (by rw [hS'_card, ite_eq_left_iff.mpr fun h ↦ (h h0).elim]
              rw [List.length_cons] at hcard; omega)
        simp only [gapsOfPos, h0, ↓reduceIte, List.headD_cons, List.tail_cons, List.length_cons,
          List.sum_cons, List.filter_cons, bne_iff_ne, ne_eq, show k ≠ 0 by omega,
          not_false_eq_true]
        exact ⟨congrArg (· + 1) hl, congrArg (k + ·) hs, congrArg (k :: ·) hf,
          by rw [nonzeroIdx, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, hnz, hS'_lift,
            insert_erase h0]⟩
    · obtain ⟨hl, hs, hf, hnz⟩ := gapsOfPos_props n ks S' hpos hlt'
        (by rw [hS'_card, ite_eq_right_iff.mpr fun h ↦ (h0 h).elim]; exact hcard)
      simp only [gapsOfPos, h0, ↓reduceIte, List.length_cons, List.sum_cons, List.filter_cons,
        bne_iff_ne, ne_eq, not_true_eq_false, zero_add]
      exact ⟨congrArg (· + 1) hl, hs, hf, by rw [nonzeroIdx, ite_eq_right_iff.mpr
        (fun h ↦ (h rfl).elim), id_eq, hnz, hS'_lift, erase_eq_of_notMem h0]⟩

private lemma card_posCompositionsOfLength_succ :
    ∀ (m r : ℕ), (Combinatorics.posCompositionsOfLength (r + 1) (m + 1)).card = Nat.choose m r
  | 0, 0 | m + 1, 0 => by simp [Combinatorics.posCompositionsOfLength_one_left]
  | 0, r + 1 => by rw [Combinatorics.posCompositionsOfLength_eq_empty_of_lt (by omega)]; simp
  | m + 1, r + 1 => by
    let P := Combinatorics.posCompositionsOfLength
    let incHead : List ℕ → List ℕ | [] => [] | k :: ks => (k + 1) :: ks
    have hsplit : P (r + 2) (m + 2) =
        (P (r + 1) (m + 1)).image (1 :: ·) ∪ (P (r + 2) (m + 1)).image incHead := by
      ext K; simp only [P, mem_union, mem_image, Combinatorics.mem_posCompositionsOfLength_iff]
      constructor
      · rintro ⟨hlen, hpos, hsum⟩; rcases K with _ | ⟨k₀, ks⟩; · simp at hlen
        have hk₀1 : 1 ≤ k₀ := hpos k₀ List.mem_cons_self
        have hks : ∀ k ∈ ks, 1 ≤ k := fun k hk ↦ hpos k (List.mem_cons_of_mem k₀ hk)
        rcases eq_or_lt_of_le hk₀1 with rfl | _
        · exact Or.inl ⟨ks, ⟨by simpa using hlen, hks, by simp at hsum; omega⟩, rfl⟩
        · rcases ks with _ | ⟨k₁, ks'⟩; · simp at hlen
          exact Or.inr ⟨(k₀ - 1) :: k₁ :: ks', ⟨by simpa using hlen, fun k hk ↦ by
            rcases List.mem_cons.mp hk with rfl | hm <;> [omega; exact hks k hm],
            by simp only [List.sum_cons] at hsum ⊢; omega⟩, by simp [incHead]; omega⟩
      · rintro (⟨ks, ⟨hlen, hpos, hsum⟩, rfl⟩ | ⟨ks, ⟨hlen, hpos, hsum⟩, rfl⟩)
        · exact ⟨by simp [hlen], fun k hk ↦ by
            rcases List.mem_cons.mp hk with rfl | hm <;> [omega; exact hpos k hm],
            by simp [hsum]; omega⟩
        · rcases ks with _ | ⟨k₀, _⟩; · simp at hlen
          exact ⟨by simpa [incHead] using hlen, fun k hk ↦ by
            rcases List.mem_cons.mp (by simpa [incHead] using hk) with rfl | hm <;>
              [omega; exact hpos k (List.mem_cons_of_mem k₀ hm)],
            by simp only [incHead, List.sum_cons] at hsum ⊢; omega⟩
    have hdisj : Disjoint ((P (r + 1) (m + 1)).image (1 :: ·))
        ((P (r + 2) (m + 1)).image incHead) := by
      rw [disjoint_left]; rintro _ h1 h2
      simp only [P, mem_image, Combinatorics.mem_posCompositionsOfLength_iff] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨ks₂, ⟨hlen₂, hpos₂, _⟩, heq⟩ := h2
      rcases ks₂ with _ | ⟨k₀, _⟩; · simp at hlen₂
      have := hpos₂ k₀ List.mem_cons_self; simp only [incHead, List.cons.injEq] at heq; omega
    have hinj₂ : Set.InjOn incHead (P (r + 2) (m + 1)) := by
      rintro ks₁ h₁ ks₂ h₂ heq
      rw [mem_coe, Combinatorics.mem_posCompositionsOfLength_iff] at h₁ h₂
      rcases ks₁ with _ | ⟨_, _⟩; · simp at h₁
      rcases ks₂ with _ | ⟨_, _⟩; · simp at h₂
      obtain ⟨_, rfl⟩ := (List.cons.injEq _ _ _ _).mp heq; congr; omega
    dsimp only [P] at hsplit hdisj hinj₂
    rw [show r + 1 + 1 = r + 2 by omega, show m + 1 + 1 = m + 2 by omega, hsplit,
      card_union_of_disjoint hdisj, card_image_of_injective _ (List.cons_injective (a := 1)),
      card_image_of_injOn hinj₂, card_posCompositionsOfLength_succ m r,
      card_posCompositionsOfLength_succ m (r + 1), Nat.choose_succ_succ, add_comm]

private lemma filter_bne_zero_sum_and_card (gs : List ℕ) :
    (gs.filter (· != 0)).sum = gs.sum ∧ (nonzeroIdx gs).card = (gs.filter (· != 0)).length := by
  induction gs with | nil => exact ⟨rfl, rfl⟩ | cons g gs' ih =>
    have hnot : 0 ∉ (nonzeroIdx gs').image (· + 1) := by
      simp only [mem_image]; rintro ⟨_, _, h⟩; omega
    by_cases hg : g = 0
    · subst hg; exact ⟨by simp [ih.1],
        by simp [nonzeroIdx, card_image_of_injective _ Nat.succ_injective, ih.2]⟩
    · exact ⟨by simp [hg, ih.1], by simp [nonzeroIdx, hg, card_insert_of_notMem hnot,
        card_image_of_injective _ Nat.succ_injective, ih.2]⟩

private lemma card_fiber_stripOnesShift {n a b : ℕ} {ρ : List ℕ}
    (hn : 2 ≤ n) (hb1 : 1 ≤ b) (hba : b ≤ a) (han : a ≤ n - 1)
    (hρ : ρ ∈ catalanAvoid21 3 1 2 (n - a)) :
    ((catalanAvoid21_312_cell n a b).filter (fun w ↦ stripOnesShift w = ρ)).card =
      Nat.choose (a - 1) (b - 1) * Nat.choose (adjOnes ρ + 1) (b - 1) := by
  obtain ⟨hρ_len, hρ_cat, hρ_av⟩ := mem_catalanAvoid21_iff.mp hρ
  have hρ_ne : ρ ≠ [] := fun h ↦ by rw [h] at hρ_len; simp at hρ_len; omega
  have hρ_pos : ∀ r ∈ ρ, 1 ≤ r := hρ_cat.1.1
  let P := Combinatorics.posCompositionsOfLength b a
  let M := (allowedSites ρ).powersetCard (b - 1)
  have hbij : ((catalanAvoid21_312_cell n a b).filter (fun w ↦ stripOnesShift w = ρ)).card =
      (P ×ˢ M).card := by
    refine card_bij (fun w _ ↦ ((splitOnesGaps w).1 :: (splitOnesGaps w).2.filter (· != 0),
        nonzeroIdx (splitOnesGaps w).2)) ?_ ?_ ?_
    · intro w hw; rw [Finset.mem_filter, mem_catalanAvoid21_312_cell_iff] at hw
      obtain ⟨⟨_, hw_mem, hca, hrb⟩, hstrip⟩ := hw
      obtain ⟨hw_len, hw_cat, hw_av⟩ := mem_catalanAvoid21_iff.mp hw_mem
      obtain ⟨hgs_len, hinv⟩ := splitOnesGaps_length_and_inv hw_cat.1.1
      rw [hstrip] at hgs_len hinv; set g₀ := (splitOnesGaps w).1; set gs := (splitOnesGaps w).2
      rw [← hinv] at hw_cat hw_av hw_len hca hrb
      obtain ⟨hg₀1, _, _, hvg⟩ :=
        (interleaveOnes_catalan_avoids312_iff hρ_ne hρ_pos hgs_len).mp ⟨hw_cat, hw_av⟩
      obtain ⟨_, hcnt_eq, hruns_eq⟩ := length_count_runs_interleaveOnes g₀ hρ_pos hgs_len
      have hfl : (gs.filter (· != 0)).length = b - 1 := by
        rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hruns_eq; omega
      obtain ⟨hfs, hcnz⟩ := filter_bne_zero_sum_and_card gs
      refine mem_product.mpr ⟨Combinatorics.mem_posCompositionsOfLength_iff.mpr
        ⟨by rw [List.length_cons, hfl]; omega, fun k hk ↦ ?_,
          by rw [List.sum_cons, hfs, ← hcnt_eq, hca]⟩,
        mem_powersetCard.mpr ⟨(validTailGaps_iff_nonzeroIdx hρ_ne hgs_len).mp hvg,
          by rw [hcnz, hfl]⟩⟩
      rcases List.mem_cons.mp hk with rfl | hmem; · exact hg₀1
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hmem; omega
    · intro w₁ hw₁ w₂ hw₂ heq; rw [Finset.mem_filter, mem_catalanAvoid21_312_cell_iff] at hw₁ hw₂
      obtain ⟨⟨_, hw₁_m, _⟩, hs₁⟩ := hw₁; obtain ⟨⟨_, hw₂_m, _⟩, hs₂⟩ := hw₂
      obtain ⟨hl₁, hi₁⟩ := splitOnesGaps_length_and_inv (mem_catalanAvoid21_iff.mp hw₁_m).2.1.1.1
      obtain ⟨hl₂, hi₂⟩ := splitOnesGaps_length_and_inv (mem_catalanAvoid21_iff.mp hw₂_m).2.1.1.1
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only at h1 h2
      obtain ⟨hg₀_eq, hgf_eq⟩ := (List.cons.injEq _ _ _ _).mp h1
      have hgs_eq : (splitOnesGaps w₁).2 = (splitOnesGaps w₂).2 := by
        rw [← gapsOfPos_inv (splitOnesGaps w₁).2, ← gapsOfPos_inv (splitOnesGaps w₂).2,
          hl₁, hl₂, hs₁, hs₂, hgf_eq, h2]
      rw [← hi₁, ← hi₂, hs₁, hs₂, hg₀_eq, hgs_eq]
    · rintro ⟨ks_all, S⟩ hkm; obtain ⟨hP, hM⟩ := mem_product.mp hkm
      obtain ⟨hk_len, hk_pos, hk_sum⟩ := Combinatorics.mem_posCompositionsOfLength_iff.mp hP
      obtain ⟨hS_sub, hS_card⟩ := mem_powersetCard.mp hM
      dsimp only at hk_len hk_pos hk_sum hS_sub hS_card
      rcases ks_all with _ | ⟨k₀, ks⟩; · simp at hk_len; omega
      have hk₀1 : 1 ≤ k₀ := hk_pos k₀ List.mem_cons_self
      obtain ⟨hsl, hss, hsf, hsnz⟩ := gapsOfPos_props ρ.length ks S
        (fun k hk ↦ hk_pos k (List.mem_cons_of_mem k₀ hk))
        (fun i hi ↦ mem_allowedSites_lt (hS_sub hi)) (by rw [hS_card]; simp at hk_len; omega)
      have hvg := (validTailGaps_iff_nonzeroIdx hρ_ne hsl).mpr (hsnz.symm ▸ hS_sub)
      obtain ⟨hw_cat, hw_av⟩ :=
        (interleaveOnes_catalan_avoids312_iff hρ_ne hρ_pos hsl).mpr ⟨hk₀1, hρ_cat, hρ_av, hvg⟩
      obtain ⟨hw_len, hw_cnt, hw_runs⟩ := length_count_runs_interleaveOnes k₀ hρ_pos hsl
      obtain ⟨hw_strip, hw_sp⟩ := strip_and_split_interleaveOnes k₀ hρ_pos hsl
      refine ⟨interleaveOnes ρ k₀ (gapsOfPos ρ.length ks S), Finset.mem_filter.mpr
        ⟨mem_catalanAvoid21_312_cell_iff.mpr ⟨⟨hn, hb1, hba, han⟩, mem_catalanAvoid21_iff.mpr
          ⟨by rw [hw_len, hss, hρ_len]; simp at hk_sum; omega, hw_cat, hw_av⟩,
          by rw [hw_cnt, hss]; simpa [List.sum_cons] using hk_sum,
          by rw [hw_runs, ite_eq_right_iff.mpr fun h : k₀ = 0 ↦ by omega, hsf]; simp at hk_len
             omega⟩, hw_strip⟩,
        Prod.ext (by rw [hw_sp]; dsimp only; rw [hsf]) (by rw [hw_sp]; exact hsnz)⟩
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [hbij, card_product, show P.card = Nat.choose m r from
      card_posCompositionsOfLength_succ m r, card_powersetCard, card_allowedSites hρ_ne]
  simp only [Nat.add_sub_cancel]

/-- Recurrence for `w_n(a, b)` for `3 ≤ n` and `1 ≤ b ≤ a ≤ n - 1`, decomposing into binary words
and insertions of `1`-runs into non-binary `31-2`-avoiding Catalan words of length `n - a`. -/
theorem w312_rec {n a b : ℕ} (hn : 3 ≤ n) (hb1 : 1 ≤ b) (hba : b ≤ a) (han : a ≤ n - 1) :
    w312 n a b =
      Nat.choose (a - 1) (b - 1) * Nat.choose (n - a) (b - 1) +
        ∑ c ∈ Finset.Icc 1 (n - a - 1), ∑ d ∈ Finset.Icc 1 c,
          w312 (n - a) c d * Nat.choose (a - 1) (b - 1) * Nat.choose (c - d + 1) (b - 1) := by
  rw [w312_def, card_eq_sum_card_fiberwise (f := stripOnesShift)
      (t := catalanAvoid21 3 1 2 (n - a))
      (fun w hw ↦ mem_coe.mpr (stripOnesShift_mem_catalanAvoid21_312 (mem_coe.mp hw))),
    sum_congr rfl fun ρ hρ ↦ card_fiber_stripOnesShift (by omega) hb1 hba han hρ]
  have hm1 : 1 ≤ n - a := by omega
  rw [← add_sum_erase _ _ (replicate_one_mem_catalanAvoid21_312 hm1)]
  have hadj_rep : adjOnes (List.replicate (n - a) 1) + 1 = n - a := by
    have := onesRuns_add_adjOnes (List.replicate (n - a) 1)
    have := onesCount_replicate_one (n - a)
    have hp := onesRuns_replicate_one_append (g := n - a) (v := []) (by simp)
    rw [List.append_nil, ite_eq_right_iff.mpr fun h : n - a = 0 ↦ by omega, onesRuns_nil,
      add_zero] at hp; omega
  rw [hadj_rep, sum_erase_replicate_one_catalanAvoid21_312 hm1]; congr 1
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ ?_
  have hval : ∀ ρ ∈ catalanAvoid21_312_cell (n - a) c d,
      Nat.choose (a - 1) (b - 1) * Nat.choose (adjOnes ρ + 1) (b - 1) =
        Nat.choose (a - 1) (b - 1) * Nat.choose (c - d + 1) (b - 1) := fun ρ hρ ↦ by
    obtain ⟨_, _, _, _⟩ := mem_catalanAvoid21_312_cell_iff.mp hρ
    have := onesRuns_add_adjOnes ρ; rw [show adjOnes ρ + 1 = c - d + 1 by omega]
  rw [sum_congr rfl hval, sum_const, smul_eq_mul, ← w312_def]; ring

/-! ### Trivariate generating function `w(t; x, y)` and functional equation -/

/-- Trivariate generating function `w(t; x, y)` enumerating non-all-ones `31-2`-avoiding Catalan
words by length `n ≥ 2`, ones count `a`, and ones-runs count `b`. -/
noncomputable def w312Trivar (t x y : ℝ) : ℝ :=
  ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.Icc 1 a,
    (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)) * t ^ (n + 2)

theorem w312Trivar_def (t x y : ℝ) :
    w312Trivar t x y = ∑' n : ℕ, (∑ a ∈ Finset.Icc 1 (n + 1), ∑ b ∈ Finset.Icc 1 a,
      (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)) * t ^ (n + 2) := by
  unfold w312Trivar; rfl

/-- Total count of non-all-ones `31-2`-avoiding Catalan words of length `m + 1` is at most
`4 ^ (m + 1)`. -/
theorem sum_w312_le_four_pow_nat (m : ℕ) :
    (∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 a, (w312 (m + 1) a b : ℝ)) ≤ 4 ^ (m + 1) := by
  have hk := c21_312_eq_one_add_sum_w312 (n := m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hk; have := c21_le_four_pow 3 1 2 (m + 1)
  exact_mod_cast (by omega : ∑ a ∈ Icc 1 m, ∑ b ∈ Icc 1 a, w312 (m + 1) a b ≤ 4 ^ (m + 1))

/-- Absolute summability and uniform bound for `w312Trivar t x y` on `|t| < 1 / 16`,
`|x| ≤ 3 / 2`, `|y| ≤ 3 / 2`. -/
theorem summable_and_abs_w312Trivar_le {t x y : ℝ} (ht : |t| < 1 / 16)
    (hx : |x| ≤ 3 / 2) (hy : |y| ≤ 3 / 2) :
    Summable (fun n : ℕ ↦ ‖(∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 a,
        (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)) * t ^ (n + 2)‖) ∧
      |w312Trivar t x y| ≤ 16 * |t| ^ 2 / (1 - 9 * |t|) := by
  have hmaj : HasSum (fun n : ℕ ↦ 16 * |t| ^ 2 * (9 * |t|) ^ n)
      (16 * |t| ^ 2 / (1 - 9 * |t|)) :=
    (div_eq_mul_inv (16 * |t| ^ 2) (1 - 9 * |t|)).symm ▸
      (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have hle : ∀ n : ℕ, ‖(∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 a,
      (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)) * t ^ (n + 2)‖ ≤
      16 * |t| ^ 2 * (9 * |t|) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h1 : ∀ a ∈ Icc 1 (n + 1),
        |∑ b ∈ Icc 1 a, (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)| ≤
          (∑ b ∈ Icc 1 a, (w312 (n + 2) a b : ℝ)) * (9 / 4 : ℝ) ^ n := fun a ha ↦ by
      rw [mem_Icc] at ha; refine (abs_sum_le_sum_abs _ _).trans ?_; rw [sum_mul]
      refine sum_le_sum fun b hb ↦ ?_; rw [mem_Icc] at hb
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow, mul_assoc]
      have hx_b : |x| ^ (a - 1) ≤ (3 / 2 : ℝ) ^ n := (pow_le_pow_left₀ (abs_nonneg x) hx _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      have hy_b : |y| ^ (b - 1) ≤ (3 / 2 : ℝ) ^ n := (pow_le_pow_left₀ (abs_nonneg y) hy _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
      exact mul_le_mul_of_nonneg_left ((mul_le_mul hx_b hy_b (by positivity)
        (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)) (Nat.cast_nonneg _)
    have hin : |∑ a ∈ Icc 1 (n + 1), ∑ b ∈ Icc 1 a,
        (w312 (n + 2) a b : ℝ) * x ^ (a - 1) * y ^ (b - 1)| ≤ 4 ^ (n + 2) * (9 / 4 : ℝ) ^ n :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans <| by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_w312_le_four_pow_nat _) (by positivity))
    have h49 : (4 : ℝ) ^ n * (9 / 4 : ℝ) ^ n = 9 ^ n := by rw [← mul_pow]; norm_num
    refine (mul_le_mul_of_nonneg_right hin (by positivity)).trans_eq ?_
    rw [pow_add (4 : ℝ) n 2, pow_add |t| n 2, mul_pow 9 |t| n]
    linear_combination 16 * |t| ^ 2 * |t| ^ n * h49
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj.summable
  exact ⟨hsn, (w312Trivar_def t x y ▸ Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum hle hmaj.summable).trans hmaj.tsum_eq.le)⟩

end Papers.arxiv_2405_12435
