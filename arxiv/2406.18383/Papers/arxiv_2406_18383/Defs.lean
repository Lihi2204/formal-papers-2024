module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.Combinatorics.Words.Normal
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Core Definitions for Rauzy Complexity and Non-Aligned Block Entropy

Foundational definitions and structural lemmas for binary words and infinite sequences, Rauzy's
forward and backward complexity functions $\beta_\ell, \gamma_\ell, \underline{\beta},
\overline{\beta}, \underline{\gamma}, \overline{\gamma}$, and base-2 Shannon binary and
non-aligned block entropies $h_\ell, \underline{h}, \overline{h}$.

## Main declarations
- `isBoundedUnder_le_of_eventually_le`, `isBoundedUnder_le_of_le`,
  `isBoundedUnder_ge_of_eventually_ge`, `isBoundedUnder_ge_of_ge`,
  `isCoboundedUnder_le_of_eventually_ge`, `isCoboundedUnder_le_of_ge`,
  `isCoboundedUnder_ge_of_eventually_le`, `isCoboundedUnder_ge_of_le`,
  `tendsto_liminf_of_antitone_eventually`, `liminf_le_of_eventually_le_mul`,
  `limsup_le_of_eventually_le_mul`, `liminf_eq_of_tendsto_sub`, `limsup_eq_of_tendsto_sub`:
  `liminf` and `limsup` boundedness, monotonicity, and asymptotic comparison helpers.
- `wordSlice`, `wordSliceOC`, `wordSliceCC`, `wordToBlock`, `blockToWord`:
  contiguous subword slicing and fixed-length binary block conversions.
- `betaMismatchCount`, `gammaMismatchCount`, `rauzyBetaWord`, `rauzyGammaWord`,
  `lowerRauzyBetaLen`, `upperRauzyBetaLen`, `lowerRauzyBeta`, `upperRauzyBeta`,
  `lowerRauzyGammaLen`, `upperRauzyGammaLen`, `lowerRauzyGamma`, `upperRauzyGamma`:
  Rauzy finite-word and infinite-sequence complexity functions, exact $\min$-sum formulas,
  $[0, 1/2]$ range bounds, and antitonicity in block length $\ell$.
- `binaryEntropy`, `negMulLog2`, `log_two_pos`, `binaryEntropyClamped`, `blockFreq`,
  `blockEntropyWord`, `lowerBlockEntropyLen`, `upperBlockEntropyLen`, `lowerBlockEntropy`,
  `upperBlockEntropy`:
  base-2 binary entropy function $\mathfrak{h}$ and non-aligned block entropies.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Section 1:
- Subword slicing, $\beta_\ell, \gamma_\ell$, and $\underline{\beta}, \overline{\beta},
  \underline{\gamma}, \overline{\gamma}$: `wordSlice`, `wordSliceOC`, `wordSliceCC`,
  `rauzyBetaWord`, `rauzyGammaWord`, `lowerRauzyBeta`, `upperRauzyBeta`, `lowerRauzyGamma`,
  `upperRauzyGamma`.
- Occurrence counts $\occ{w}{u}$, non-aligned block entropy $h_\ell, \underline{h}, \overline{h}$,
  and binary entropy $\mathfrak{h}$: `InfiniteWord.wordOccurrenceCount`, `blockFreq`,
  `blockEntropyWord`, `lowerBlockEntropy`, `upperBlockEntropy`, `binaryEntropy`.

## Formalization Notes
See `README.md#formalization-notes` for two statement discrepancies in `arXiv:2406.18383v2`
concerning the unnumbered marginal display on line 548 and the cylinder-measure product formula
on line 1062.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Liminf and Limsup Boundedness Helpers -/

section LimHelpers

/-- Eventual upper bound implies `IsBoundedUnder (· ≤ ·) atTop`. -/
lemma isBoundedUnder_le_of_eventually_le {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, u n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u := ⟨C, h⟩

/-- Global upper bound implies `IsBoundedUnder (· ≤ ·) atTop`. -/
lemma isBoundedUnder_le_of_le {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, u n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop u := ⟨C, eventually_atTop.2 ⟨0, fun n _ ↦ h n⟩⟩

/-- Eventual lower bound implies `IsBoundedUnder (· ≥ ·) atTop`. -/
lemma isBoundedUnder_ge_of_eventually_ge {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, C ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u := ⟨C, h⟩

/-- Global lower bound implies `IsBoundedUnder (· ≥ ·) atTop`. -/
lemma isBoundedUnder_ge_of_ge {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, C ≤ u n) :
    IsBoundedUnder (· ≥ ·) atTop u := ⟨C, eventually_atTop.2 ⟨0, fun n _ ↦ h n⟩⟩

/-- Eventual lower bound implies `IsCoboundedUnder (· ≤ ·) atTop`. -/
lemma isCoboundedUnder_le_of_eventually_ge {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, C ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  (isBoundedUnder_ge_of_eventually_ge h).isCoboundedUnder_le

/-- Global lower bound implies `IsCoboundedUnder (· ≤ ·) atTop`. -/
lemma isCoboundedUnder_le_of_ge {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, C ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop u :=
  (isBoundedUnder_ge_of_ge h).isCoboundedUnder_le

/-- Eventual upper bound implies `IsCoboundedUnder (· ≥ ·) atTop`. -/
lemma isCoboundedUnder_ge_of_eventually_le {u : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ n in atTop, u n ≤ C) :
    IsCoboundedUnder (· ≥ ·) atTop u :=
  (isBoundedUnder_le_of_eventually_le h).isCoboundedUnder_ge

/-- Global upper bound implies `IsCoboundedUnder (· ≥ ·) atTop`. -/
lemma isCoboundedUnder_ge_of_le {u : ℕ → ℝ} {C : ℝ} (h : ∀ n, u n ≤ C) :
    IsCoboundedUnder (· ≥ ·) atTop u :=
  (isBoundedUnder_le_of_le h).isCoboundedUnder_ge

/-- An antitone sequence bounded below converges to its `liminf` at `atTop`. -/
lemma tendsto_liminf_of_antitone_eventually {u : ℕ → ℝ} {N : ℕ} {C : ℝ}
    (hant : ∀ ℓ ≥ N, u (ℓ + 1) ≤ u ℓ) (hbdd : ∀ ℓ ≥ N, C ≤ u ℓ) :
    Tendsto u atTop (nhds (liminf u atTop)) := by
  have hmono : ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → u n ≤ u m := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih => exact (hant k (hm.trans hmk)).trans ih
  have hub : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_le_of_eventually_le
      (eventually_atTop.2 ⟨N, fun k hk ↦ hmono (m := N) (n := k) le_rfl hk⟩)
  have hlb : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_ge_of_eventually_ge (eventually_atTop.2 ⟨N, hbdd⟩)
  have hle_sup : limsup u atTop ≤ liminf u atTop := by
    refine le_liminf_of_le hub.isCoboundedUnder_ge ?_
    exact eventually_atTop.2 ⟨N, fun k hk ↦
      limsup_le_of_le hlb.isCoboundedUnder_le
        (eventually_atTop.2 ⟨k, fun j hkj ↦ hmono (m := k) (n := j) hk hkj⟩)⟩
  exact tendsto_of_liminf_eq_limsup rfl (le_antisymm hle_sup (liminf_le_limsup hub hlb)) hub hlb

private lemma eventually_le_add_of_le_mul {u v r : ℕ → ℝ} {C ε : ℝ}
    (hv0 : ∀ n, 0 ≤ v n) (hvC : ∀ n, v n ≤ C)
    (hr : Tendsto r atTop (nhds 1)) (huv : ∀ᶠ n in atTop, u n ≤ v n * r n) (hε : 0 < ε) :
    ∀ᶠ n in atTop, u n ≤ v n + ε := by
  have hC0 : 0 ≤ C := (hv0 0).trans (hvC 0)
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have hr_ev : ∀ᶠ n in atTop, r n < 1 + ε / (C + 1) :=
    hr.eventually (gt_mem_nhds (by linarith))
  filter_upwards [huv, hr_ev] with n hn hrn
  have hmul : v n * r n ≤ v n * (1 + ε / (C + 1)) :=
    mul_le_mul_of_nonneg_left hrn.le (hv0 n)
  have hstep : v n * (ε / (C + 1)) ≤ C * (ε / (C + 1)) :=
    mul_le_mul_of_nonneg_right (hvC n) hδ.le
  have hstep2 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Comparing `liminf` under an eventual multiplicative factor converging to `1`. -/
lemma liminf_le_of_eventually_le_mul {u v r : ℕ → ℝ} {C : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n) (hvC : ∀ n, v n ≤ C)
    (hr : Tendsto r atTop (nhds 1)) (huv : ∀ᶠ n in atTop, u n ≤ v n * r n) :
    liminf u atTop ≤ liminf v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_le_add_of_le_mul hv0 hvC hr huv hε
  calc liminf u atTop
      ≤ liminf (fun n ↦ v n + ε) atTop :=
        liminf_le_liminf hev
          (isBoundedUnder_ge_of_ge hu0)
          (isCoboundedUnder_ge_of_eventually_le (C := C + ε)
            (hev.mono fun n hn ↦ by linarith [hvC n]))
    _ = liminf v atTop + ε :=
        liminf_add_const atTop v ε (isCoboundedUnder_ge_of_le hvC) (isBoundedUnder_ge_of_ge hv0)

/-- Comparing `limsup` under an eventual multiplicative factor converging to `1`. -/
lemma limsup_le_of_eventually_le_mul {u v r : ℕ → ℝ} {C : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n) (hvC : ∀ n, v n ≤ C)
    (hr : Tendsto r atTop (nhds 1)) (huv : ∀ᶠ n in atTop, u n ≤ v n * r n) :
    limsup u atTop ≤ limsup v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_le_add_of_le_mul hv0 hvC hr huv hε
  calc limsup u atTop
      ≤ limsup (fun n ↦ v n + ε) atTop :=
        limsup_le_limsup hev (isCoboundedUnder_le_of_ge hu0)
          (isBoundedUnder_le_of_le (C := C + ε) fun n ↦ by linarith [hvC n])
    _ = limsup v atTop + ε :=
        limsup_add_const atTop v ε (isBoundedUnder_le_of_le hvC) (isCoboundedUnder_le_of_ge hv0)

/-- Asymptotic equivalence of sequences bounded in `[0, C]` gives equal `liminf`s. -/
lemma liminf_eq_of_tendsto_sub {u v : ℕ → ℝ} {C : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (huC : ∀ n, u n ≤ C) (hv0 : ∀ n, 0 ≤ v n) (hvC : ∀ n, v n ≤ C)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (nhds 0)) :
    liminf u atTop = liminf v atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, (∀ n, 0 ≤ a n) → (∀ n, a n ≤ C) → (∀ n, 0 ≤ b n) →
      (∀ n, b n ≤ C) → Tendsto (fun n ↦ a n - b n) atTop (nhds 0) →
      liminf a atTop ≤ liminf b atTop := by
    intro a b ha0 haC hb0 hbC hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, a n ≤ b n + ε := by
      filter_upwards [hab.eventually (gt_mem_nhds hε)] with n hn
      linarith
    calc liminf a atTop
        ≤ liminf (fun n ↦ b n + ε) atTop :=
          liminf_le_liminf hev
            (isBoundedUnder_ge_of_ge ha0)
            (isCoboundedUnder_ge_of_le (C := C + ε) fun n ↦ by linarith [hbC n])
      _ = liminf b atTop + ε :=
          liminf_add_const atTop b ε (isCoboundedUnder_ge_of_le hbC) (isBoundedUnder_ge_of_ge hb0)
  have hdiff' : Tendsto (fun n ↦ v n - u n) atTop (nhds 0) := by
    simpa using hdiff.neg
  exact le_antisymm (hle hu0 huC hv0 hvC hdiff) (hle hv0 hvC hu0 huC hdiff')

/-- Asymptotic equivalence of sequences bounded in `[0, C]` gives equal `limsup`s. -/
lemma limsup_eq_of_tendsto_sub {u v : ℕ → ℝ} {C : ℝ}
    (hu0 : ∀ n, 0 ≤ u n) (huC : ∀ n, u n ≤ C) (hv0 : ∀ n, 0 ≤ v n) (hvC : ∀ n, v n ≤ C)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (nhds 0)) :
    limsup u atTop = limsup v atTop := by
  have hle : ∀ {a b : ℕ → ℝ}, (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → (∀ n, b n ≤ C) →
      Tendsto (fun n ↦ a n - b n) atTop (nhds 0) → limsup a atTop ≤ limsup b atTop := by
    intro a b ha0 hb0 hbC hab
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, a n ≤ b n + ε := by
      filter_upwards [hab.eventually (gt_mem_nhds hε)] with n hn
      linarith
    calc limsup a atTop
        ≤ limsup (fun n ↦ b n + ε) atTop :=
          limsup_le_limsup hev (isCoboundedUnder_le_of_ge ha0)
            (isBoundedUnder_le_of_le (C := C + ε) fun n ↦ by linarith [hbC n])
      _ = limsup b atTop + ε :=
          limsup_add_const atTop b ε (isBoundedUnder_le_of_le hbC) (isCoboundedUnder_le_of_ge hb0)
  have hdiff' : Tendsto (fun n ↦ v n - u n) atTop (nhds 0) := by
    simpa using hdiff.neg
  exact le_antisymm (hle hu0 hv0 hvC hdiff) (hle hv0 hu0 huC hdiff')

end LimHelpers

/-! ### 2. Subword Slicing, Fixed-Length Blocks, and Occurrence Counts -/

section WordsAndOccurrences

/-- Half-open subword slice `w[i : j) = (w.drop i).take (j - i)` of a binary word `w`. -/
def wordSlice (w : List Bool) (i j : ℕ) : List Bool :=
  (w.drop i).take (j - i)

lemma wordSlice_def (w : List Bool) (i j : ℕ) :
    wordSlice w i j = (w.drop i).take (j - i) := rfl

/-- Open-closed subword slice `w(i : j] = w[i + 1 : j + 1)` of a binary word `w`. -/
def wordSliceOC (w : List Bool) (i j : ℕ) : List Bool :=
  wordSlice w (i + 1) (j + 1)

lemma wordSliceOC_def (w : List Bool) (i j : ℕ) :
    wordSliceOC w i j = wordSlice w (i + 1) (j + 1) := rfl

/-- Closed subword slice `w[i : j] = w[i : j + 1)` of a binary word `w`. -/
def wordSliceCC (w : List Bool) (i j : ℕ) : List Bool :=
  wordSlice w i (j + 1)

lemma wordSliceCC_def (w : List Bool) (i j : ℕ) :
    wordSliceCC w i j = wordSlice w i (j + 1) := rfl

/-- Length of `wordSlice w i j` when `j ≤ w.length`. -/
@[simp]
lemma wordSlice_length {w : List Bool} {i j : ℕ} (hj : j ≤ w.length) :
    (wordSlice w i j).length = j - i := by
  simp only [wordSlice, List.length_take, List.length_drop]
  omega

/-- Full-range slice `wordSlice w 0 w.length` equals `w`. -/
@[simp]
lemma wordSlice_zero_length (w : List Bool) : wordSlice w 0 w.length = w := by
  simp [wordSlice]

/-- Slicing an infinite-word prefix `List.infPrefix x n` yields `List.infSlice x i (j - i)`. -/
lemma wordSlice_infPrefix (x : ℕ → Bool) {i j n : ℕ} (hj : j ≤ n) :
    wordSlice (List.infPrefix x n) i j = List.infSlice x i (j - i) := by
  simp only [wordSlice, List.infPrefix_drop, List.infSlice_take]
  congr 1
  omega

/-- Element access in `wordSlice w i j`. -/
lemma getElem_wordSlice {w : List Bool} {i j k : ℕ} (hk : k < (wordSlice w i j).length) :
    (wordSlice w i j)[k] = w[i + k]'(by
      simp only [wordSlice, List.length_take, List.length_drop] at hk
      omega) := by
  simp only [wordSlice, List.getElem_take, List.getElem_drop]

/-- Extract the length-`ℓ` block starting at index `i` in `w` (defaulting to `false` out of
bounds). -/
def wordToBlock {ℓ : ℕ} (w : List Bool) (i : ℕ) : Fin ℓ → Bool :=
  fun k ↦ w.getD (i + k.1) false

lemma wordToBlock_def {ℓ : ℕ} (w : List Bool) (i : ℕ) :
    wordToBlock (ℓ := ℓ) w i = fun k ↦ w.getD (i + k.1) false := rfl

/-- Convert a length-`ℓ` binary tuple `a : Fin ℓ → Bool` into `List Bool`. -/
def blockToWord {ℓ : ℕ} (a : Fin ℓ → Bool) : List Bool :=
  List.ofFn a

lemma blockToWord_def {ℓ : ℕ} (a : Fin ℓ → Bool) :
    blockToWord a = List.ofFn a := rfl

/-- Length of `blockToWord a` is `ℓ`. -/
@[simp]
lemma blockToWord_length {ℓ : ℕ} (a : Fin ℓ → Bool) : (blockToWord a).length = ℓ :=
  List.length_ofFn

/-- `blockToWord` is injective on `Fin ℓ → Bool`. -/
lemma blockToWord_injective (ℓ : ℕ) : Function.Injective (@blockToWord ℓ) := by
  intro a b h
  funext k
  have hk := congrArg (fun l : List Bool ↦ l[k.1]?) h
  simpa [blockToWord] using hk

private lemma getD_bool_eq_getElem {w : List Bool} {k : ℕ} (hk : k < w.length) :
    w.getD k false = w[k]'hk := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- When `i + ℓ ≤ w.length`, `blockToWord (wordToBlock w i)` equals `wordSlice w i (i + ℓ)`. -/
lemma blockToWord_wordToBlock {w : List Bool} {i ℓ : ℕ} (h : i + ℓ ≤ w.length) :
    blockToWord (wordToBlock (ℓ := ℓ) w i) = wordSlice w i (i + ℓ) := by
  refine List.ext_getElem (by simp [wordSlice_length h]) fun k hk1 hk2 ↦ ?_
  have hk_lt : k < ℓ := by simpa using hk1
  rw [getElem_wordSlice hk2]
  simp only [blockToWord, List.getElem_ofFn, wordToBlock]
  exact getD_bool_eq_getElem (by omega)

/-- `wordToBlock (blockToWord a) 0 = a`. -/
@[simp]
lemma wordToBlock_blockToWord {ℓ : ℕ} (a : Fin ℓ → Bool) :
    wordToBlock (blockToWord a) 0 = a := by
  funext k
  simp [wordToBlock, blockToWord, List.getD_eq_getElem?_getD]

/-- For a nonempty pattern `u` (`1 ≤ u.length`), `InfiniteWord.wordOccurrenceCount u w` counts
offsets `i < w.length + 1 - u.length` where `wordSlice w i (i + u.length) = u`. -/
lemma occ_eq_card_filter {u w : List Bool} (hu : 1 ≤ u.length) :
    InfiniteWord.wordOccurrenceCount u w =
      ((Finset.range (w.length + 1 - u.length)).filter fun i ↦
        wordSlice w i (i + u.length) = u).card := by
  rw [InfiniteWord.wordOccurrenceCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, wordSlice, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨_, hi2, hi3⟩
    exact ⟨by omega, hi3⟩
  · rintro ⟨hi1, hi2⟩
    exact ⟨by omega, by omega, hi2⟩

/-- Upper bound `occ(w, u) ≤ |w| + 1 - |u|` for nonempty `u`. -/
lemma occ_le_sub {u w : List Bool} (hu : 1 ≤ u.length) :
    InfiniteWord.wordOccurrenceCount u w ≤ w.length + 1 - u.length := by
  rw [occ_eq_card_filter hu]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Occurrence count of `blockToWord a` (`1 ≤ ℓ`) in `w` expressed via `wordToBlock`. -/
lemma occ_blockToWord_eq_card_filter {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a : Fin ℓ → Bool) (w : List Bool) :
    InfiniteWord.wordOccurrenceCount (blockToWord a) w =
      ((Finset.range (w.length + 1 - ℓ)).filter fun i ↦ wordToBlock w i = a).card := by
  rw [occ_eq_card_filter (by simpa using hℓ), blockToWord_length]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hi ↦ ?_
  have hlen : i + ℓ ≤ w.length := by omega
  rw [← blockToWord_wordToBlock hlen]
  exact (blockToWord_injective ℓ).eq_iff

/-- Sum of occurrence counts of all blocks of length `ℓ ≥ 1` in `w` equals `|w| + 1 - ℓ`. -/
lemma sum_occ_blockToWord {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (w : List Bool) :
    ∑ a : Fin ℓ → Bool, InfiniteWord.wordOccurrenceCount (blockToWord a) w =
      w.length + 1 - ℓ := by
  simp_rw [occ_blockToWord_eq_card_filter hℓ _ w]
  have hpart : (Finset.range (w.length + 1 - ℓ)).card =
      ∑ a : Fin ℓ → Bool, ((Finset.range (w.length + 1 - ℓ)).filter fun i ↦
        wordToBlock w i = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := wordToBlock w) (t := Finset.univ)]
    intro _ _
    exact Finset.mem_univ _
  simpa using hpart.symm

/-- Occurrence counts of a nonempty word `u` in `wordSlice w i j` (`i ≤ j ≤ w.length`) differ
from `occ(w, u)` by at most `i + (w.length - j)`. -/
lemma occ_wordSlice_bounds {u w : List Bool} (hu : 1 ≤ u.length) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ w.length) :
    InfiniteWord.wordOccurrenceCount u (wordSlice w i j) ≤
        InfiniteWord.wordOccurrenceCount u w ∧
      InfiniteWord.wordOccurrenceCount u w ≤
        InfiniteWord.wordOccurrenceCount u (wordSlice w i j) + i + (w.length - j) := by
  have hslice_eq : ∀ r : ℕ, r + u.length ≤ j - i →
      wordSlice (wordSlice w i j) r (r + u.length) = wordSlice w (i + r) (i + r + u.length) := by
    intro r hr
    refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
    · rw [wordSlice_length (by rw [wordSlice_length hj]; exact hr),
        wordSlice_length (by omega)]
      omega
    · have hk_lt : k < u.length := by
        rw [wordSlice_length (by rw [wordSlice_length hj]; exact hr)] at hk1
        omega
      rw [getElem_wordSlice hk1, getElem_wordSlice, getElem_wordSlice hk2]
      congr 1
      omega
  rw [occ_eq_card_filter hu, occ_eq_card_filter hu, wordSlice_length hj]
  set S_sub := (Finset.range (j - i + 1 - u.length)).filter
    fun r ↦ wordSlice (wordSlice w i j) r (r + u.length) = u
  set S_all := (Finset.range (w.length + 1 - u.length)).filter
    fun m ↦ wordSlice w m (m + u.length) = u
  have himg_sub : S_sub.image (fun r ↦ i + r) ⊆ S_all := by
    intro m hm
    rcases Finset.mem_image.1 hm with ⟨r, hr, rfl⟩
    simp only [S_sub, Finset.mem_filter, Finset.mem_range] at hr
    have hr_le : r + u.length ≤ j - i := by omega
    simp only [S_all, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (hslice_eq r hr_le).symm.trans hr.2⟩
  have hcard_img : (S_sub.image (fun r ↦ i + r)).card = S_sub.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ Nat.add_left_cancel h
  refine ⟨?_, ?_⟩
  · exact hcard_img ▸ Finset.card_le_card himg_sub
  · by_cases hlen : u.length ≤ j - i
    · have hcompl : S_all ⊆ S_sub.image (fun r ↦ i + r) ∪
          (Finset.range i ∪ Finset.Ico (j + 1 - u.length) (w.length + 1 - u.length)) := by
        intro m hm
        simp only [S_all, Finset.mem_filter, Finset.mem_range] at hm
        by_cases hmi : m < i
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.2 hmi))
        · by_cases hmj : m < j + 1 - u.length
          · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨m - i, ?_, by omega⟩)
            simp only [S_sub, Finset.mem_filter, Finset.mem_range]
            have hle : (m - i) + u.length ≤ j - i := by omega
            refine ⟨by omega, ?_⟩
            rw [hslice_eq (m - i) hle, show i + (m - i) = m by omega]
            exact hm.2
          · exact Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, hm.1⟩))
      calc S_all.card
          ≤ (S_sub.image (fun r ↦ i + r) ∪
              (Finset.range i ∪ Finset.Ico (j + 1 - u.length) (w.length + 1 - u.length))).card :=
            Finset.card_le_card hcompl
        _ ≤ (S_sub.image (fun r ↦ i + r)).card +
              (Finset.range i ∪ Finset.Ico (j + 1 - u.length) (w.length + 1 - u.length)).card :=
            Finset.card_union_le _ _
        _ ≤ S_sub.card + (Finset.range i).card +
              (Finset.Ico (j + 1 - u.length) (w.length + 1 - u.length)).card := by
            rw [hcard_img, add_assoc]
            exact Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ S_sub.card + i + (w.length - j) := by
            simp only [Finset.card_range, Nat.card_Ico]
            omega
    · have h1 : S_all.card ≤ w.length + 1 - u.length :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      omega

end WordsAndOccurrences

/-! ### 3. Rauzy Complexity Functions -/

section RauzyFunctions

/-- Number of backward-prediction mismatches `w[i] ≠ f(w(i : i + ℓ])` for `0 ≤ i < |w| - ℓ`. -/
def betaMismatchCount (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) : ℕ :=
  ((Finset.range (w.length - ℓ)).filter fun i ↦
    w.getD i false ≠ f (wordToBlock w (i + 1))).card

lemma betaMismatchCount_def (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    betaMismatchCount w ℓ f =
      ((Finset.range (w.length - ℓ)).filter fun i ↦
        w.getD i false ≠ f (wordToBlock w (i + 1))).card := rfl

/-- Number of forward-prediction mismatches `w[i] ≠ f(w[i - ℓ : i))` for `ℓ ≤ i < |w|`. -/
def gammaMismatchCount (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) : ℕ :=
  ((Finset.Ico ℓ w.length).filter fun i ↦
    w.getD i false ≠ f (wordToBlock w (i - ℓ))).card

lemma gammaMismatchCount_def (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    gammaMismatchCount w ℓ f =
      ((Finset.Ico ℓ w.length).filter fun i ↦
        w.getD i false ≠ f (wordToBlock w (i - ℓ))).card := rfl

/-- Finite-word Rauzy complexity $\beta_\ell(w)$. -/
def rauzyBetaWord (w : List Bool) (ℓ : ℕ) : ℝ :=
  ((Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) : ℕ) : ℝ) /
    ((w.length - ℓ : ℕ) : ℝ)

lemma rauzyBetaWord_def (w : List Bool) (ℓ : ℕ) :
    rauzyBetaWord w ℓ =
      ((Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) : ℕ) : ℝ) /
        ((w.length - ℓ : ℕ) : ℝ) := rfl

/-- Finite-word Rauzy complexity $\gamma_\ell(w)$. -/
def rauzyGammaWord (w : List Bool) (ℓ : ℕ) : ℝ :=
  ((Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) : ℕ) : ℝ) /
    ((w.length - ℓ : ℕ) : ℝ)

lemma rauzyGammaWord_def (w : List Bool) (ℓ : ℕ) :
    rauzyGammaWord w ℓ =
      ((Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) : ℕ) : ℝ) /
        ((w.length - ℓ : ℕ) : ℝ) := rfl

/-- Reindexed expression for `gammaMismatchCount w ℓ f` over `j ∈ range (|w| - ℓ)`. -/
lemma gammaMismatchCount_eq_range (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    gammaMismatchCount w ℓ f =
      ((Finset.range (w.length - ℓ)).filter fun j ↦
        w.getD (j + ℓ) false ≠ f (wordToBlock w j)).card := by
  rw [gammaMismatchCount]
  refine Finset.card_bij (fun i _ ↦ i - ℓ) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hi ⊢
    rcases hi with ⟨⟨hℓi, hiw⟩, hne⟩
    refine ⟨by omega, ?_⟩
    simpa [Nat.sub_add_cancel hℓi] using hne
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨j + ℓ, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩,
      Nat.add_sub_cancel j ℓ⟩
    simpa [Nat.add_sub_cancel] using hj.2

/-- Exact block-wise decomposition of `gammaMismatchCount w ℓ f` in terms of `occ(w, a ++ [b])`. -/
lemma gammaMismatchCount_eq_sum (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    gammaMismatchCount w ℓ f =
      ∑ a : Fin ℓ → Bool,
        InfiniteWord.wordOccurrenceCount (blockToWord a ++ [!(f a)]) w := by
  rw [gammaMismatchCount_eq_range]
  have hocc : ∀ a : Fin ℓ → Bool,
      InfiniteWord.wordOccurrenceCount (blockToWord a ++ [!(f a)]) w =
        ((Finset.range (w.length - ℓ)).filter fun j ↦
          wordToBlock w j = a ∧ w.getD (j + ℓ) false ≠ f a).card := by
    intro a
    rw [occ_eq_card_filter (by simp)]
    simp only [List.length_append, blockToWord_length, List.length_singleton,
      show w.length + 1 - (ℓ + 1) = w.length - ℓ by omega]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj ↦ ?_
    have hj_len : j + (ℓ + 1) ≤ w.length := by omega
    have hsplit : wordSlice w j (j + (ℓ + 1)) =
        wordSlice w j (j + ℓ) ++ [w[j + ℓ]'(by omega)] := by
      refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
      · simp [wordSlice_length hj_len, wordSlice_length (by omega : j + ℓ ≤ w.length)]
      · rw [getElem_wordSlice hk1]
        have hk_lt : k < ℓ + 1 := by simpa [wordSlice_length hj_len] using hk1
        by_cases hkl : k < ℓ
        · rw [List.getElem_append_left
              (by simp [wordSlice_length (by omega : j + ℓ ≤ w.length), hkl]),
            getElem_wordSlice]
        · have hk_eq : k = ℓ := by omega
          rw [List.getElem_append_right
            (by simp [wordSlice_length (by omega : j + ℓ ≤ w.length)]; omega)]
          simp [wordSlice_length (by omega : j + ℓ ≤ w.length), hk_eq]
    rw [hsplit, ← blockToWord_wordToBlock (by omega : j + ℓ ≤ w.length)]
    have hget : w.getD (j + ℓ) false = w[j + ℓ]'(by omega) :=
      getD_bool_eq_getElem (by omega)
    rw [hget]
    constructor
    · intro h
      have happ := List.append_inj h (by simp)
      refine ⟨blockToWord_injective ℓ happ.1, ?_⟩
      have hb := List.singleton_inj.1 happ.2
      cases hval : w[j + ℓ]'(by omega) <;> cases hfa : f a <;> simp [hval, hfa] at hb ⊢
    · rintro ⟨rfl, hne⟩
      congr 1
      cases hval : w[j + ℓ]'(by omega) <;> cases hfa : f (wordToBlock w j) <;>
        simp [hval, hfa] at hne ⊢
  simp_rw [hocc]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
    simp only [Finset.mem_filter] at hj1 hj2
    exact hab (hj1.2.1.symm.trans hj2.2.1))]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hne⟩
    exact ⟨wordToBlock w j, hj, rfl, hne⟩
  · rintro ⟨a, hj, rfl, hne⟩
    exact ⟨hj, hne⟩

/-- Exact block-wise decomposition of `betaMismatchCount w ℓ f` in terms of `occ(w, b :: a)`. -/
lemma betaMismatchCount_eq_sum (w : List Bool) (ℓ : ℕ) (f : (Fin ℓ → Bool) → Bool) :
    betaMismatchCount w ℓ f =
      ∑ a : Fin ℓ → Bool,
        InfiniteWord.wordOccurrenceCount ((!(f a)) :: blockToWord a) w := by
  rw [betaMismatchCount]
  have hocc : ∀ a : Fin ℓ → Bool,
      InfiniteWord.wordOccurrenceCount ((!(f a)) :: blockToWord a) w =
        ((Finset.range (w.length - ℓ)).filter fun j ↦
          wordToBlock w (j + 1) = a ∧ w.getD j false ≠ f a).card := by
    intro a
    rw [occ_eq_card_filter (by simp)]
    simp only [List.length_cons, blockToWord_length,
      show w.length + 1 - (ℓ + 1) = w.length - ℓ by omega]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj ↦ ?_
    have hj_len : j + (ℓ + 1) ≤ w.length := by omega
    have hsplit : wordSlice w j (j + (ℓ + 1)) =
        (w[j]'(by omega)) :: wordSlice w (j + 1) (j + 1 + ℓ) := by
      refine List.ext_getElem ?_ fun k hk1 hk2 ↦ ?_
      · simp [wordSlice_length hj_len, wordSlice_length (by omega : j + 1 + ℓ ≤ w.length)]
      · rw [getElem_wordSlice hk1]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [List.getElem_cons_succ]
          rw [getElem_wordSlice]
          congr 1
          omega
    rw [hsplit, ← blockToWord_wordToBlock (by omega : j + 1 + ℓ ≤ w.length), List.cons.injEq,
      (blockToWord_injective ℓ).eq_iff, and_comm]
    refine and_congr_right fun _ ↦ ?_
    have hget : w.getD j false = w[j]'(by omega) :=
      getD_bool_eq_getElem (by omega)
    rw [hget]
    cases w[j]'(by omega) <;> cases f a <;> simp
  simp_rw [hocc]
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
    simp only [Finset.mem_filter] at hj1 hj2
    exact hab (hj1.2.1.symm.trans hj2.2.1))]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hne⟩
    exact ⟨wordToBlock w (j + 1), hj, rfl, hne⟩
  · rintro ⟨a, hj, rfl, hne⟩
    exact ⟨hj, hne⟩

/-- Closed-form minimum of `gammaMismatchCount w ℓ` over all predictors `f`. -/
lemma min_gammaMismatchCount_eq_sum_min (w : List Bool) (ℓ : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) =
      ∑ a : Fin ℓ → Bool,
        min (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [false]) w)
          (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [true]) w) := by
  classical
  refine le_antisymm ?_ ?_
  · let f₀ : (Fin ℓ → Bool) → Bool := fun a ↦
      decide (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [false]) w <
        InfiniteWord.wordOccurrenceCount (blockToWord a ++ [true]) w)
    refine (Finset.inf'_le (f := gammaMismatchCount w ℓ) (Finset.mem_univ f₀)).trans ?_
    rw [gammaMismatchCount_eq_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hlt : InfiniteWord.wordOccurrenceCount (blockToWord a ++ [false]) w <
        InfiniteWord.wordOccurrenceCount (blockToWord a ++ [true]) w
    · simp [f₀, hlt, min_eq_left hlt.le]
    · simp [f₀, hlt, min_eq_right (not_lt.1 hlt)]
  · refine Finset.le_inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) fun f _ ↦ ?_
    rw [gammaMismatchCount_eq_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    cases f a <;> simp

/-- Closed-form minimum of `betaMismatchCount w ℓ` over all predictors `f`. -/
lemma min_betaMismatchCount_eq_sum_min (w : List Bool) (ℓ : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) =
      ∑ a : Fin ℓ → Bool,
        min (InfiniteWord.wordOccurrenceCount (false :: blockToWord a) w)
          (InfiniteWord.wordOccurrenceCount (true :: blockToWord a) w) := by
  classical
  refine le_antisymm ?_ ?_
  · let f₀ : (Fin ℓ → Bool) → Bool := fun a ↦
      decide (InfiniteWord.wordOccurrenceCount (false :: blockToWord a) w <
        InfiniteWord.wordOccurrenceCount (true :: blockToWord a) w)
    refine (Finset.inf'_le (f := betaMismatchCount w ℓ) (Finset.mem_univ f₀)).trans ?_
    rw [betaMismatchCount_eq_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hlt : InfiniteWord.wordOccurrenceCount (false :: blockToWord a) w <
        InfiniteWord.wordOccurrenceCount (true :: blockToWord a) w
    · simp [f₀, hlt, min_eq_left hlt.le]
    · simp [f₀, hlt, min_eq_right (not_lt.1 hlt)]
  · refine Finset.le_inf' Finset.univ_nonempty (betaMismatchCount w ℓ) fun f _ ↦ ?_
    rw [betaMismatchCount_eq_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    cases f a <;> simp

/-- Exact formula for `rauzyGammaWord w ℓ` as a normalized sum of minima. -/
lemma rauzyGammaWord_eq_sum_min (w : List Bool) (ℓ : ℕ) :
    rauzyGammaWord w ℓ =
      (∑ a : Fin ℓ → Bool,
        (min (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [false]) w)
          (InfiniteWord.wordOccurrenceCount (blockToWord a ++ [true]) w) : ℝ)) /
        ((w.length - ℓ : ℕ) : ℝ) := by
  rw [rauzyGammaWord, min_gammaMismatchCount_eq_sum_min]
  push_cast
  rfl

/-- Exact formula for `rauzyBetaWord w ℓ` as a normalized sum of minima. -/
lemma rauzyBetaWord_eq_sum_min (w : List Bool) (ℓ : ℕ) :
    rauzyBetaWord w ℓ =
      (∑ a : Fin ℓ → Bool,
        (min (InfiniteWord.wordOccurrenceCount (false :: blockToWord a) w)
          (InfiniteWord.wordOccurrenceCount (true :: blockToWord a) w) : ℝ)) /
        ((w.length - ℓ : ℕ) : ℝ) := by
  rw [rauzyBetaWord, min_betaMismatchCount_eq_sum_min]
  push_cast
  rfl

/-- Nonnegativity of `rauzyBetaWord`. -/
lemma rauzyBetaWord_nonneg (w : List Bool) (ℓ : ℕ) : 0 ≤ rauzyBetaWord w ℓ := by
  rw [rauzyBetaWord]; positivity

/-- Nonnegativity of `rauzyGammaWord`. -/
lemma rauzyGammaWord_nonneg (w : List Bool) (ℓ : ℕ) : 0 ≤ rauzyGammaWord w ℓ := by
  rw [rauzyGammaWord]; positivity

/-- Upper bound `rauzyBetaWord w ℓ ≤ 1 / 2`. -/
lemma rauzyBetaWord_le_half (w : List Bool) (ℓ : ℕ) : rauzyBetaWord w ℓ ≤ 1 / 2 := by
  rw [rauzyBetaWord]
  by_cases hlen : w.length ≤ ℓ
  · have h0 : w.length - ℓ = 0 := by omega
    simp [h0]
  · have hpos : (0 : ℝ) < ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_le_div_iff₀ hpos zero_lt_two]
    have hsum : betaMismatchCount w ℓ (fun _ ↦ false) + betaMismatchCount w ℓ (fun _ ↦ true) =
        w.length - ℓ := by
      simp only [betaMismatchCount, List.getD_eq_getElem?_getD]
      have hdisj : Disjoint
          ((Finset.range (w.length - ℓ)).filter fun i ↦ w[i]?.getD false ≠ false)
          ((Finset.range (w.length - ℓ)).filter fun i ↦ w[i]?.getD false ≠ true) :=
        Finset.disjoint_left.2 fun i hi1 hi2 ↦ by
          simp only [Finset.mem_filter] at hi1 hi2
          cases h : w[i]?.getD false <;> simp [h] at hi1 hi2
      have hunion :
          ((Finset.range (w.length - ℓ)).filter fun i ↦ w[i]?.getD false ≠ false) ∪
          ((Finset.range (w.length - ℓ)).filter fun i ↦ w[i]?.getD false ≠ true) =
            Finset.range (w.length - ℓ) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hi; cases w[i]?.getD false <;> simp [hi]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have h1 : Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) ≤
        betaMismatchCount w ℓ (fun _ ↦ false) := Finset.inf'_le _ (Finset.mem_univ _)
    have h2 : Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) ≤
        betaMismatchCount w ℓ (fun _ ↦ true) := Finset.inf'_le _ (Finset.mem_univ _)
    have hnat : 2 * Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) ≤
        w.length - ℓ := by omega
    have hcast : ((2 * Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) : ℕ) : ℝ) ≤
        ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_le.2 hnat
    push_cast at hcast
    linarith

/-- Upper bound `rauzyGammaWord w ℓ ≤ 1 / 2`. -/
lemma rauzyGammaWord_le_half (w : List Bool) (ℓ : ℕ) : rauzyGammaWord w ℓ ≤ 1 / 2 := by
  rw [rauzyGammaWord]
  by_cases hlen : w.length ≤ ℓ
  · have h0 : w.length - ℓ = 0 := by omega
    simp [h0]
  · have hpos : (0 : ℝ) < ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    rw [div_le_div_iff₀ hpos zero_lt_two]
    have hsum : gammaMismatchCount w ℓ (fun _ ↦ false) + gammaMismatchCount w ℓ (fun _ ↦ true) =
        w.length - ℓ := by
      simp only [gammaMismatchCount_eq_range, List.getD_eq_getElem?_getD]
      have hdisj : Disjoint
          ((Finset.range (w.length - ℓ)).filter fun j ↦ w[j + ℓ]?.getD false ≠ false)
          ((Finset.range (w.length - ℓ)).filter fun j ↦ w[j + ℓ]?.getD false ≠ true) :=
        Finset.disjoint_left.2 fun j hj1 hj2 ↦ by
          simp only [Finset.mem_filter] at hj1 hj2
          cases h : w[j + ℓ]?.getD false <;> simp [h] at hj1 hj2
      have hunion :
          ((Finset.range (w.length - ℓ)).filter fun j ↦ w[j + ℓ]?.getD false ≠ false) ∪
          ((Finset.range (w.length - ℓ)).filter fun j ↦ w[j + ℓ]?.getD false ≠ true) =
            Finset.range (w.length - ℓ) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hj; cases w[j + ℓ]?.getD false <;> simp [hj]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have h1 : Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) ≤
        gammaMismatchCount w ℓ (fun _ ↦ false) := Finset.inf'_le _ (Finset.mem_univ _)
    have h2 : Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) ≤
        gammaMismatchCount w ℓ (fun _ ↦ true) := Finset.inf'_le _ (Finset.mem_univ _)
    have hnat : 2 * Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) ≤
        w.length - ℓ := by omega
    have hcast : ((2 * Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) : ℕ) : ℝ) ≤
        ((w.length - ℓ : ℕ) : ℝ) := Nat.cast_le.2 hnat
    push_cast at hcast
    linarith

/-- Lower length-`ℓ` Rauzy complexity $\underline{\beta}_\ell(x)$. -/
def lowerRauzyBetaLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  liminf (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop

lemma lowerRauzyBetaLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    lowerRauzyBetaLen ℓ x = liminf (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Upper length-`ℓ` Rauzy complexity $\overline{\beta}_\ell(x)$. -/
def upperRauzyBetaLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  limsup (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop

lemma upperRauzyBetaLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    upperRauzyBetaLen ℓ x = limsup (fun n : ℕ ↦ rauzyBetaWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Lower length-`ℓ` Rauzy complexity $\underline{\gamma}_\ell(x)$. -/
def lowerRauzyGammaLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  liminf (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop

lemma lowerRauzyGammaLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    lowerRauzyGammaLen ℓ x = liminf (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Upper length-`ℓ` Rauzy complexity $\overline{\gamma}_\ell(x)$. -/
def upperRauzyGammaLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  limsup (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop

lemma upperRauzyGammaLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    upperRauzyGammaLen ℓ x = limsup (fun n : ℕ ↦ rauzyGammaWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Lower Rauzy complexity
$\underline{\beta}(x) = \lim_{\ell \to \infty} \underline{\beta}_\ell(x)$. -/
def lowerRauzyBeta (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ lowerRauzyBetaLen ℓ x) atTop

lemma lowerRauzyBeta_def (x : ℕ → Bool) :
    lowerRauzyBeta x = liminf (fun ℓ : ℕ ↦ lowerRauzyBetaLen ℓ x) atTop := rfl

/-- Upper Rauzy complexity
$\overline{\beta}(x) = \lim_{\ell \to \infty} \overline{\beta}_\ell(x)$. -/
def upperRauzyBeta (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ upperRauzyBetaLen ℓ x) atTop

lemma upperRauzyBeta_def (x : ℕ → Bool) :
    upperRauzyBeta x = liminf (fun ℓ : ℕ ↦ upperRauzyBetaLen ℓ x) atTop := rfl

/-- Lower Rauzy complexity
$\underline{\gamma}(x) = \lim_{\ell \to \infty} \underline{\gamma}_\ell(x)$. -/
def lowerRauzyGamma (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ lowerRauzyGammaLen ℓ x) atTop

lemma lowerRauzyGamma_def (x : ℕ → Bool) :
    lowerRauzyGamma x = liminf (fun ℓ : ℕ ↦ lowerRauzyGammaLen ℓ x) atTop := rfl

/-- Upper Rauzy complexity
$\overline{\gamma}(x) = \lim_{\ell \to \infty} \overline{\gamma}_\ell(x)$. -/
def upperRauzyGamma (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ upperRauzyGammaLen ℓ x) atTop

lemma upperRauzyGamma_def (x : ℕ → Bool) :
    upperRauzyGamma x = liminf (fun ℓ : ℕ ↦ upperRauzyGammaLen ℓ x) atTop := rfl

/-- Bounds `0 ≤ lowerRauzyBetaLen ℓ x ≤ upperRauzyBetaLen ℓ x ≤ 1 / 2`. -/
lemma lowerRauzyBetaLen_bounds (ℓ : ℕ) (x : ℕ → Bool) :
    0 ≤ lowerRauzyBetaLen ℓ x ∧ lowerRauzyBetaLen ℓ x ≤ upperRauzyBetaLen ℓ x ∧
      upperRauzyBetaLen ℓ x ≤ 1 / 2 := by
  have h0 : ∀ n, 0 ≤ rauzyBetaWord (List.infPrefix x n) ℓ := fun n ↦ rauzyBetaWord_nonneg _ ℓ
  have h1 : ∀ n, rauzyBetaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
    fun n ↦ rauzyBetaWord_le_half _ ℓ
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le h1) (Eventually.of_forall h0),
    liminf_le_limsup (isBoundedUnder_le_of_le h1) (isBoundedUnder_ge_of_ge h0),
    limsup_le_of_le (isCoboundedUnder_le_of_ge h0) (Eventually.of_forall h1)⟩

/-- Bounds `0 ≤ lowerRauzyGammaLen ℓ x ≤ upperRauzyGammaLen ℓ x ≤ 1 / 2`. -/
lemma lowerRauzyGammaLen_bounds (ℓ : ℕ) (x : ℕ → Bool) :
    0 ≤ lowerRauzyGammaLen ℓ x ∧ lowerRauzyGammaLen ℓ x ≤ upperRauzyGammaLen ℓ x ∧
      upperRauzyGammaLen ℓ x ≤ 1 / 2 := by
  have h0 : ∀ n, 0 ≤ rauzyGammaWord (List.infPrefix x n) ℓ := fun n ↦ rauzyGammaWord_nonneg _ ℓ
  have h1 : ∀ n, rauzyGammaWord (List.infPrefix x n) ℓ ≤ 1 / 2 :=
    fun n ↦ rauzyGammaWord_le_half _ ℓ
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le h1) (Eventually.of_forall h0),
    liminf_le_limsup (isBoundedUnder_le_of_le h1) (isBoundedUnder_ge_of_ge h0),
    limsup_le_of_le (isCoboundedUnder_le_of_ge h0) (Eventually.of_forall h1)⟩

private lemma min_betaMismatchCount_succ_le (w : List Bool) (ℓ : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w (ℓ + 1)) ≤
      Finset.univ.inf' Finset.univ_nonempty (betaMismatchCount w ℓ) := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun f _ ↦ ?_
  let f' : (Fin (ℓ + 1) → Bool) → Bool := fun a ↦ f (fun k : Fin ℓ ↦ a k.castSucc)
  refine (Finset.inf'_le (f := betaMismatchCount w (ℓ + 1)) (Finset.mem_univ f')).trans ?_
  simp only [betaMismatchCount]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  refine ⟨by omega, ?_⟩
  have hblk : (fun k : Fin ℓ ↦ wordToBlock w (i + 1) k.castSucc) = wordToBlock w (i + 1) := by
    funext k; rfl
  simpa [f', hblk] using hi.2

private lemma min_gammaMismatchCount_succ_le (w : List Bool) (ℓ : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w (ℓ + 1)) ≤
      Finset.univ.inf' Finset.univ_nonempty (gammaMismatchCount w ℓ) := by
  refine Finset.le_inf' Finset.univ_nonempty _ fun f _ ↦ ?_
  let f' : (Fin (ℓ + 1) → Bool) → Bool := fun a ↦ f (fun k : Fin ℓ ↦ a k.succ)
  refine (Finset.inf'_le (f := gammaMismatchCount w (ℓ + 1)) (Finset.mem_univ f')).trans ?_
  rw [gammaMismatchCount_eq_range, gammaMismatchCount_eq_range]
  refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨by omega, ?_⟩
    have hblk : (fun k : Fin ℓ ↦ wordToBlock w j k.succ) = wordToBlock w (j + 1) := by
      funext k
      simp only [wordToBlock, Fin.val_succ]
      congr 1
      omega
    have hadd : j + (ℓ + 1) = j + 1 + ℓ := by omega
    rw [hadd] at hj
    simpa [f', hblk] using hj.2
  · intro _ _ _ _ h
    dsimp only at h
    omega

private lemma tendsto_sub_div_sub_one (ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - ℓ : ℕ) : ℝ) / ((n - (ℓ + 1) : ℕ) : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) - ((ℓ : ℝ) + 1))⁻¹) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - ((ℓ : ℝ) + 1)) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -((ℓ : ℝ) + 1)))
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsub)
  refine h1.congr' (eventually_atTop.2 ⟨ℓ + 2, fun n hn ↦ ?_⟩)
  dsimp only
  have h1n : ((n - ℓ : ℕ) : ℝ) = (n : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
  have h2n : ((n - (ℓ + 1) : ℕ) : ℝ) = (n : ℝ) - ((ℓ : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hne : (n : ℝ) - ((ℓ : ℝ) + 1) ≠ 0 := by
    have : ((ℓ + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.2 (by omega)
    push_cast at this
    linarith
  rw [h1n, h2n]
  field_simp
  ring

private lemma rauzyBetaWord_infPrefix_succ_le (x : ℕ → Bool) (ℓ : ℕ) :
    ∀ᶠ n in atTop,
      rauzyBetaWord (List.infPrefix x n) (ℓ + 1) ≤
        rauzyBetaWord (List.infPrefix x n) ℓ *
          (((n - ℓ : ℕ) : ℝ) / ((n - (ℓ + 1) : ℕ) : ℝ)) := by
  refine eventually_atTop.2 ⟨ℓ + 2, fun n hn ↦ ?_⟩
  have hpos1 : (0 : ℝ) < ((n - (ℓ + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hpos2 : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  simp only [rauzyBetaWord, List.length_infPrefix]
  rw [div_mul_div_cancel₀ hpos2.ne']
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.2 (min_betaMismatchCount_succ_le _ ℓ)) hpos1.le

private lemma rauzyGammaWord_infPrefix_succ_le (x : ℕ → Bool) (ℓ : ℕ) :
    ∀ᶠ n in atTop,
      rauzyGammaWord (List.infPrefix x n) (ℓ + 1) ≤
        rauzyGammaWord (List.infPrefix x n) ℓ *
          (((n - ℓ : ℕ) : ℝ) / ((n - (ℓ + 1) : ℕ) : ℝ)) := by
  refine eventually_atTop.2 ⟨ℓ + 2, fun n hn ↦ ?_⟩
  have hpos1 : (0 : ℝ) < ((n - (ℓ + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hpos2 : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  simp only [rauzyGammaWord, List.length_infPrefix]
  rw [div_mul_div_cancel₀ hpos2.ne']
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.2 (min_gammaMismatchCount_succ_le _ ℓ)) hpos1.le

/-- Antitonicity of `lowerRauzyBetaLen` in `ℓ`. -/
lemma lowerRauzyBetaLen_antitone (ℓ : ℕ) (x : ℕ → Bool) :
    lowerRauzyBetaLen (ℓ + 1) x ≤ lowerRauzyBetaLen ℓ x :=
  liminf_le_of_eventually_le_mul (fun _ ↦ rauzyBetaWord_nonneg _ (ℓ + 1))
    (fun _ ↦ rauzyBetaWord_nonneg _ ℓ) (fun _ ↦ rauzyBetaWord_le_half _ ℓ)
    (tendsto_sub_div_sub_one ℓ) (rauzyBetaWord_infPrefix_succ_le x ℓ)

/-- Antitonicity of `upperRauzyBetaLen` in `ℓ`. -/
lemma upperRauzyBetaLen_antitone (ℓ : ℕ) (x : ℕ → Bool) :
    upperRauzyBetaLen (ℓ + 1) x ≤ upperRauzyBetaLen ℓ x :=
  limsup_le_of_eventually_le_mul (fun _ ↦ rauzyBetaWord_nonneg _ (ℓ + 1))
    (fun _ ↦ rauzyBetaWord_nonneg _ ℓ) (fun _ ↦ rauzyBetaWord_le_half _ ℓ)
    (tendsto_sub_div_sub_one ℓ) (rauzyBetaWord_infPrefix_succ_le x ℓ)

/-- Antitonicity of `lowerRauzyGammaLen` in `ℓ`. -/
lemma lowerRauzyGammaLen_antitone (ℓ : ℕ) (x : ℕ → Bool) :
    lowerRauzyGammaLen (ℓ + 1) x ≤ lowerRauzyGammaLen ℓ x :=
  liminf_le_of_eventually_le_mul (fun _ ↦ rauzyGammaWord_nonneg _ (ℓ + 1))
    (fun _ ↦ rauzyGammaWord_nonneg _ ℓ) (fun _ ↦ rauzyGammaWord_le_half _ ℓ)
    (tendsto_sub_div_sub_one ℓ) (rauzyGammaWord_infPrefix_succ_le x ℓ)

/-- Antitonicity of `upperRauzyGammaLen` in `ℓ`. -/
lemma upperRauzyGammaLen_antitone (ℓ : ℕ) (x : ℕ → Bool) :
    upperRauzyGammaLen (ℓ + 1) x ≤ upperRauzyGammaLen ℓ x :=
  limsup_le_of_eventually_le_mul (fun _ ↦ rauzyGammaWord_nonneg _ (ℓ + 1))
    (fun _ ↦ rauzyGammaWord_nonneg _ ℓ) (fun _ ↦ rauzyGammaWord_le_half _ ℓ)
    (tendsto_sub_div_sub_one ℓ) (rauzyGammaWord_infPrefix_succ_le x ℓ)

/-- Convergence of `lowerRauzyBetaLen ℓ x` to `lowerRauzyBeta x` as `ℓ → ∞`. -/
lemma tendsto_lowerRauzyBetaLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ lowerRauzyBetaLen ℓ x) atTop (nhds (lowerRauzyBeta x)) :=
  tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ lowerRauzyBetaLen_antitone ℓ x)
    fun ℓ _ ↦ (lowerRauzyBetaLen_bounds ℓ x).1

/-- Convergence of `upperRauzyBetaLen ℓ x` to `upperRauzyBeta x` as `ℓ → ∞`. -/
lemma tendsto_upperRauzyBetaLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ upperRauzyBetaLen ℓ x) atTop (nhds (upperRauzyBeta x)) :=
  tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ upperRauzyBetaLen_antitone ℓ x)
    fun ℓ _ ↦ (lowerRauzyBetaLen_bounds ℓ x).1.trans (lowerRauzyBetaLen_bounds ℓ x).2.1

/-- Convergence of `lowerRauzyGammaLen ℓ x` to `lowerRauzyGamma x` as `ℓ → ∞`. -/
lemma tendsto_lowerRauzyGammaLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ lowerRauzyGammaLen ℓ x) atTop (nhds (lowerRauzyGamma x)) :=
  tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ lowerRauzyGammaLen_antitone ℓ x)
    fun ℓ _ ↦ (lowerRauzyGammaLen_bounds ℓ x).1

/-- Convergence of `upperRauzyGammaLen ℓ x` to `upperRauzyGamma x` as `ℓ → ∞`. -/
lemma tendsto_upperRauzyGammaLen (x : ℕ → Bool) :
    Tendsto (fun ℓ : ℕ ↦ upperRauzyGammaLen ℓ x) atTop (nhds (upperRauzyGamma x)) :=
  tendsto_liminf_of_antitone_eventually (N := 0) (C := 0)
    (fun ℓ _ ↦ upperRauzyGammaLen_antitone ℓ x)
    fun ℓ _ ↦ (lowerRauzyGammaLen_bounds ℓ x).1.trans (lowerRauzyGammaLen_bounds ℓ x).2.1

/-- Bounds `0 ≤ lowerRauzyBeta x ≤ upperRauzyBeta x ≤ 1 / 2`. -/
lemma lowerRauzyBeta_bounds (x : ℕ → Bool) :
    0 ≤ lowerRauzyBeta x ∧ lowerRauzyBeta x ≤ upperRauzyBeta x ∧ upperRauzyBeta x ≤ 1 / 2 := by
  have h0 : ∀ ℓ, 0 ≤ lowerRauzyBetaLen ℓ x := fun ℓ ↦ (lowerRauzyBetaLen_bounds ℓ x).1
  have h1 : ∀ ℓ, upperRauzyBetaLen ℓ x ≤ 1 / 2 := fun ℓ ↦ (lowerRauzyBetaLen_bounds ℓ x).2.2
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le fun ℓ ↦
      (lowerRauzyBetaLen_bounds ℓ x).2.1.trans (h1 ℓ)) (Eventually.of_forall h0),
    liminf_le_liminf (Eventually.of_forall fun ℓ ↦ (lowerRauzyBetaLen_bounds ℓ x).2.1)
      (isBoundedUnder_ge_of_ge h0)
      (isCoboundedUnder_ge_of_le h1),
    liminf_le_of_le (isBoundedUnder_ge_of_ge fun ℓ ↦ (h0 ℓ).trans
      (lowerRauzyBetaLen_bounds ℓ x).2.1) (fun b hb ↦ by
        obtain ⟨ℓ, hℓ⟩ := hb.exists
        exact hℓ.trans (h1 ℓ))⟩

/-- Bounds `0 ≤ lowerRauzyGamma x ≤ upperRauzyGamma x ≤ 1 / 2`. -/
lemma lowerRauzyGamma_bounds (x : ℕ → Bool) :
    0 ≤ lowerRauzyGamma x ∧ lowerRauzyGamma x ≤ upperRauzyGamma x ∧ upperRauzyGamma x ≤ 1 / 2 := by
  have h0 : ∀ ℓ, 0 ≤ lowerRauzyGammaLen ℓ x := fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).1
  have h1 : ∀ ℓ, upperRauzyGammaLen ℓ x ≤ 1 / 2 := fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.2
  refine ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le fun ℓ ↦
      (lowerRauzyGammaLen_bounds ℓ x).2.1.trans (h1 ℓ)) (Eventually.of_forall h0),
    liminf_le_liminf (Eventually.of_forall fun ℓ ↦ (lowerRauzyGammaLen_bounds ℓ x).2.1)
      (isBoundedUnder_ge_of_ge h0)
      (isCoboundedUnder_ge_of_le h1),
    liminf_le_of_le (isBoundedUnder_ge_of_ge fun ℓ ↦ (h0 ℓ).trans
      (lowerRauzyGammaLen_bounds ℓ x).2.1) (fun b hb ↦ by
        obtain ⟨ℓ, hℓ⟩ := hb.exists
        exact hℓ.trans (h1 ℓ))⟩

end RauzyFunctions

/-! ### 4. Base-2 Binary Entropy and Non-Aligned Block Entropy -/

section BinaryEntropyAndBlocks

/-- Base-2 binary Shannon entropy $\mathfrak{h}(p) = (-p \log p - (1 - p) \log(1 - p)) / \log 2$. -/
def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

lemma binaryEntropy_def (p : ℝ) : binaryEntropy p = Real.binEntropy p / Real.log 2 := rfl

/-- Base-2 `-p log₂ p` helper. -/
def negMulLog2 (p : ℝ) : ℝ :=
  Real.negMulLog p / Real.log 2

lemma negMulLog2_def (p : ℝ) : negMulLog2 p = Real.negMulLog p / Real.log 2 := rfl

/-- Positivity of `Real.log 2`. -/
lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

@[simp]
lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

@[simp]
lemma binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp [binaryEntropy]

@[simp]
lemma binaryEntropy_inv_two : binaryEntropy 2⁻¹ = 1 := by
  rw [binaryEntropy, Real.binEntropy_two_inv, div_self log_two_pos.ne']

lemma binaryEntropy_two_inv : binaryEntropy (1 / 2) = 1 := by
  rw [one_div, binaryEntropy_inv_two]

@[simp]
lemma binaryEntropy_one_sub (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp [binaryEntropy]

/-- Nonnegativity of `binaryEntropy` on `[0, 1]`. -/
lemma binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binaryEntropy p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) log_two_pos.le

/-- Global upper bound `binaryEntropy p ≤ 1`. -/
lemma binaryEntropy_le_one (p : ℝ) : binaryEntropy p ≤ 1 :=
  (div_le_one log_two_pos).2 Real.binEntropy_le_log_two

/-- Continuity of `binaryEntropy`. -/
lemma binaryEntropy_continuous : Continuous binaryEntropy :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- Strict monotonicity of `binaryEntropy` on `[0, 1 / 2]`. -/
lemma binaryEntropy_strictMonoOn : StrictMonoOn binaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  have ha' : a ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using ha
  have hb' : b ∈ Set.Icc (0 : ℝ) 2⁻¹ := by simpa [one_div] using hb
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha' hb' hab) log_two_pos

/-- Concavity of `binaryEntropy` on `[0, 1]`. -/
lemma concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binaryEntropy := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconc := Real.strictConcave_binEntropy.concaveOn.2 hx hy ha hb hab
  simp only [binaryEntropy, smul_eq_mul]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right log_two_pos]
  simpa [smul_eq_mul] using hconc

/-- Linear lower bound `2 * p ≤ binaryEntropy p` for `0 ≤ p ≤ 1 / 2`. -/
lemma two_mul_le_binaryEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    2 * p ≤ binaryEntropy p := by
  have hx : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hy : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconc := concaveOn_binaryEntropy.2 hx hy
    (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith)
    (show (1 - 2 * p) + 2 * p = 1 by ring)
  simp only [smul_eq_mul, binaryEntropy_zero, mul_zero, zero_add, binaryEntropy_two_inv, mul_one,
    show (2 * p) * (1 / 2) = p by ring] at hconc
  exact hconc

/-- Vanishing characterization of `binaryEntropy` on `[0, 1]`. -/
lemma binaryEntropy_eq_zero_iff {p : ℝ} :
    binaryEntropy p = 0 ↔ p = 0 ∨ p = 1 := by
  rw [binaryEntropy, div_eq_zero_iff, Real.binEntropy_eq_zero, or_iff_left log_two_pos.ne']

/-- Maximum-value characterization `binaryEntropy p = 1 ↔ p = 1 / 2`. -/
lemma binaryEntropy_eq_one_iff (p : ℝ) : binaryEntropy p = 1 ↔ p = 1 / 2 := by
  rw [binaryEntropy, div_eq_one_iff_eq log_two_pos.ne', Real.binEntropy_eq_log_two, one_div]

/-- Monotone globally continuous extension of `binaryEntropy` from `[0, 1 / 2]` to `ℝ`. -/
def binaryEntropyClamped (p : ℝ) : ℝ :=
  binaryEntropy (max 0 (min (1 / 2) p))

lemma binaryEntropyClamped_def (p : ℝ) :
    binaryEntropyClamped p = binaryEntropy (max 0 (min (1 / 2) p)) := rfl

lemma binaryEntropyClamped_eq_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    binaryEntropyClamped p = binaryEntropy p := by
  rw [binaryEntropyClamped, min_eq_right hp1, max_eq_right hp0]

lemma monotone_binaryEntropyClamped : Monotone binaryEntropyClamped := by
  intro a b hab
  have hmem : ∀ x : ℝ, max 0 (min (1 / 2) x) ∈ Set.Icc (0 : ℝ) (1 / 2) := fun x ↦
    ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left (1 / 2) x)⟩
  have hle : max 0 (min (1 / 2) a) ≤ max 0 (min (1 / 2) b) :=
    max_le_max_left 0 (min_le_min_left (1 / 2) hab)
  exact binaryEntropy_strictMonoOn.monotoneOn (hmem a) (hmem b) hle

lemma continuous_binaryEntropyClamped : Continuous binaryEntropyClamped :=
  binaryEntropy_continuous.comp (continuous_const.max (continuous_const.min continuous_id))

/-- Non-aligned block frequency `f_u = occ(w, u) / (|w| - |u| + 1)`. -/
def blockFreq (u w : List Bool) : ℝ :=
  (InfiniteWord.wordOccurrenceCount u w : ℝ) / ((w.length + 1 - u.length : ℕ) : ℝ)

lemma blockFreq_def (u w : List Bool) :
    blockFreq u w =
      (InfiniteWord.wordOccurrenceCount u w : ℝ) / ((w.length + 1 - u.length : ℕ) : ℝ) := rfl

/-- Non-aligned `ℓ`-block entropy `h_ℓ(w) = -(1 / ℓ) ∑_{u ∈ B^ℓ} f_u log₂ f_u`. -/
def blockEntropyWord (w : List Bool) (ℓ : ℕ) : ℝ :=
  (1 / (ℓ : ℝ)) * ∑ a : Fin ℓ → Bool, negMulLog2 (blockFreq (blockToWord a) w)

lemma blockEntropyWord_def (w : List Bool) (ℓ : ℕ) :
    blockEntropyWord w ℓ =
      (1 / (ℓ : ℝ)) * ∑ a : Fin ℓ → Bool, negMulLog2 (blockFreq (blockToWord a) w) := rfl

/-- Lower non-aligned `ℓ`-block entropy $\underline{h}_\ell(x)$. -/
def lowerBlockEntropyLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  liminf (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop

lemma lowerBlockEntropyLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    lowerBlockEntropyLen ℓ x =
      liminf (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Upper non-aligned `ℓ`-block entropy $\overline{h}_\ell(x)$. -/
def upperBlockEntropyLen (ℓ : ℕ) (x : ℕ → Bool) : ℝ :=
  limsup (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop

lemma upperBlockEntropyLen_def (ℓ : ℕ) (x : ℕ → Bool) :
    upperBlockEntropyLen ℓ x =
      limsup (fun n : ℕ ↦ blockEntropyWord (List.infPrefix x n) ℓ) atTop := rfl

/-- Lower non-aligned block entropy
$\underline{h}(x) = \lim_{\ell \to \infty} \underline{h}_\ell(x)$. -/
def lowerBlockEntropy (x : ℕ → Bool) : ℝ :=
  liminf (fun ℓ : ℕ ↦ lowerBlockEntropyLen ℓ x) atTop

lemma lowerBlockEntropy_def (x : ℕ → Bool) :
    lowerBlockEntropy x = liminf (fun ℓ : ℕ ↦ lowerBlockEntropyLen ℓ x) atTop := rfl

/-- Upper non-aligned block entropy
$\overline{h}(x) = \lim_{\ell \to \infty} \overline{h}_\ell(x)$. -/
def upperBlockEntropy (x : ℕ → Bool) : ℝ :=
  limsup (fun ℓ : ℕ ↦ upperBlockEntropyLen ℓ x) atTop

lemma upperBlockEntropy_def (x : ℕ → Bool) :
    upperBlockEntropy x = limsup (fun ℓ : ℕ ↦ upperBlockEntropyLen ℓ x) atTop := rfl

end BinaryEntropyAndBlocks

end Papers.arxiv_2406_18383
