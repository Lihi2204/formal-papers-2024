module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walaa Asakly and Noor Kezil,
   "Counting symmetric and non-symmetric peaks in a set partition", arXiv:2401.01687 (v3),
   https://arxiv.org/abs/2401.01687. Original paper copyright (c) 2024 Walaa Asakly and
   Noor Kezil, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_01687.SetPartitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Peak, Rise, Descent, and Record Statistics on Words and Set Partitions

Combinatorial statistics for `arXiv:2401.01687v3` (Walaa Asakly and Noor Kezil, *Counting symmetric
and non-symmetric peaks in a set partition*):

- **Word statistics**: peaks, symmetric peaks, non-symmetric peaks, rises, descents, and
  left-to-right records on words `Fin n → α`, strict-monotone alphabet invariance, and exact total
  symmetric, non-symmetric, and overall peak counts across all words in `Fin n → Fin k`.
- **Restricted-growth record counts**: every RGF `w : Fin n → Fin k` has `k` records (located at
  `firstOcc hw`) and `k - 1` positive-index records.
- **Set-partition statistics and worked examples**: `peakCount`, `symPeakCount`, `nonSymPeakCount`,
  `riseCount`, `descentCount`, `recordCount`, RGF sum-transport lemmas, and worked examples from
  Sections 1 and 2.2 (`{{1, 2}, {3}}`, `1322141251`, and `1121324323`).
-/

@[expose] public section

namespace Papers.arxiv_2401_01687

open scoped Finset

/-! ### 1. Word peaks, symmetric peaks, non-symmetric peaks, rises, descents, and records -/

section WordStatistics
variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- `w : Fin n → α` has a *peak* starting at 0-based index `i` if $w_i < w_{i+1} > w_{i+2}$. -/
def wordIsPeakAt (w : Fin n → α) (i : ℕ) : Prop :=
  ∃ hi : i + 2 < n, w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩

/-- Definitional unfolding of `wordIsPeakAt`. -/
theorem wordIsPeakAt_def (w : Fin n → α) (i : ℕ) :
    wordIsPeakAt w i = (∃ hi : i + 2 < n,
      w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩) := rfl

/-- `w` has a *symmetric peak* at `i` if $w_i < w_{i+1} > w_{i+2}$ and $w_i = w_{i+2}$. -/
def wordIsSymPeakAt (w : Fin n → α) (i : ℕ) : Prop :=
  ∃ hi : i + 2 < n, w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧
    w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i, by omega⟩ = w ⟨i + 2, hi⟩

/-- Definitional unfolding of `wordIsSymPeakAt`. -/
theorem wordIsSymPeakAt_def (w : Fin n → α) (i : ℕ) :
    wordIsSymPeakAt w i = (∃ hi : i + 2 < n,
      w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩ ∧
        w ⟨i, by omega⟩ = w ⟨i + 2, hi⟩) := rfl

/-- `w : Fin n → α` has a *non-symmetric peak* at `i` if $w_i < w_{i+1} > w_{i+2}$ and
$w_i \neq w_{i+2}$. -/
def wordIsNonSymPeakAt (w : Fin n → α) (i : ℕ) : Prop :=
  ∃ hi : i + 2 < n, w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧
    w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i, by omega⟩ ≠ w ⟨i + 2, hi⟩

/-- Definitional unfolding of `wordIsNonSymPeakAt`. -/
theorem wordIsNonSymPeakAt_def (w : Fin n → α) (i : ℕ) :
    wordIsNonSymPeakAt w i = (∃ hi : i + 2 < n,
      w ⟨i, by omega⟩ < w ⟨i + 1, by omega⟩ ∧ w ⟨i + 2, hi⟩ < w ⟨i + 1, by omega⟩ ∧
        w ⟨i, by omega⟩ ≠ w ⟨i + 2, hi⟩) := rfl

/-- Decidability of `wordIsPeakAt`. -/
instance instDecidableWordIsPeakAt (w : Fin n → α) (i : ℕ) : Decidable (wordIsPeakAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsPeakAt_def w i)).symm

/-- Decidability of `wordIsSymPeakAt`. -/
instance instDecidableWordIsSymPeakAt (w : Fin n → α) (i : ℕ) : Decidable (wordIsSymPeakAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsSymPeakAt_def w i)).symm

/-- Decidability of `wordIsNonSymPeakAt`. -/
instance instDecidableWordIsNonSymPeakAt (w : Fin n → α) (i : ℕ) :
    Decidable (wordIsNonSymPeakAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsNonSymPeakAt_def w i)).symm

/-- Symmetric peak iff peak with equal flanking letters. -/
theorem wordIsSymPeakAt_iff_peak_and_eq (w : Fin n → α) (i : ℕ) :
    wordIsSymPeakAt w i ↔
      wordIsPeakAt w i ∧ ∃ hi : i + 2 < n, w ⟨i, by omega⟩ = w ⟨i + 2, hi⟩ :=
  ⟨fun ⟨hi, h1, h2, h3⟩ ↦ ⟨⟨hi, h1, h2⟩, ⟨hi, h3⟩⟩,
    fun ⟨⟨hi, h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨hi, h1, h2, h3⟩⟩

/-- Non-symmetric peak iff peak with distinct flanking letters. -/
theorem wordIsNonSymPeakAt_iff_peak_and_ne (w : Fin n → α) (i : ℕ) :
    wordIsNonSymPeakAt w i ↔
      wordIsPeakAt w i ∧ ∃ hi : i + 2 < n, w ⟨i, by omega⟩ ≠ w ⟨i + 2, hi⟩ :=
  ⟨fun ⟨hi, h1, h2, h3⟩ ↦ ⟨⟨hi, h1, h2⟩, ⟨hi, h3⟩⟩,
    fun ⟨⟨hi, h1, h2⟩, ⟨_, h3⟩⟩ ↦ ⟨hi, h1, h2, h3⟩⟩

/-- Symmetric and non-symmetric peaks are mutually exclusive at every index `i`. -/
theorem not_wordIsSymPeakAt_and_wordIsNonSymPeakAt (w : Fin n → α) (i : ℕ) :
    ¬ (wordIsSymPeakAt w i ∧ wordIsNonSymPeakAt w i) :=
  fun ⟨⟨_, _, _, heq⟩, ⟨_, _, _, hne⟩⟩ ↦ hne heq

/-- Every peak is either a symmetric peak or a non-symmetric peak. -/
theorem wordIsPeakAt_iff_sym_or_nonSym (w : Fin n → α) (i : ℕ) :
    wordIsPeakAt w i ↔ wordIsSymPeakAt w i ∨ wordIsNonSymPeakAt w i := by
  refine ⟨fun ⟨hi, h1, h2⟩ ↦ (eq_or_ne (w ⟨i, by omega⟩) (w ⟨i + 2, hi⟩)).imp
    (fun heq ↦ ⟨hi, h1, h2, heq⟩) (fun hne ↦ ⟨hi, h1, h2, hne⟩), ?_⟩
  rintro (⟨hi, h1, h2, _⟩ | ⟨hi, h1, h2, _⟩)
  · exact ⟨hi, h1, h2⟩
  · exact ⟨hi, h1, h2⟩

/-- Total number of peaks in `w : Fin n → α`. -/
def wordPeakCount (w : Fin n → α) : ℕ := #((Finset.range (n - 2)).filter (wordIsPeakAt w))

/-- Definitional unfolding of `wordPeakCount`. -/
theorem wordPeakCount_def (w : Fin n → α) :
    wordPeakCount w = #((Finset.range (n - 2)).filter (wordIsPeakAt w)) := rfl

/-- Total number of symmetric peaks $\mathrm{sp}(w)$ in `w : Fin n → α`. -/
def wordSymPeakCount (w : Fin n → α) : ℕ := #((Finset.range (n - 2)).filter (wordIsSymPeakAt w))

/-- Definitional unfolding of `wordSymPeakCount`. -/
theorem wordSymPeakCount_def (w : Fin n → α) :
    wordSymPeakCount w = #((Finset.range (n - 2)).filter (wordIsSymPeakAt w)) := rfl

/-- Total number of non-symmetric peaks $\mathrm{nsp}(w)$ in `w : Fin n → α`. -/
def wordNonSymPeakCount (w : Fin n → α) : ℕ :=
  #((Finset.range (n - 2)).filter (wordIsNonSymPeakAt w))

/-- Definitional unfolding of `wordNonSymPeakCount`. -/
theorem wordNonSymPeakCount_def (w : Fin n → α) :
    wordNonSymPeakCount w = #((Finset.range (n - 2)).filter (wordIsNonSymPeakAt w)) := rfl

/-- Total peaks split into symmetric peaks plus non-symmetric peaks. -/
theorem wordPeakCount_eq_add (w : Fin n → α) :
    wordPeakCount w = wordSymPeakCount w + wordNonSymPeakCount w := by
  rw [wordPeakCount_def, wordSymPeakCount_def, wordNonSymPeakCount_def,
    ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, wordIsPeakAt_iff_sym_or_nonSym]
    tauto
  · exact Finset.disjoint_left.mpr fun i h1 h2 ↦ not_wordIsSymPeakAt_and_wordIsNonSymPeakAt w i
      ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

/-- `Fin (n - 2)` filter characterization of `wordSymPeakCount`. -/
theorem wordSymPeakCount_eq_card_fin (w : Fin n → α) :
    wordSymPeakCount w = #(Finset.univ.filter fun i : Fin (n - 2) ↦
      w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩ ∧ w ⟨i.1 + 2, by omega⟩ < w ⟨i.1 + 1, by omega⟩ ∧
        w ⟨i.1, by omega⟩ = w ⟨i.1 + 2, by omega⟩) := by
  rw [wordSymPeakCount_def]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin (n - 2)))
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.2, ⟨by omega, (Finset.mem_filter.mp hj).2⟩⟩, rfl⟩)
  obtain ⟨_, _, h1, h2, h3⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩

/-- `Fin (n - 2)` filter characterization of `wordNonSymPeakCount`. -/
theorem wordNonSymPeakCount_eq_card_fin (w : Fin n → α) :
    wordNonSymPeakCount w = #(Finset.univ.filter fun i : Fin (n - 2) ↦
      w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩ ∧ w ⟨i.1 + 2, by omega⟩ < w ⟨i.1 + 1, by omega⟩ ∧
        w ⟨i.1, by omega⟩ ≠ w ⟨i.1 + 2, by omega⟩) := by
  rw [wordNonSymPeakCount_def]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : Fin (n - 2)))
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j hj ↦ ⟨j.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr j.2, ⟨by omega, (Finset.mem_filter.mp hj).2⟩⟩, rfl⟩)
  obtain ⟨_, _, h1, h2, h3⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩

/-- `w : Fin n → α` has a *rise* at 0-based index `i` if `i + 1 < n` and $w_i < w_{i+1}$. -/
def wordIsRiseAt (w : Fin n → α) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < n, w ⟨i, by omega⟩ < w ⟨i + 1, hi⟩

/-- Definitional unfolding of `wordIsRiseAt`. -/
theorem wordIsRiseAt_def (w : Fin n → α) (i : ℕ) :
    wordIsRiseAt w i = (∃ hi : i + 1 < n, w ⟨i, by omega⟩ < w ⟨i + 1, hi⟩) := rfl

/-- `w : Fin n → α` has a *descent* at 0-based index `i` if `i + 1 < n` and $w_i > w_{i+1}$. -/
def wordIsDescentAt (w : Fin n → α) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < n, w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩

/-- Definitional unfolding of `wordIsDescentAt`. -/
theorem wordIsDescentAt_def (w : Fin n → α) (i : ℕ) :
    wordIsDescentAt w i = (∃ hi : i + 1 < n, w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩) := rfl

/-- Index `i : Fin n` is a *left-to-right record* of `w : Fin n → α` if $w_j < w_i$ for `j < i`. -/
def wordIsRecordAt (w : Fin n → α) (i : Fin n) : Prop := ∀ j : Fin n, j < i → w j < w i

/-- Definitional unfolding of `wordIsRecordAt`. -/
theorem wordIsRecordAt_def (w : Fin n → α) (i : Fin n) :
    wordIsRecordAt w i = ∀ j : Fin n, j < i → w j < w i := rfl

/-- Decidability of `wordIsRiseAt`. -/
instance instDecidableWordIsRiseAt (w : Fin n → α) (i : ℕ) : Decidable (wordIsRiseAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsRiseAt_def w i)).symm

/-- Decidability of `wordIsDescentAt`. -/
instance instDecidableWordIsDescentAt (w : Fin n → α) (i : ℕ) : Decidable (wordIsDescentAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsDescentAt_def w i)).symm

/-- Decidability of `wordIsRecordAt`. -/
instance instDecidableWordIsRecordAt (w : Fin n → α) (i : Fin n) : Decidable (wordIsRecordAt w i) :=
  decidable_of_iff _ (Eq.to_iff (wordIsRecordAt_def w i)).symm

/-- Number of rises in `w : Fin n → α`. -/
def wordRiseCount (w : Fin n → α) : ℕ := #((Finset.range (n - 1)).filter (wordIsRiseAt w))

/-- Definitional unfolding of `wordRiseCount`. -/
theorem wordRiseCount_def (w : Fin n → α) :
    wordRiseCount w = #((Finset.range (n - 1)).filter (wordIsRiseAt w)) := rfl

/-- Number of descents in `w : Fin n → α`. -/
def wordDescentCount (w : Fin n → α) : ℕ := #((Finset.range (n - 1)).filter (wordIsDescentAt w))

/-- Definitional unfolding of `wordDescentCount`. -/
theorem wordDescentCount_def (w : Fin n → α) :
    wordDescentCount w = #((Finset.range (n - 1)).filter (wordIsDescentAt w)) := rfl

/-- Number of left-to-right records in `w : Fin n → α`. -/
def wordRecordCount (w : Fin n → α) : ℕ := #(Finset.univ.filter (wordIsRecordAt w))

/-- Definitional unfolding of `wordRecordCount`. -/
theorem wordRecordCount_def (w : Fin n → α) :
    wordRecordCount w = #(Finset.univ.filter (wordIsRecordAt w)) := rfl

/-- Every record at a positive index `i` is immediately preceded by a rise at `i.val - 1`. -/
theorem wordIsRiseAt_pred_of_wordIsRecordAt {w : Fin n → α} {i : Fin n} (hi : 0 < i.val)
    (hrec : wordIsRecordAt w i) : wordIsRiseAt w (i.val - 1) := by
  refine ⟨by omega, ?_⟩
  have h := hrec ⟨i.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
  convert h using 2
  ext
  dsimp
  omega

end WordStatistics

section StrictMonoInvariance
variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

@[simp, grind =] theorem wordPeakCount_comp_of_strictMono {f : α → β} (hf : StrictMono f)
    (w : Fin n → α) : wordPeakCount (f ∘ w) = wordPeakCount w := by
  rw [wordPeakCount_def, wordPeakCount_def]
  congr 2
  ext i
  simp only [wordIsPeakAt_def, Function.comp_apply, hf.lt_iff_lt]

@[simp, grind =] theorem wordSymPeakCount_comp_of_strictMono {f : α → β} (hf : StrictMono f)
    (w : Fin n → α) : wordSymPeakCount (f ∘ w) = wordSymPeakCount w := by
  rw [wordSymPeakCount_def, wordSymPeakCount_def]
  congr 2
  ext i
  simp only [wordIsSymPeakAt_def, Function.comp_apply, hf.lt_iff_lt, hf.injective.eq_iff]

@[simp, grind =] theorem wordNonSymPeakCount_comp_of_strictMono {f : α → β} (hf : StrictMono f)
    (w : Fin n → α) : wordNonSymPeakCount (f ∘ w) = wordNonSymPeakCount w := by
  rw [wordNonSymPeakCount_def, wordNonSymPeakCount_def]
  congr 2
  ext i
  simp only [wordIsNonSymPeakAt_def, Function.comp_apply, hf.lt_iff_lt, ne_eq, hf.injective.eq_iff]

end StrictMonoInvariance

/-! ### 2. Restricted-growth record counts and total word peak counts -/

/-- In an RGF `w : Fin n → Fin k`, `i` is a record iff `i` is the first occurrence of `w i`. -/
theorem wordIsRecordAt_iff_first_occurrence {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) (i : Fin n) :
    wordIsRecordAt w i ↔ ∀ j : Fin n, j < i → w j ≠ w i := by
  refine ⟨fun h j hj ↦ (h j hj).ne, fun h j hj ↦ ?_⟩
  have hfo : firstOcc hw (w i) = i := le_antisymm (firstOcc_le_of_eq hw rfl)
    (not_lt.mp fun hlt ↦ h (firstOcc hw (w i)) hlt (apply_firstOcc hw (w i)))
  exact lt_of_lt_firstOcc hw (hfo.symm ▸ hj)

/-- In an RGF `w`, `i` is a record iff `firstOcc hw (w i) = i`. -/
theorem wordIsRecordAt_iff_eq_firstOcc {n k : ℕ} {w : Fin n → Fin k} (hw : IsRestrictedGrowth w)
    (i : Fin n) : wordIsRecordAt w i ↔ firstOcc hw (w i) = i := by
  rw [wordIsRecordAt_iff_first_occurrence hw]
  exact ⟨fun h ↦ le_antisymm (firstOcc_le_of_eq hw rfl)
    (not_lt.mp fun hlt ↦ h (firstOcc hw (w i)) hlt (apply_firstOcc hw (w i))),
    fun h _ hj ↦ ne_of_lt_firstOcc hw (h.symm ▸ hj)⟩

/-- Record positions of an RGF `w : Fin n → Fin k` are the image of `firstOcc hw`. -/
theorem filter_wordIsRecordAt_eq_image_firstOcc {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) :
    Finset.univ.filter (wordIsRecordAt w) = Finset.univ.image (firstOcc hw) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, wordIsRecordAt_iff_eq_firstOcc hw,
    Finset.mem_image]
  exact ⟨fun h ↦ ⟨w i, h⟩, fun ⟨_, ha⟩ ↦ by rw [← ha, apply_firstOcc hw]⟩

/-- Every restricted growth function `w : Fin n → Fin k` has `k` left-to-right records. -/
@[simp, grind =] theorem wordRecordCount_of_isRestrictedGrowth {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) : wordRecordCount w = k := by
  rw [wordRecordCount_def, filter_wordIsRecordAt_eq_image_firstOcc hw,
    Finset.card_image_of_injective _ (strictMono_firstOcc hw).injective, Finset.card_fin]

/-- Every RGF `w : Fin n → Fin k` has `k - 1` records at positive indices `0 < i.val`. -/
theorem card_filter_pos_wordIsRecordAt {n k : ℕ} {w : Fin n → Fin k}
    (hw : IsRestrictedGrowth w) :
    #(Finset.univ.filter fun i : Fin n ↦ 0 < i.val ∧ wordIsRecordAt w i) = k - 1 := by
  cases k with
  | zero =>
    have h0 := Finset.card_eq_zero.mp (wordRecordCount_of_isRestrictedGrowth hw)
    have hemp : (Finset.univ.filter fun i : Fin n ↦ 0 < i.val ∧ wordIsRecordAt w i) = ∅ :=
      Finset.subset_empty.mp (h0 ▸ fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩)
    simp [hemp]
  | succ k' =>
    obtain ⟨i₀, _⟩ := hw.1 ⟨0, Nat.succ_pos k'⟩
    have hn : 1 ≤ n := by
      have := i₀.isLt
      omega
    have hset : (Finset.univ.filter fun i : Fin n ↦ 0 < i.val ∧ wordIsRecordAt w i) =
        Finset.univ.image (fun b : Fin k' ↦ firstOcc hw b.succ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨hi_pos, hrec⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
      · have hfo := (wordIsRecordAt_iff_eq_firstOcc hw i).mp hrec
        rcases eq_or_ne (w i) ⟨0, Nat.succ_pos k'⟩ with hw0 | hne0
        · have h0 : firstOcc hw ⟨0, Nat.succ_pos k'⟩ = ⟨0, hn⟩ :=
            le_antisymm (firstOcc_le_of_eq hw (hw.apply_zero hn (Nat.succ_pos k')))
              (Fin.mk_le_mk.mpr (Nat.zero_le _))
          rw [hw0, h0] at hfo
          subst hfo
          exact absurd hi_pos (Nat.lt_irrefl 0)
        · have hpos : 0 < (w i).val := Nat.pos_of_ne_zero fun hz ↦ hne0 (Fin.ext hz)
          have hwi := (w i).isLt
          refine ⟨⟨(w i).val - 1, by omega⟩, ?_⟩
          have hs : (⟨(w i).val - 1, by omega⟩ : Fin k').succ = w i := Fin.ext (by dsimp; omega)
          rw [hs]
          exact hfo
      · subst hb
        have hle := le_val_firstOcc hw b.succ
        simp only [Fin.val_succ] at hle
        exact ⟨by omega, (wordIsRecordAt_iff_eq_firstOcc hw _).mpr (by rw [apply_firstOcc hw])⟩
    have hinj : Function.Injective (fun b : Fin k' ↦ firstOcc hw b.succ) :=
      fun _ _ h ↦ Fin.succ_inj.mp ((strictMono_firstOcc hw).injective h)
    rw [hset, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
    rfl

private lemma card_lt_pairs_fin (k : ℕ) :
    #(Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2) = k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.card_filter, Fintype.sum_prod_type_right, Fin.sum_univ_castSucc]
    have hcast : ∀ b : Fin k, (∑ a : Fin (k + 1), if a < b.castSucc then 1 else 0) =
        ∑ a : Fin k, if a < b then 1 else 0 := fun b ↦ by
      rw [Fin.sum_univ_castSucc]
      simp only [not_lt_of_ge (Fin.le_last b.castSucc), ↓reduceIte, add_zero]
      rfl
    have htop : (∑ a : Fin (k + 1), if a < Fin.last k then 1 else 0) = k := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_last, ↓reduceIte, lt_irrefl, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_zero]
    simp_rw [hcast, htop]
    rw [show (∑ x : Fin k, ∑ y : Fin k, if y < x then 1 else 0) = k.choose 2 by
      rw [← ih, Finset.card_filter, Fintype.sum_prod_type_right]]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Number of symmetric-peak triples $(a, b, c) \in (\mathrm{Fin}\, k)^3$ equals $\binom{k}{2}$. -/
theorem card_symPeak_triples_fin (k : ℕ) :
    #(Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦
      t.1 < t.2.1 ∧ t.2.2 < t.2.1 ∧ t.1 = t.2.2) = k.choose 2 := by
  rw [← card_lt_pairs_fin k]
  refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1))
    (fun _ ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.1)
    (fun ⟨_, _, _⟩ ht₁ ⟨_, _, _⟩ ht₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      dsimp only at ht₁ ht₂ h ⊢
      injection h with ha hb
      subst ha hb
      rw [← ht₁.2.2, ← ht₂.2.2])
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.1, p.2, p.1), ⟨hp, hp, rfl⟩, rfl⟩)

private lemma card_ne_pairs_fin (k : ℕ) :
    #(Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2) = 2 * k.choose 2 := by
  have hpart : (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2) =
      (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2)
      (Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hswap : #(Finset.univ.filter fun p : Fin k × Fin k ↦ p.2 < p.1) =
      #(Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2) :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa using hp)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa [Prod.ext_iff, and_comm] using h)
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hswap, card_lt_pairs_fin, two_mul]

/-- Number of non-symmetric-peak triples $(a, b, c) \in (\mathrm{Fin}\, k)^3$ equals
$2 \binom{k}{3}$. -/
theorem card_nonSymPeak_triples_fin (k : ℕ) :
    #(Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦
      t.1 < t.2.1 ∧ t.2.2 < t.2.1 ∧ t.1 ≠ t.2.2) = 2 * k.choose 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Fin.sum_univ_castSucc]
    have hcast : ∀ b : Fin k, (∑ a : Fin (k + 1), ∑ c : Fin (k + 1),
          if a < b.castSucc ∧ c < b.castSucc ∧ a ≠ c then 1 else 0) =
        ∑ a : Fin k, ∑ c : Fin k, if a < b ∧ c < b ∧ a ≠ c then 1 else 0 := fun b ↦ by
      have hlast : ¬ Fin.last k < b.castSucc := not_lt_of_ge (Fin.le_last b.castSucc)
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, false_and, and_false, ↓reduceIte, add_zero, ne_eq, Fin.castSucc_inj]
      rfl
    have htop : (∑ a : Fin (k + 1), ∑ c : Fin (k + 1),
          if a < Fin.last k ∧ c < Fin.last k ∧ a ≠ c then 1 else 0) = 2 * k.choose 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [lt_irrefl, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
      have inner : ∀ a : Fin k, (∑ c : Fin (k + 1),
            if a.castSucc < Fin.last k ∧ c < Fin.last k ∧ a.castSucc ≠ c then 1 else 0) =
          ∑ c : Fin k, if a ≠ c then 1 else 0 := fun a ↦ by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.castSucc_lt_last, lt_irrefl, true_and, false_and, ↓reduceIte, add_zero,
          ne_eq, Fin.castSucc_inj]
      simp_rw [inner]
      simpa [Finset.card_filter, Fintype.sum_prod_type] using card_ne_pairs_fin k
    simp_rw [hcast, htop]
    have ih' : (∑ b : Fin k, ∑ a : Fin k, ∑ c : Fin k, if a < b ∧ c < b ∧ a ≠ c then 1 else 0) =
        2 * k.choose 3 := by
      rw [← ih, Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [ih', Nat.choose_succ_succ k 2, mul_add, add_comm]

/-- Counting words `w : Fin n → Fin k` whose consecutive triple at `i : Fin (n - 2)` satisfies
predicate `P`. -/
theorem card_words_with_triple_pred {n k : ℕ} (i : Fin (n - 2))
    (P : Fin k → Fin k → Fin k → Prop) [∀ a b c, Decidable (P a b c)] :
    #(Finset.univ.filter fun w : Fin n → Fin k ↦
      P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) (w ⟨i.1 + 2, by omega⟩)) =
      #(Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦ P t.1 t.2.1 t.2.2) * k ^ (n - 3) := by
  let i0 : Fin n := ⟨i.1, by omega⟩
  let i1 : Fin n := ⟨i.1 + 1, by omega⟩
  let i2 : Fin n := ⟨i.1 + 2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let S : Finset (Fin n) := {i0, i1, i2}
  let Rest := {j : Fin n // j ∈ Sᶜ} → Fin k
  let e : (Fin n → Fin k) ≃ (Fin k × Fin k × Fin k) × Rest :=
    { toFun := fun w ↦ ((w i0, w i1, w i2), fun j ↦ w j.1)
      invFun := fun tr j ↦
        if hj0 : j = i0 then tr.1.1
        else if hj1 : j = i1 then tr.1.2.1
        else if hj2 : j = i2 then tr.1.2.2
        else tr.2 ⟨j, by simp [S, hj0, hj1, hj2]⟩
      left_inv := fun w ↦ by
        ext j
        by_cases hj0 : j = i0
        · simp [hj0]
        by_cases hj1 : j = i1
        · simp [hj1, h01.symm]
        by_cases hj2 : j = i2
        · simp [hj2, h02.symm, h12.symm]
        · simp [hj0, hj1, hj2]
      right_inv := fun ⟨⟨a, b, c⟩, r⟩ ↦ by
        refine Prod.ext (by simp [h01.symm, h02.symm, h12.symm]) (funext fun ⟨j, hj⟩ ↦ ?_)
        have hn0 : j ≠ i0 := fun h ↦ (Finset.mem_compl.mp hj) (by simp [S, h])
        have hn1 : j ≠ i1 := fun h ↦ (Finset.mem_compl.mp hj) (by simp [S, h])
        have hn2 : j ≠ i2 := fun h ↦ (Finset.mem_compl.mp hj) (by simp [S, h])
        simp [hn0, hn1, hn2] }
  have hcardRest : Fintype.card Rest = k ^ (n - 3) := by
    simp only [Rest, Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      show S.card = 3 by simp [S, h01, h02, h12]]
  have hbij : #(Finset.univ.filter fun w : Fin n → Fin k ↦ P (w i0) (w i1) (w i2)) =
      #((Finset.univ.filter fun t : Fin k × Fin k × Fin k ↦ P t.1 t.2.1 t.2.2) ×ˢ
        (Finset.univ : Finset Rest)) :=
    Finset.card_bij (fun w _ ↦ e w)
      (fun _ hw ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true] at hw ⊢
        exact hw)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun tr htr ↦ ⟨e.symm tr, by
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true] at htr ⊢
        change P (e (e.symm tr)).1.1 (e (e.symm tr)).1.2.1 (e (e.symm tr)).1.2.2
        rw [e.apply_symm_apply]
        exact htr, e.apply_symm_apply tr⟩)
  rw [hbij, Finset.card_product, Finset.card_univ, hcardRest]

/-- Total symmetric peaks across all words in $[k]^n$: $(n - 2) \binom{k}{2} k^{n - 3}$. -/
theorem sum_wordSymPeakCount (n k : ℕ) :
    (∑ w : Fin n → Fin k, wordSymPeakCount w) = (n - 2) * k.choose 2 * k ^ (n - 3) := by
  simp only [wordSymPeakCount_eq_card_fin, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter,
    card_words_with_triple_pred _ (fun a b c ↦ a < b ∧ c < b ∧ a = c),
    card_symPeak_triples_fin]
  simp [mul_assoc]

/-- Total non-symmetric peaks across all words in $[k]^n$: $2 (n - 2) \binom{k}{3} k^{n - 3}$. -/
theorem sum_wordNonSymPeakCount (n k : ℕ) :
    (∑ w : Fin n → Fin k, wordNonSymPeakCount w) = (n - 2) * (2 * k.choose 3) * k ^ (n - 3) := by
  simp only [wordNonSymPeakCount_eq_card_fin, Finset.card_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter,
    card_words_with_triple_pred _ (fun a b c ↦ a < b ∧ c < b ∧ a ≠ c),
    card_nonSymPeak_triples_fin]
  simp [mul_assoc]

/-- Total peaks across all words in $[k]^n$:
$(n - 2) (\binom{k}{2} + 2 \binom{k}{3}) k^{n - 3}$. -/
theorem sum_wordPeakCount (n k : ℕ) :
    (∑ w : Fin n → Fin k, wordPeakCount w) =
      (n - 2) * (k.choose 2 + 2 * k.choose 3) * k ^ (n - 3) := by
  simp_rw [wordPeakCount_eq_add]
  rw [Finset.sum_add_distrib, sum_wordSymPeakCount, sum_wordNonSymPeakCount]
  ring

/-! ### 3. Lifted set-partition statistics and worked examples -/

/-- Total number of peaks in the canonical sequential form of `P`. -/
def peakCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordPeakCount (canonicalWord P)

/-- Definitional unfolding of `peakCount`. -/
theorem peakCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    peakCount P = wordPeakCount (canonicalWord P) := rfl

/-- Total number of symmetric peaks $\mathrm{sp}(P)$ in `P : Finpartition (Finset.Icc 1 n)`. -/
def symPeakCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordSymPeakCount (canonicalWord P)

/-- Definitional unfolding of `symPeakCount`. -/
theorem symPeakCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    symPeakCount P = wordSymPeakCount (canonicalWord P) := rfl

/-- Total number of non-symmetric peaks $\mathrm{nsp}(P)$ in `P : Finpartition (Finset.Icc 1 n)`. -/
def nonSymPeakCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordNonSymPeakCount (canonicalWord P)

/-- Definitional unfolding of `nonSymPeakCount`. -/
theorem nonSymPeakCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    nonSymPeakCount P = wordNonSymPeakCount (canonicalWord P) := rfl

/-- Number of rises in the canonical sequential form of `P : Finpartition (Finset.Icc 1 n)`. -/
def riseCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordRiseCount (canonicalWord P)

/-- Definitional unfolding of `riseCount`. -/
theorem riseCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    riseCount P = wordRiseCount (canonicalWord P) := rfl

/-- Number of descents in the canonical sequential form of `P : Finpartition (Finset.Icc 1 n)`. -/
def descentCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordDescentCount (canonicalWord P)

/-- Definitional unfolding of `descentCount`. -/
theorem descentCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    descentCount P = wordDescentCount (canonicalWord P) := rfl

/-- Number of left-to-right records in the canonical sequential form of `P`. -/
def recordCount {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : ℕ :=
  wordRecordCount (canonicalWord P)

/-- Definitional unfolding of `recordCount`. -/
theorem recordCount_def {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    recordCount P = wordRecordCount (canonicalWord P) := rfl

/-- Total peaks in `P` equal symmetric peaks plus non-symmetric peaks. -/
theorem peakCount_eq_add {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    peakCount P = symPeakCount P + nonSymPeakCount P :=
  wordPeakCount_eq_add (canonicalWord P)

/-- Every set partition `P` of `[n]` has `#P.parts` left-to-right records. -/
@[simp, grind =] theorem recordCount_eq_card_parts {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) :
    recordCount P = #P.parts :=
  wordRecordCount_of_isRestrictedGrowth (isRestrictedGrowth_canonicalWord P)

@[simp, grind =] theorem wordPeakCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordPeakCount (canonicalWordOfCard P h) = peakCount P := by
  subst h
  rfl

@[simp, grind =] theorem wordSymPeakCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordSymPeakCount (canonicalWordOfCard P h) = symPeakCount P := by
  subst h
  rfl

@[simp, grind =] theorem wordNonSymPeakCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordNonSymPeakCount (canonicalWordOfCard P h) = nonSymPeakCount P := by
  subst h
  rfl

@[simp, grind =] theorem wordRiseCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordRiseCount (canonicalWordOfCard P h) = riseCount P := by
  subst h
  rfl

@[simp, grind =] theorem wordDescentCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordDescentCount (canonicalWordOfCard P h) = descentCount P := by
  subst h
  rfl

@[simp, grind =] theorem wordRecordCount_canonicalWordOfCard {n k : ℕ}
    (P : Finpartition (Finset.Icc 1 n)) (h : #P.parts = k) :
    wordRecordCount (canonicalWordOfCard P h) = recordCount P := by
  subst h
  rfl

@[grind =] theorem peakCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    peakCount ((canonicalSeqEquiv n k).symm y).1 = wordPeakCount y.1 := by
  rw [← wordPeakCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

@[grind =] theorem symPeakCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    symPeakCount ((canonicalSeqEquiv n k).symm y).1 = wordSymPeakCount y.1 := by
  rw [← wordSymPeakCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

@[grind =] theorem nonSymPeakCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    nonSymPeakCount ((canonicalSeqEquiv n k).symm y).1 = wordNonSymPeakCount y.1 := by
  rw [← wordNonSymPeakCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

@[grind =] theorem riseCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    riseCount ((canonicalSeqEquiv n k).symm y).1 = wordRiseCount y.1 := by
  rw [← wordRiseCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

@[grind =] theorem descentCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    descentCount ((canonicalSeqEquiv n k).symm y).1 = wordDescentCount y.1 := by
  rw [← wordDescentCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

/-- Record count of `((canonicalSeqEquiv n k).symm y).1` equals `wordRecordCount y.1`. -/
@[grind =] theorem recordCount_canonicalSeqEquiv_symm {n k : ℕ}
    (y : {w : Fin n → Fin k // IsRestrictedGrowth w}) :
    recordCount ((canonicalSeqEquiv n k).symm y).1 = wordRecordCount y.1 := by
  rw [← wordRecordCount_canonicalWordOfCard _ ((canonicalSeqEquiv n k).symm y).2,
    canonicalWordOfCard_canonicalSeqEquiv_symm]

/-- Summing `F (symPeakCount P)` over `setPartitionsIcc n k` equals summing
`F (wordSymPeakCount w)` over `rgfFinset n k`. -/
theorem sum_setPartitionsIcc_symPeakCount {M : Type*} [AddCommMonoid M] (n k : ℕ) (F : ℕ → M) :
    ∑ P ∈ setPartitionsIcc n k, F (symPeakCount P) =
      ∑ w ∈ rgfFinset n k, F (wordSymPeakCount w) :=
  sum_setPartitionsIcc_eq_sum_rgfFinset n k (fun P ↦ F (symPeakCount P))
    (fun w ↦ F (wordSymPeakCount w)) fun P h ↦
      congrArg F (wordSymPeakCount_canonicalWordOfCard P h).symm

/-- Summing `F (nonSymPeakCount P)` over `setPartitionsIcc n k` equals summing
`F (wordNonSymPeakCount w)` over `rgfFinset n k`. -/
theorem sum_setPartitionsIcc_nonSymPeakCount {M : Type*} [AddCommMonoid M] (n k : ℕ) (F : ℕ → M) :
    ∑ P ∈ setPartitionsIcc n k, F (nonSymPeakCount P) =
      ∑ w ∈ rgfFinset n k, F (wordNonSymPeakCount w) :=
  sum_setPartitionsIcc_eq_sum_rgfFinset n k (fun P ↦ F (nonSymPeakCount P))
    (fun w ↦ F (wordNonSymPeakCount w)) fun P h ↦
      congrArg F (wordNonSymPeakCount_canonicalWordOfCard P h).symm

/-- Summing `F (peakCount P)` over `setPartitionsIcc n k` equals summing `F (wordPeakCount w)` over
`rgfFinset n k`. -/
theorem sum_setPartitionsIcc_peakCount {M : Type*} [AddCommMonoid M] (n k : ℕ) (F : ℕ → M) :
    ∑ P ∈ setPartitionsIcc n k, F (peakCount P) =
      ∑ w ∈ rgfFinset n k, F (wordPeakCount w) :=
  sum_setPartitionsIcc_eq_sum_rgfFinset n k (fun P ↦ F (peakCount P))
    (fun w ↦ F (wordPeakCount w)) fun P h ↦
      congrArg F (wordPeakCount_canonicalWordOfCard P h).symm

/-- The concrete 2-block set partition `{{1, 2}, {3}}` of `[3]` (`main.tex`, lines 63–64). -/
def partitionPair12Singleton3 : Finpartition (Finset.Icc 1 3) where
  parts := {{1, 2}, {3}}
  supIndep := Finset.supIndep_iff_disjoint_erase.mpr (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- Worked example (`main.tex`, lines 63–64): `{{1, 2}, {3}}` belongs to $P_{3,2}$, has ordered
blocks `[{1, 2}, {3}]`, and has 1-based canonical sequential form `[1, 1, 2]`. -/
theorem canonicalList_partitionPair12Singleton3 :
    partitionPair12Singleton3 ∈ setPartitionsIcc 3 2 ∧
      orderedBlockList partitionPair12Singleton3 = [{1, 2}, {3}] ∧
      canonicalList partitionPair12Singleton3 = [1, 1, 2] := by
  have hrgf : IsRestrictedGrowth (![0, 0, 1] : Fin 3 → Fin 2) := by decide
  have heq : partitionPair12Singleton3 = ((canonicalSeqEquiv 3 2).symm ⟨![0, 0, 1], hrgf⟩).1 := by
    apply Finpartition.ext
    change ({{1, 2}, {3}} : Finset _) = Finset.univ.image (rgfFiber (![0, 0, 1] : Fin 3 → Fin 2))
    decide
  have hcard : #partitionPair12Singleton3.parts = 2 := by decide
  have hcw : canonicalWordOfCard partitionPair12Singleton3 hcard = ![0, 0, 1] := by
    have hw := canonicalWordOfCard_canonicalSeqEquiv_symm ⟨![0, 0, 1], hrgf⟩
    funext i
    apply Fin.ext
    rw [val_canonicalWordOfCard, heq,
      ← val_canonicalWordOfCard _ ((canonicalSeqEquiv 3 2).symm _).2]
    exact congrArg Fin.val (congrFun hw i)
  refine ⟨mem_setPartitionsIcc.mpr hcard, ?_, ?_⟩
  · have hlen : (orderedBlockList partitionPair12Singleton3).length = 2 := by
      rw [length_orderedBlockList]
      exact hcard
    have h0_idx : (canonicalWord partitionPair12Singleton3 0).val = 0 :=
      (val_canonicalWordOfCard _ hcard 0).symm.trans (congrArg Fin.val (congrFun hcw 0))
    have h2_idx : (canonicalWord partitionPair12Singleton3 2).val = 1 :=
      (val_canonicalWordOfCard _ hcard 2).symm.trans (congrArg Fin.val (congrFun hcw 2))
    have hm0 := mem_orderedBlockList_blockIndexOf partitionPair12Singleton3
      (x := 1) (by decide)
    have hm2 := mem_orderedBlockList_blockIndexOf partitionPair12Singleton3
      (x := 3) (by decide)
    have hp0 := orderedBlockList_mem_parts partitionPair12Singleton3 (i := 0) (by omega)
    have hp1 := orderedBlockList_mem_parts partitionPair12Singleton3 (i := 1) (by omega)
    have hb0 : (orderedBlockList partitionPair12Singleton3)[0] = {1, 2} := by
      change (1 : ℕ) ∈ (orderedBlockList partitionPair12Singleton3)[_] at hm0
      simp only [← canonicalWord_apply partitionPair12Singleton3 0, h0_idx] at hm0
      change (orderedBlockList partitionPair12Singleton3)[0] ∈ ({{1, 2}, {3}} : Finset _) at hp0
      rcases Finset.mem_insert.mp hp0 with h | h
      · exact h
      · rw [Finset.mem_singleton.mp h] at hm0
        exact absurd hm0 (by decide)
    have hb1 : (orderedBlockList partitionPair12Singleton3)[1] = {3} := by
      change (3 : ℕ) ∈ (orderedBlockList partitionPair12Singleton3)[_] at hm2
      simp only [← canonicalWord_apply partitionPair12Singleton3 2, h2_idx] at hm2
      change (orderedBlockList partitionPair12Singleton3)[1] ∈ ({{1, 2}, {3}} : Finset _) at hp1
      rcases Finset.mem_insert.mp hp1 with h | h
      · rw [h] at hm2
        exact absurd hm2 (by decide)
      · exact Finset.mem_singleton.mp h
    exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp [hb0]
      · simp [hb1]
  · rw [canonicalList_def]
    have hval : ∀ i : Fin 3, (canonicalWord partitionPair12Singleton3 i).val =
        ((![0, 0, 1] : Fin 3 → Fin 2) i).val := fun i ↦
      (val_canonicalWordOfCard _ hcard i).symm.trans (congrArg Fin.val (congrFun hcw i))
    simp only [hval]
    decide

/-- The concrete length-10 word `1322141251` over `[5]` (`main.tex`, lines 74–75, 82–83). -/
def exampleWord1322141251 : Fin 10 → Fin 5 := ![0, 2, 1, 1, 0, 3, 0, 1, 4, 0]

/-- Worked example (`main.tex`, lines 74–75, 82–83): `1322141251` has `3` peaks (at 0-based indices
`{0, 4, 7}`, i.e. `132`, `141`, and `251`), `1` symmetric peak (`141` at `4`), and `2` non-symmetric
peaks (`132` at `0` and `251` at `7`). -/
theorem peakCounts_exampleWord1322141251 :
    (List.ofFn fun i : Fin 10 ↦ (exampleWord1322141251 i).val + 1) =
      [1, 3, 2, 2, 1, 4, 1, 2, 5, 1] ∧
    (Finset.range 8).filter (wordIsPeakAt exampleWord1322141251) = {0, 4, 7} ∧
    (Finset.range 8).filter (wordIsSymPeakAt exampleWord1322141251) = {4} ∧
    (Finset.range 8).filter (wordIsNonSymPeakAt exampleWord1322141251) = {0, 7} ∧
    wordPeakCount exampleWord1322141251 = 3 ∧
    wordSymPeakCount exampleWord1322141251 = 1 ∧
    wordNonSymPeakCount exampleWord1322141251 = 2 := by decide

/-- The concrete length-10 restricted growth word representing `1121324323` in $P_{10,4}$
(`main.tex`, lines 186–187). -/
def exampleRGF1121324323 : Fin 10 → Fin 4 := ![0, 0, 1, 0, 2, 1, 3, 2, 1, 2]

/-- Worked example (`main.tex`, lines 186–187): `1121324323` corresponds to a set partition in
$P_{10,4}$ with `4` rises at 1-based indices `{2, 4, 6, 9}`, `4` descents at 1-based indices
`{3, 5, 7, 8}`, and `4` records. -/
theorem stats_exampleRGF1121324323 :
    ∃ hrgf : IsRestrictedGrowth exampleRGF1121324323,
      let P := ((canonicalSeqEquiv 10 4).symm ⟨exampleRGF1121324323, hrgf⟩).1
      P ∈ setPartitionsIcc 10 4 ∧
      canonicalList P = [1, 1, 2, 1, 3, 2, 4, 3, 2, 3] ∧
      ((Finset.range 9).filter (wordIsRiseAt exampleRGF1121324323)).image (· + 1) =
        {2, 4, 6, 9} ∧
      ((Finset.range 9).filter (wordIsDescentAt exampleRGF1121324323)).image (· + 1) =
        {3, 5, 7, 8} ∧
      riseCount P = 4 ∧ descentCount P = 4 ∧ recordCount P = 4 := by
  have hrgf : IsRestrictedGrowth exampleRGF1121324323 := by decide
  refine ⟨hrgf, mem_setPartitionsIcc.mpr
    ((canonicalSeqEquiv 10 4).symm ⟨exampleRGF1121324323, hrgf⟩).2,
    ?_, by decide, by decide, ?_, ?_, ?_⟩
  · have hw := canonicalWordOfCard_canonicalSeqEquiv_symm ⟨exampleRGF1121324323, hrgf⟩
    rw [canonicalList_def]
    have hval : ∀ i : Fin 10,
        (canonicalWord ((canonicalSeqEquiv 10 4).symm ⟨exampleRGF1121324323, hrgf⟩).1 i).val =
          (exampleRGF1121324323 i).val := fun i ↦
      (val_canonicalWordOfCard _ _ i).symm.trans (congrArg Fin.val (congrFun hw i))
    simp only [hval]
    decide
  · rw [riseCount_canonicalSeqEquiv_symm]
    dsimp only
    decide
  · rw [descentCount_canonicalSeqEquiv_symm]
    dsimp only
    decide
  · rw [recordCount_canonicalSeqEquiv_symm]
    dsimp only
    decide

end Papers.arxiv_2401_01687
