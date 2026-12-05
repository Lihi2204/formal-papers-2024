module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Runs in Paperfolding
   Sequences", arXiv:2412.17930, https://arxiv.org/abs/2412.17930, DOI:
   https://doi.org/10.1017/S0004972725100440. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2412_17930.EndPositions

/-!
# Subword Complexity of Infinite Paperfolding Words and Their Run-Length Sequences

Formalizes the exact subword complexity of infinite paperfolding sequences and of their
run-length sequences (`arXiv:2412.17930`, `arxiv2.tex`, Section 3):

1. **Canonical `0`-indexed word views**: `infPfWord0` and `infPfRunLen0` shift the `1`-indexed
   paperfolding word `infPfWord` and run-length sequence `infPfRunLen` to `ℕ → ℤ` and `ℕ → ℕ`,
   together with finiteness of their factor languages at every length.
2. **Allouche's `4 * m` complexity theorem (`m ≥ 7`)**: decomposes
   `oneSidedLanguageOfLength (infPfWord0 g) m` into even-position and odd-position factors
   (`pfEvenFactors`, `pfOddFactors`), proves exact decimation recurrences for `m ≥ 2` giving
   `(pfEvenFactors g m).ncard + (pfOddFactors g m).ncard = 4 * m` for all `m ≥ 1`, and proves
   disjointness for `m ≥ 7` from the period-`2` obstruction `augPf_not_period_two`, yielding
   `IsUnfoldingSeq.oneSidedComplexity_infPfWord0`.
3. **Augmented-word and run-length difference bridges**: shows
   `oneSidedLanguageOfLength (augPf g) m = oneSidedLanguageOfLength (infPfWord0 g) m` for all `m`,
   defines the consecutive-difference map `pfDiffWord : List ℤ → List ℕ`, proves it maps
   `oneSidedLanguageOfLength (augPf (assocSeq f)) (n + 1)` onto
   `oneSidedLanguageOfLength (infPfRunLen0 f) n` and is injective for `n ≥ 3`, yielding
   `oneSidedComplexity (infPfRunLen0 f) n = oneSidedComplexity (infPfWord0 (assocSeq f)) (n + 1)`.
4. **Run-length subword complexity (`4 * n + 4` for `n ≥ 6`), right extensions, and sharpness**:
   establishes `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0`, the base value `28` at `n = 6`,
   the right-extension bound `≤ 2` for `n ≥ 2` (`infPfRunLen0_right_extensions_le_two`), the exact
   count of `4` right-special factors for `n ≥ 6` (`infPfRunLen0_right_special_card`), and
   sharpness at `n = 5` on `regularUnfolding` (`oneSidedComplexity_infPfRunLen0_regular_five_le`,
   `oneSidedComplexity_infPfRunLen0_regular_five_ne`, and
   `five_le_infPfRunLen0_right_special_card_regular_five`).

## Main declarations

- `infPfWord0`, `infPfRunLen0`, `IsUnfoldingSeq.oneSidedLanguageOfLength_infPfWord0_finite`,
  `IsUnfoldingSeq.oneSidedLanguageOfLength_augPf_finite`,
  `IsUnfoldingSeq.oneSidedLanguageOfLength_infPfRunLen0_finite`.
- `pfEvenFactors`, `pfOddFactors`, `IsUnfoldingSeq.ncard_pfEvenFactors_eq`,
  `IsUnfoldingSeq.ncard_pfOddFactors_eq`,
  `IsUnfoldingSeq.ncard_pfEvenFactors_add_ncard_pfOddFactors`,
  `IsUnfoldingSeq.augPf_not_period_two`, `IsUnfoldingSeq.disjoint_pfEvenFactors_pfOddFactors`,
  `IsUnfoldingSeq.oneSidedComplexity_infPfWord0`.
- `IsUnfoldingSeq.oneSidedLanguageOfLength_augPf_eq`, `pfDiffWord`,
  `IsUnfoldingSeq.image_pfDiffWord_oneSidedLanguageOfLength_augPf`,
  `IsUnfoldingSeq.injOn_pfDiffWord_oneSidedLanguageOfLength_augPf`,
  `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_eq`.
- `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0`,
  `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_six`,
  `IsUnfoldingSeq.infPfRunLen0_right_extensions_le_two`,
  `IsUnfoldingSeq.infPfRunLen0_right_special_card`,
  `oneSidedComplexity_infPfRunLen0_regular_five_le`,
  `oneSidedComplexity_infPfRunLen0_regular_five_ne`,
  `five_le_infPfRunLen0_right_special_card_regular_five`.

## Source correspondence

Corresponds to `arxiv2.tex` (`arXiv:2412.17930v2`):
- Section 3 (`arxiv2.tex:571-576`, citing Allouche 1992):
  `IsUnfoldingSeq.oneSidedComplexity_infPfWord0`.
- Section 3 (`arxiv2.tex:577-618`): `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0`,
  `IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_six`,
  `IsUnfoldingSeq.infPfRunLen0_right_extensions_le_two`,
  `IsUnfoldingSeq.infPfRunLen0_right_special_card`.

## Formalization Notes

- At `arxiv2.tex:592-605`, the proof prose states that for every length `n ≥ 5`, a run-length
  sequence has at most four (and in line 592, "exactly four") right-special factors. At `n = 5`
  for the regular paperfolding sequence (`regularUnfolding`), the factor complexity satisfies
  `p(5) ≤ 23` (`oneSidedComplexity_infPfRunLen0_regular_five_le`) while `p(6) = 28`
  (`oneSidedComplexity_infPfRunLen0_six`), and every length-`5` factor has at most two right
  extensions (`infPfRunLen0_right_extensions_le_two`), so there are at least `5` right-special
  factors of length `5` (`five_le_infPfRunLen0_right_special_card_regular_five`). The exact count
  `4` holds for all `n ≥ 6` (`infPfRunLen0_right_special_card`), so the `4 * n + 4` complexity
  formula for `n ≥ 6` holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2412_17930

private lemma list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by
  subst h; rfl

section ZeroIndexedViews

/-- `0`-indexed view of the infinite paperfolding sequence `infPfWord g`:
`infPfWord0 g i = infPfWord g (i + 1)`. -/
def infPfWord0 (g : ℕ → ℤ) (i : ℕ) : ℤ :=
  infPfWord g (i + 1)

lemma infPfWord0_def (g : ℕ → ℤ) (i : ℕ) : infPfWord0 g i = infPfWord g (i + 1) := rfl

@[simp, grind =] lemma infPfWord0_apply (g : ℕ → ℤ) (i : ℕ) :
    infPfWord0 g i = infPfWord g (i + 1) := rfl

lemma IsUnfoldingSeq.infPfWord0_mem {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (i : ℕ) :
    infPfWord0 g i = 1 ∨ infPfWord0 g i = -1 :=
  hg.infPfWord_mem (Nat.le_add_left 1 i)

/-- `0`-indexed view of the infinite paperfolding run-length sequence `infPfRunLen f`:
`infPfRunLen0 f i = infPfRunLen f (i + 1)`. -/
def infPfRunLen0 (f : ℕ → ℤ) (i : ℕ) : ℕ :=
  infPfRunLen f (i + 1)

lemma infPfRunLen0_def (f : ℕ → ℤ) (i : ℕ) : infPfRunLen0 f i = infPfRunLen f (i + 1) := rfl

@[simp, grind =] lemma infPfRunLen0_apply (f : ℕ → ℤ) (i : ℕ) :
    infPfRunLen0 f i = infPfRunLen f (i + 1) := rfl

lemma IsUnfoldingSeq.infPfRunLen0_mem_one_two_three {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (i : ℕ) :
    infPfRunLen0 f i = 1 ∨ infPfRunLen0 f i = 2 ∨ infPfRunLen0 f i = 3 :=
  hf.infPfRunLen_mem_one_two_three (Nat.le_add_left 1 i)

private lemma oneSidedLanguageOfLength_finite_of_mem_pm_one {w : ℕ → ℤ}
    (hw : ∀ i : ℕ, w i = 1 ∨ w i = -1) (m : ℕ) :
    (InfiniteWord.oneSidedLanguageOfLength w m).Finite := by
  refine (Set.finite_range (fun v : Fin m → Bool ↦
    List.ofFn fun k : Fin m ↦ if v k then (1 : ℤ) else -1)).subset ?_
  rintro u ⟨i, rfl⟩
  refine ⟨fun k : Fin m ↦ decide (w (i + k) = 1), ?_⟩
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [List.length_ofFn] at hj
  simp only [List.getElem_ofFn, InfiniteWord.getElem_infSlice, decide_eq_true_eq]
  rcases hw (i + j) with h | h <;> simp [h]

/-- For every unfolding sequence `g`, the set of length-`m` factors of `infPfWord0 g` is finite. -/
theorem IsUnfoldingSeq.oneSidedLanguageOfLength_infPfWord0_finite {g : ℕ → ℤ}
    (hg : IsUnfoldingSeq g) (m : ℕ) :
    (InfiniteWord.oneSidedLanguageOfLength (infPfWord0 g) m).Finite :=
  oneSidedLanguageOfLength_finite_of_mem_pm_one hg.infPfWord0_mem m

/-- For every unfolding sequence `g`, the set of length-`m` factors of `augPf g` is finite. -/
theorem IsUnfoldingSeq.oneSidedLanguageOfLength_augPf_finite {g : ℕ → ℤ}
    (hg : IsUnfoldingSeq g) (m : ℕ) :
    (InfiniteWord.oneSidedLanguageOfLength (augPf g) m).Finite :=
  oneSidedLanguageOfLength_finite_of_mem_pm_one hg.augPf_mem m

/-- For every unfolding sequence `f`, the set of length-`n` factors of `infPfRunLen0 f` is
finite. -/
theorem IsUnfoldingSeq.oneSidedLanguageOfLength_infPfRunLen0_finite {f : ℕ → ℤ}
    (hf : IsUnfoldingSeq f) (n : ℕ) :
    (InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n).Finite := by
  refine (Set.finite_range (fun v : Fin n → Fin 3 ↦
    List.ofFn fun k : Fin n ↦ (v k : ℕ) + 1)).subset ?_
  rintro u ⟨i, rfl⟩
  refine ⟨fun k : Fin n ↦ ⟨infPfRunLen0 f (i + k) - 1, ?_⟩, ?_⟩
  · rcases hf.infPfRunLen0_mem_one_two_three (i + k) with h | h | h <;> omega
  · refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [List.length_ofFn] at hj
    simp only [List.getElem_ofFn, InfiniteWord.getElem_infSlice]
    rcases hf.infPfRunLen0_mem_one_two_three (i + j) with h | h | h <;> omega

end ZeroIndexedViews

section AlloucheComplexity

/-- Length-`m` factors of `infPfWord0 g` beginning at an even `1`-indexed position `2 * b`
(`b ≥ 1`), i.e., `0`-indexed position `2 * b - 1`. -/
def pfEvenFactors (g : ℕ → ℤ) (m : ℕ) : Set (List ℤ) :=
  {u | ∃ b : ℕ, 1 ≤ b ∧ InfiniteWord.infSlice (infPfWord0 g) (2 * b - 1) m = u}

lemma pfEvenFactors_def (g : ℕ → ℤ) (m : ℕ) :
    pfEvenFactors g m =
      {u | ∃ b : ℕ, 1 ≤ b ∧ InfiniteWord.infSlice (infPfWord0 g) (2 * b - 1) m = u} := rfl

@[simp, grind =] lemma mem_pfEvenFactors_iff {g : ℕ → ℤ} {m : ℕ} {u : List ℤ} :
    u ∈ pfEvenFactors g m ↔
      ∃ b : ℕ, 1 ≤ b ∧ InfiniteWord.infSlice (infPfWord0 g) (2 * b - 1) m = u := Iff.rfl

/-- Length-`m` factors of `infPfWord0 g` beginning at an odd `1`-indexed position `2 * a + 1`,
i.e., `0`-indexed position `2 * a`. -/
def pfOddFactors (g : ℕ → ℤ) (m : ℕ) : Set (List ℤ) :=
  {u | ∃ a : ℕ, InfiniteWord.infSlice (infPfWord0 g) (2 * a) m = u}

lemma pfOddFactors_def (g : ℕ → ℤ) (m : ℕ) :
    pfOddFactors g m = {u | ∃ a : ℕ, InfiniteWord.infSlice (infPfWord0 g) (2 * a) m = u} := rfl

@[simp, grind =] lemma mem_pfOddFactors_iff {g : ℕ → ℤ} {m : ℕ} {u : List ℤ} :
    u ∈ pfOddFactors g m ↔ ∃ a : ℕ, InfiniteWord.infSlice (infPfWord0 g) (2 * a) m = u := Iff.rfl

lemma pfEvenFactors_subset_language (g : ℕ → ℤ) (m : ℕ) :
    pfEvenFactors g m ⊆ InfiniteWord.oneSidedLanguageOfLength (infPfWord0 g) m :=
  fun _ ⟨b, _, hu⟩ ↦ ⟨2 * b - 1, hu⟩

lemma pfOddFactors_subset_language (g : ℕ → ℤ) (m : ℕ) :
    pfOddFactors g m ⊆ InfiniteWord.oneSidedLanguageOfLength (infPfWord0 g) m :=
  fun _ ⟨a, hu⟩ ↦ ⟨2 * a, hu⟩

lemma oneSidedLanguageOfLength_infPfWord0_eq_union (g : ℕ → ℤ) (m : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength (infPfWord0 g) m =
      pfEvenFactors g m ∪ pfOddFactors g m := by
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · right
      exact ⟨i / 2, by rw [show 2 * (i / 2) = i by omega]⟩
    · left
      exact ⟨i / 2 + 1, by omega, by rw [show 2 * (i / 2 + 1) - 1 = i by omega]⟩
  · rintro (hu | hu)
    · exact pfEvenFactors_subset_language g m hu
    · exact pfOddFactors_subset_language g m hu

lemma IsUnfoldingSeq.pfEvenFactors_finite {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (m : ℕ) :
    (pfEvenFactors g m).Finite :=
  (hg.oneSidedLanguageOfLength_infPfWord0_finite m).subset (pfEvenFactors_subset_language g m)

lemma IsUnfoldingSeq.pfOddFactors_finite {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (m : ℕ) :
    (pfOddFactors g m).Finite :=
  (hg.oneSidedLanguageOfLength_infPfWord0_finite m).subset (pfOddFactors_subset_language g m)

lemma IsUnfoldingSeq.pfEvenFactors_one {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) :
    pfEvenFactors g 1 = {[1], [-1]} := by
  have hg2 : infPfWord g (2 * 1 - 1 + 1) = g 1 := by
    rw [show 2 * 1 - 1 + 1 = 2 * 1 by omega, infPfWord_two_mul g le_rfl]
    simpa using infPfWord_two_pow (fun i ↦ g (i + 1)) 0
  have hg6 : infPfWord g (2 * 3 - 1 + 1) = -g 1 := by
    rw [show 2 * 3 - 1 + 1 = 2 * 3 by omega, infPfWord_two_mul g (by omega)]
    simpa using (infPfWord_three_mul_two_pow (fun i ↦ g (i + 1)) 0).trans
      (congrArg (-·) (infPfWord_two_pow (fun i ↦ g (i + 1)) 0))
  ext u
  simp only [mem_pfEvenFactors_iff, InfiniteWord.infSlice_one, infPfWord0_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases hg.infPfWord_mem (n := 2 * b - 1 + 1) (by omega) with h | h <;> simp [h]
  · rintro (rfl | rfl) <;> rcases hg 1 with h1 | h1
    · exact ⟨1, le_rfl, by simp [hg2, h1]⟩
    · exact ⟨3, by omega, by simp [hg6, h1]⟩
    · exact ⟨3, by omega, by simp [hg6, h1]⟩
    · exact ⟨1, le_rfl, by simp [hg2, h1]⟩

lemma IsUnfoldingSeq.pfOddFactors_one {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) :
    pfOddFactors g 1 = {[1], [-1]} := by
  ext u
  simp only [mem_pfOddFactors_iff, InfiniteWord.infSlice_one, infPfWord0_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rcases hg.infPfWord_mem (n := 2 * a + 1) (by omega) with h | h <;> simp [h]
  · rintro (rfl | rfl) <;> rcases hg 0 with h0 | h0
    · exact ⟨0, by rw [infPfWord_two_mul_add_one_mod]; simp [h0]⟩
    · exact ⟨1, by rw [infPfWord_two_mul_add_one_mod]; simp [h0]⟩
    · exact ⟨1, by rw [infPfWord_two_mul_add_one_mod]; simp [h0]⟩
    · exact ⟨0, by rw [infPfWord_two_mul_add_one_mod]; simp [h0]⟩

lemma IsUnfoldingSeq.ncard_pfEvenFactors_one {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) :
    (pfEvenFactors g 1).ncard = 2 := by
  rw [hg.pfEvenFactors_one, Set.ncard_pair (by decide)]

lemma IsUnfoldingSeq.ncard_pfOddFactors_one {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) :
    (pfOddFactors g 1).ncard = 2 := by
  rw [hg.pfOddFactors_one, Set.ncard_pair (by decide)]

private def interleaveParity (p : ℕ) (s : ℤ) (m : ℕ) (w : List ℤ) : List ℤ :=
  List.ofFn fun j : Fin m ↦
    if j.1 % 2 = p then w.getD (j.1 / 2) 0
    else if (j.1 / 2) % 2 = 0 then s else -s

private lemma interleaveParity_injOn {p : ℕ} (hp : p = 0 ∨ p = 1) (s : ℤ) (m : ℕ)
    {S : Set (List ℤ)} (hS : ∀ w ∈ S, w.length = (m + 1 - p) / 2) :
    S.InjOn (interleaveParity p s m) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  have hlen₁ : w₁.length = (m + 1 - p) / 2 := hS w₁ hw₁
  have hlen₂ : w₂.length = (m + 1 - p) / 2 := hS w₂ hw₂
  refine List.ext_getElem (by omega) fun t ht₁ ht₂ ↦ ?_
  have hget := list_getElem_of_eq hEq (i := 2 * t + p)
    (by simp [interleaveParity]; omega) (by simp [interleaveParity]; omega)
  simp only [interleaveParity, List.getElem_ofFn, show (2 * t + p) % 2 = p by omega, ↓reduceIte,
    show (2 * t + p) / 2 = t by omega, List.getD_eq_getElem?_getD] at hget
  rw [List.getElem?_eq_getElem ht₁, List.getElem?_eq_getElem ht₂] at hget
  simpa using hget

private lemma interleaveParity_ne_neg {p : ℕ} (hp : p = 0 ∨ p = 1) {s : ℤ} (hs : s ≠ 0) {m : ℕ}
    (hm : 2 - p ≤ m) (w₁ w₂ : List ℤ) :
    interleaveParity p s m w₁ ≠ interleaveParity p (-s) m w₂ := by
  intro hEq
  have hget := list_getElem_of_eq hEq (i := 1 - p)
    (by simp [interleaveParity]; omega) (by simp [interleaveParity]; omega)
  simp only [interleaveParity, List.getElem_ofFn, show (1 - p) % 2 ≠ p by omega, ↓reduceIte,
    show (1 - p) / 2 = 0 by omega] at hget
  omega

private lemma interleaveParity_even_infSlice (g : ℕ → ℤ) (m b : ℕ) (hb : 1 ≤ b) :
    interleaveParity 0 (if b % 2 = 0 then g 0 else -g 0) m
        (InfiniteWord.infSlice (infPfWord0 fun i ↦ g (i + 1)) (b - 1) ((m + 1) / 2)) =
      InfiniteWord.infSlice (infPfWord0 g) (2 * b - 1) m := by
  refine List.ext_getElem (by simp [interleaveParity]) fun j hj₁ hj₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hj₂
  simp only [interleaveParity, List.getElem_ofFn, InfiniteWord.getElem_infSlice, infPfWord0_apply]
  by_cases hmod : j % 2 = 0 <;> simp only [hmod, ↓reduceIte]
  · have ht : j / 2 < (m + 1) / 2 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ht]), Option.getD_some,
      InfiniteWord.getElem_infSlice, infPfWord0_apply,
      show 2 * b - 1 + j + 1 = 2 * (b + j / 2) by omega, infPfWord_two_mul g (by omega)]
    congr 1; omega
  · rw [show 2 * b - 1 + j + 1 = 2 * (b + j / 2) + 1 by omega, infPfWord_two_mul_add_one_mod]
    split_ifs <;> omega

private lemma interleaveParity_odd_infSlice (g : ℕ → ℤ) (m a : ℕ) :
    interleaveParity 1 (if a % 2 = 0 then g 0 else -g 0) m
        (InfiniteWord.infSlice (infPfWord0 fun i ↦ g (i + 1)) a (m / 2)) =
      InfiniteWord.infSlice (infPfWord0 g) (2 * a) m := by
  refine List.ext_getElem (by simp [interleaveParity]) fun j hj₁ hj₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at hj₂
  simp only [interleaveParity, List.getElem_ofFn, InfiniteWord.getElem_infSlice, infPfWord0_apply]
  by_cases hmod : j % 2 = 1 <;> simp only [hmod, ↓reduceIte]
  · have ht : j / 2 < m / 2 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [ht]), Option.getD_some,
      InfiniteWord.getElem_infSlice, infPfWord0_apply,
      show 2 * a + j + 1 = 2 * (a + 1 + j / 2) by omega, infPfWord_two_mul g (by omega)]
    congr 1; omega
  · rw [show 2 * a + j + 1 = 2 * (a + j / 2) + 1 by omega, infPfWord_two_mul_add_one_mod]
    split_ifs <;> omega

/-- Decimation recurrence for even-position factors of `infPfWord0 g` at length `m ≥ 2`. -/
theorem IsUnfoldingSeq.ncard_pfEvenFactors_eq {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {m : ℕ}
    (hm : 2 ≤ m) :
    (pfEvenFactors g m).ncard =
      (pfEvenFactors (fun i ↦ g (i + 1)) ((m + 1) / 2)).ncard +
        (pfOddFactors (fun i ↦ g (i + 1)) ((m + 1) / 2)).ncard := by
  set g' := fun i ↦ g (i + 1)
  have hg' : IsUnfoldingSeq g' := hg.tail
  have hdecomp : pfEvenFactors g m =
      interleaveParity 0 (g 0) m '' pfEvenFactors g' ((m + 1) / 2) ∪
        interleaveParity 0 (-g 0) m '' pfOddFactors g' ((m + 1) / 2) := by
    ext u
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one b with h | h
      · left
        refine ⟨_, ⟨b / 2, by omega, rfl⟩, ?_⟩
        simpa [h, show 2 * (b / 2) - 1 = b - 1 by omega] using
          interleaveParity_even_infSlice g m b hb
      · right
        refine ⟨_, ⟨b / 2, rfl⟩, ?_⟩
        simpa [h, show 2 * (b / 2) = b - 1 by omega] using
          interleaveParity_even_infSlice g m b hb
    · rintro (⟨_, ⟨b, hb, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
      · refine ⟨2 * b, by omega, ?_⟩
        simpa [show (2 * b) % 2 = 0 by omega] using
          (interleaveParity_even_infSlice g m (2 * b) (by omega)).symm
      · refine ⟨2 * a + 1, by omega, ?_⟩
        simpa [show (2 * a + 1) % 2 = 1 by omega] using
          (interleaveParity_even_infSlice g m (2 * a + 1) (by omega)).symm
  have hg0 : g 0 ≠ 0 := by rcases hg 0 with h | h <;> omega
  have hdisj : Disjoint (interleaveParity 0 (g 0) m '' pfEvenFactors g' ((m + 1) / 2))
      (interleaveParity 0 (-g 0) m '' pfOddFactors g' ((m + 1) / 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, hEq⟩
    exact interleaveParity_ne_neg (Or.inl rfl) hg0 hm w₁ w₂ hEq.symm
  have hinjE : (pfEvenFactors g' ((m + 1) / 2)).InjOn (interleaveParity 0 (g 0) m) :=
    interleaveParity_injOn (Or.inl rfl) (g 0) m fun w ⟨b, _, hw⟩ ↦ by
      rw [← hw, InfiniteWord.length_infSlice]; omega
  have hinjO : (pfOddFactors g' ((m + 1) / 2)).InjOn (interleaveParity 0 (-g 0) m) :=
    interleaveParity_injOn (Or.inl rfl) (-g 0) m fun w ⟨a, hw⟩ ↦ by
      rw [← hw, InfiniteWord.length_infSlice]; omega
  rw [hdecomp, Set.ncard_union_eq hdisj ((hg'.pfEvenFactors_finite _).image _)
    ((hg'.pfOddFactors_finite _).image _), hinjE.ncard_image, hinjO.ncard_image]

/-- Decimation recurrence for odd-position factors of `infPfWord0 g` at length `m ≥ 2`. -/
theorem IsUnfoldingSeq.ncard_pfOddFactors_eq {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) {m : ℕ}
    (hm : 2 ≤ m) :
    (pfOddFactors g m).ncard =
      (pfEvenFactors (fun i ↦ g (i + 1)) (m / 2)).ncard +
        (pfOddFactors (fun i ↦ g (i + 1)) (m / 2)).ncard := by
  set g' := fun i ↦ g (i + 1)
  have hg' : IsUnfoldingSeq g' := hg.tail
  have hdecomp : pfOddFactors g m =
      interleaveParity 1 (-g 0) m '' pfEvenFactors g' (m / 2) ∪
        interleaveParity 1 (g 0) m '' pfOddFactors g' (m / 2) := by
    ext u
    constructor
    · rintro ⟨a, rfl⟩
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · right
        refine ⟨_, ⟨a / 2, rfl⟩, ?_⟩
        simpa [h, show 2 * (a / 2) = a by omega] using interleaveParity_odd_infSlice g m a
      · left
        refine ⟨_, ⟨a / 2 + 1, by omega, rfl⟩, ?_⟩
        simpa [h, show 2 * (a / 2 + 1) - 1 = a by omega] using interleaveParity_odd_infSlice g m a
    · rintro (⟨_, ⟨b, hb, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
      · refine ⟨2 * b - 1, ?_⟩
        simpa [show (2 * b - 1) % 2 = 1 by omega] using
          (interleaveParity_odd_infSlice g m (2 * b - 1)).symm
      · refine ⟨2 * a, ?_⟩
        simpa [show (2 * a) % 2 = 0 by omega] using
          (interleaveParity_odd_infSlice g m (2 * a)).symm
  have hg0 : g 0 ≠ 0 := by rcases hg 0 with h | h <;> omega
  have hdisj : Disjoint (interleaveParity 1 (-g 0) m '' pfEvenFactors g' (m / 2))
      (interleaveParity 1 (g 0) m '' pfOddFactors g' (m / 2)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, hEq⟩
    exact interleaveParity_ne_neg (Or.inr rfl) hg0 (by omega) w₂ w₁ hEq
  have hinjE : (pfEvenFactors g' (m / 2)).InjOn (interleaveParity 1 (-g 0) m) :=
    interleaveParity_injOn (Or.inr rfl) (-g 0) m fun w ⟨b, _, hw⟩ ↦ by
      rw [← hw, InfiniteWord.length_infSlice]; omega
  have hinjO : (pfOddFactors g' (m / 2)).InjOn (interleaveParity 1 (g 0) m) :=
    interleaveParity_injOn (Or.inr rfl) (g 0) m fun w ⟨a, hw⟩ ↦ by
      rw [← hw, InfiniteWord.length_infSlice]; omega
  rw [hdecomp, Set.ncard_union_eq hdisj ((hg'.pfEvenFactors_finite _).image _)
    ((hg'.pfOddFactors_finite _).image _), hinjE.ncard_image, hinjO.ncard_image]

/-- For every unfolding sequence `g` and every length `m ≥ 1`, the sum of the cardinalities of
even-position and odd-position factors of `infPfWord0 g` equals `4 * m`. -/
theorem IsUnfoldingSeq.ncard_pfEvenFactors_add_ncard_pfOddFactors {g : ℕ → ℤ}
    (hg : IsUnfoldingSeq g) {m : ℕ} (hm : 1 ≤ m) :
    (pfEvenFactors g m).ncard + (pfOddFactors g m).ncard = 4 * m := by
  induction m using Nat.strongRecOn generalizing g with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [hg.ncard_pfEvenFactors_one, hg.ncard_pfOddFactors_one]
    · have hm2 : 2 ≤ m := hlt
      rw [hg.ncard_pfEvenFactors_eq hm2, hg.ncard_pfOddFactors_eq hm2,
        ih ((m + 1) / 2) (by omega) hg.tail (by omega),
        ih (m / 2) (by omega) hg.tail (by omega)]
      omega

/-- No four consecutive entries of `augPf g` can be `2`-periodic (`w_i = w_{i+2}` and
`w_{i+1} = w_{i+3}`), because every consecutive odd pair has opposite signs. -/
theorem IsUnfoldingSeq.augPf_not_period_two {g : ℕ → ℤ} (hg : IsUnfoldingSeq g) (i : ℕ) :
    ¬ (augPf g (i + 2) = augPf g i ∧ augPf g (i + 3) = augPf g (i + 1)) := by
  rintro ⟨h0, h1⟩
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have hodd := augPf_odd_step_two g (i / 2)
    rw [show 2 * (i / 2) + 3 = i + 3 by omega, show 2 * (i / 2) + 1 = i + 1 by omega] at hodd
    have hmem := hg.augPf_mem (i + 1)
    omega
  · have hodd := augPf_odd_step_two g (i / 2)
    rw [show 2 * (i / 2) + 3 = i + 2 by omega, show 2 * (i / 2) + 1 = i by omega] at hodd
    have hmem := hg.augPf_mem i
    omega

/-- For every unfolding sequence `g` and every length `m ≥ 7`, even-position and odd-position
factors of `infPfWord0 g` are disjoint. -/
theorem IsUnfoldingSeq.disjoint_pfEvenFactors_pfOddFactors {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    {m : ℕ} (hm : 7 ≤ m) :
    Disjoint (pfEvenFactors g m) (pfOddFactors g m) := by
  rw [Set.disjoint_left]
  rintro u ⟨b, hb, rfl⟩ ⟨a, hEq⟩
  have hget : ∀ k < m, infPfWord g (2 * b + k) = infPfWord g (2 * a + 1 + k) := fun k hk ↦ by
    have hk' := list_getElem_of_eq hEq.symm (i := k) (by simp [hk]) (by simp [hk])
    simp only [InfiniteWord.getElem_infSlice, infPfWord0_apply] at hk'
    simpa [show 2 * b - 1 + k + 1 = 2 * b + k by omega,
      show 2 * a + k + 1 = 2 * a + 1 + k by omega] using hk'
  have heven : ∀ t : ℕ, 2 * t < m →
      infPfWord (fun i ↦ g (i + 1)) (b + t) = infPfWord g (2 * (a + t) + 1) := fun t ht ↦ by
    have h := hget (2 * t) ht
    rw [show 2 * b + 2 * t = 2 * (b + t) by omega, infPfWord_two_mul g (by omega),
      show 2 * a + 1 + 2 * t = 2 * (a + t) + 1 by omega] at h
    exact h
  have h0 := heven 0 (by omega)
  have h1 := heven 1 (by omega)
  have h2 := heven 2 (by omega)
  have h3 := heven 3 (by omega)
  have hs02 : infPfWord g (2 * (a + 2) + 1) = infPfWord g (2 * (a + 0) + 1) := by
    rw [infPfWord_two_mul_add_one_mod, infPfWord_two_mul_add_one_mod]
    split_ifs <;> omega
  have hs13 : infPfWord g (2 * (a + 3) + 1) = infPfWord g (2 * (a + 1) + 1) := by
    rw [infPfWord_two_mul_add_one_mod, infPfWord_two_mul_add_one_mod]
    split_ifs <;> omega
  refine hg.tail.augPf_not_period_two b ⟨?_, ?_⟩
  · rw [augPf_of_one_le _ (by omega), augPf_of_one_le _ hb, h2, hs02, ← h0, Nat.add_zero]
  · rw [augPf_of_one_le _ (by omega), augPf_of_one_le _ (by omega), h3, hs13, ← h1]

/-- Allouche's complexity theorem: for every unfolding sequence `g` and every `m ≥ 7`, the subword
complexity of `infPfWord0 g` at length `m` is `4 * m`. -/
theorem IsUnfoldingSeq.oneSidedComplexity_infPfWord0 {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    {m : ℕ} (hm : 7 ≤ m) :
    InfiniteWord.oneSidedComplexity (infPfWord0 g) m = 4 * m := by
  rw [InfiniteWord.oneSidedComplexity_def, oneSidedLanguageOfLength_infPfWord0_eq_union,
    Set.ncard_union_eq (hg.disjoint_pfEvenFactors_pfOddFactors hm)
      (hg.pfEvenFactors_finite m) (hg.pfOddFactors_finite m),
    hg.ncard_pfEvenFactors_add_ncard_pfOddFactors (by omega)]

end AlloucheComplexity

section ComplexityBridge

/-- For every unfolding sequence `g` and every length `m`, the augmented sequence `augPf g` has
the exact same length-`m` factors as `infPfWord0 g`. -/
theorem IsUnfoldingSeq.oneSidedLanguageOfLength_augPf_eq {g : ℕ → ℤ} (hg : IsUnfoldingSeq g)
    (m : ℕ) :
    InfiniteWord.oneSidedLanguageOfLength (augPf g) m =
      InfiniteWord.oneSidedLanguageOfLength (infPfWord0 g) m := by
  ext u
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | zero =>
      have hq : ∃ q : ℕ, 1 ≤ q ∧ infPfWord g (q * 2 ^ (m + 1)) = 1 := by
        rcases hg (m + 1) with h1 | h1
        · exact ⟨1, le_rfl, by simpa using h1⟩
        · refine ⟨3, by omega, ?_⟩
          rw [infPfWord_three_mul_two_pow, infPfWord_two_pow, h1]; rfl
      rcases hq with ⟨q, hq1, hq_val⟩
      have hpos : 1 ≤ q * 2 ^ (m + 1) := Nat.mul_pos hq1 Nat.one_le_two_pow
      refine ⟨q * 2 ^ (m + 1) - 1, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
      rw [InfiniteWord.length_infSlice] at ht
      simp only [InfiniteWord.getElem_infSlice, infPfWord0_apply, Nat.zero_add]
      cases t with
      | zero =>
        rw [show q * 2 ^ (m + 1) - 1 + 0 + 1 = q * 2 ^ (m + 1) by omega, hq_val, augPf_zero]
      | succ k =>
        have hlt : k + 1 < 2 ^ m := lt_trans ht Nat.lt_two_pow_self
        rw [show q * 2 ^ (m + 1) - 1 + (k + 1) + 1 = q * 2 ^ (m + 1) + (k + 1) by omega,
          infPfWord_two_pow_mul_add g q (by omega) hlt, augPf_succ]
    | succ k =>
      refine ⟨k, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
      simp only [InfiniteWord.getElem_infSlice, infPfWord0_apply]
      rw [show k + t + 1 = k + 1 + t by omega, augPf_of_one_le g (by omega)]
  · rintro ⟨i, rfl⟩
    refine ⟨i + 1, List.ext_getElem (by simp) fun t ht _ ↦ ?_⟩
    simp only [InfiniteWord.getElem_infSlice, infPfWord0_apply]
    rw [show i + 1 + t = i + t + 1 by omega, augPf_of_one_le g (by omega)]

/-- Consecutive-difference encoding `pfDiffWord : List ℤ → List ℕ`, mapping `[w_0, ..., w_n]` to
`[((4 + w_{t+1} - w_t) / 2).toNat]_{t < n}`. -/
def pfDiffWord : List ℤ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => ((4 + b - a) / 2).toNat :: pfDiffWord (b :: rest)

lemma pfDiffWord_def (w : List ℤ) :
    pfDiffWord w = match w with
      | [] => []
      | [_] => []
      | a :: b :: rest => ((4 + b - a) / 2).toNat :: pfDiffWord (b :: rest) := by
  rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

@[simp, grind =] lemma pfDiffWord_nil : pfDiffWord [] = [] := rfl

@[simp, grind =] lemma pfDiffWord_singleton (a : ℤ) : pfDiffWord [a] = [] := rfl

@[simp, grind =] lemma pfDiffWord_cons_cons (a b : ℤ) (rest : List ℤ) :
    pfDiffWord (a :: b :: rest) = ((4 + b - a) / 2).toNat :: pfDiffWord (b :: rest) := rfl

@[simp, grind =] lemma length_pfDiffWord (w : List ℤ) : (pfDiffWord w).length = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [pfDiffWord_cons_cons, List.length_cons] at ih ⊢
      omega

lemma getElem_pfDiffWord (w : List ℤ) {t : ℕ} (ht : t < (pfDiffWord w).length) :
    (pfDiffWord w)[t] =
      ((4 + w[t + 1]'(by rw [length_pfDiffWord] at ht; omega) -
        w[t]'(by rw [length_pfDiffWord] at ht; omega)) / 2).toNat := by
  induction w generalizing t with
  | nil => simp at ht
  | cons a rest ih =>
    cases rest with
    | nil => simp at ht
    | cons b tail =>
      cases t with
      | zero => rfl
      | succ k =>
        simp only [pfDiffWord_cons_cons, List.getElem_cons_succ]
        exact ih (by simpa using ht)

lemma IsUnfoldingSeq.pfDiffWord_infSlice_augPf {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) (i n : ℕ) :
    pfDiffWord (InfiniteWord.infSlice (augPf (Papers.arxiv_2412_17930.assocSeq f)) i (n + 1)) =
      InfiniteWord.infSlice (infPfRunLen0 f) i n := by
  refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
  rw [InfiniteWord.length_infSlice] at ht₂
  rw [getElem_pfDiffWord _ ht₁, InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice,
    InfiniteWord.getElem_infSlice, infPfRunLen0_apply]
  have h2 := hf.two_mul_infPfRunLen (n := i + t + 1) (by omega)
  rw [show i + t + 1 - 1 = i + t by omega] at h2
  rw [show i + (t + 1) = i + t + 1 by omega]
  omega

/-- `pfDiffWord` maps the length-`(n + 1)` factor language of `augPf (assocSeq f)` onto the
length-`n` factor language of `infPfRunLen0 f`. -/
theorem IsUnfoldingSeq.image_pfDiffWord_oneSidedLanguageOfLength_augPf {f : ℕ → ℤ}
    (hf : IsUnfoldingSeq f) (n : ℕ) :
    pfDiffWord '' InfiniteWord.oneSidedLanguageOfLength
        (augPf (Papers.arxiv_2412_17930.assocSeq f)) (n + 1) =
      InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (hf.pfDiffWord_infSlice_augPf i n).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, hf.pfDiffWord_infSlice_augPf i n⟩

private lemma pfDiffWord_eq_imp_eq_or_all_eq {u v : List ℤ} {n : ℕ}
    (hu_len : u.length = n + 1) (hv_len : v.length = n + 1)
    (hu_mem : ∀ k (hk : k < u.length), u[k] = 1 ∨ u[k] = -1)
    (hv_mem : ∀ k (hk : k < v.length), v[k] = 1 ∨ v[k] = -1)
    (hdiff : pfDiffWord u = pfDiffWord v) :
    u = v ∨ (∀ t (ht : t < n), u[t + 1]'(by omega) = u[t]'(by omega)) := by
  have hstep : ∀ t (ht : t < n),
      u[t + 1]'(by omega) - u[t]'(by omega) = v[t + 1]'(by omega) - v[t]'(by omega) ∧
        (u[t + 1]'(by omega) ≠ u[t]'(by omega) → u[t]'(by omega) = v[t]'(by omega)) := by
    intro t ht
    have hdt : (pfDiffWord u)[t]'(by rw [length_pfDiffWord]; omega) =
        (pfDiffWord v)[t]'(by rw [length_pfDiffWord]; omega) :=
      list_getElem_of_eq hdiff (by rw [length_pfDiffWord]; omega)
        (by rw [length_pfDiffWord]; omega)
    rw [getElem_pfDiffWord u, getElem_pfDiffWord v] at hdt
    have hua := hu_mem t (by omega)
    have hub := hu_mem (t + 1) (by omega)
    have hva := hv_mem t (by omega)
    have hvb := hv_mem (t + 1) (by omega)
    omega
  have hconst_diff : ∀ k (hk : k ≤ n),
      u[k]'(by omega) - v[k]'(by omega) = u[0]'(by omega) - v[0]'(by omega) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hs := (hstep k (by omega)).1
      have hprev := ih (by omega)
      omega
  by_cases h0 : u[0]'(by omega) = v[0]'(by omega)
  · left
    refine List.ext_getElem (by omega) fun k hk₁ hk₂ ↦ ?_
    have hc := hconst_diff k (by omega)
    omega
  · right
    intro t ht
    by_contra hne
    have heq := (hstep t ht).2 hne
    have hc := hconst_diff t (by omega)
    omega

/-- For every unfolding sequence `g` and every `n ≥ 3`, `pfDiffWord` is injective on the
length-`(n + 1)` factors of `augPf g`. -/
theorem IsUnfoldingSeq.injOn_pfDiffWord_oneSidedLanguageOfLength_augPf {g : ℕ → ℤ}
    (hg : IsUnfoldingSeq g) {n : ℕ} (hn : 3 ≤ n) :
    (InfiniteWord.oneSidedLanguageOfLength (augPf g) (n + 1)).InjOn pfDiffWord := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hdiff
  have hmem : ∀ (r : ℕ) (k : ℕ) (hk : k < (InfiniteWord.infSlice (augPf g) r (n + 1)).length),
      (InfiniteWord.infSlice (augPf g) r (n + 1))[k] = 1 ∨
        (InfiniteWord.infSlice (augPf g) r (n + 1))[k] = -1 := fun r k hk ↦ by
    rw [InfiniteWord.getElem_infSlice]
    exact hg.augPf_mem (r + k)
  rcases pfDiffWord_eq_imp_eq_or_all_eq (InfiniteWord.length_infSlice _ _ _)
      (InfiniteWord.length_infSlice _ _ _) (hmem i) (hmem j) hdiff with hEq | hall
  · exact hEq
  · exfalso
    have h01 := hall 0 (by omega)
    have h12 := hall 1 (by omega)
    have h23 := hall 2 (by omega)
    simp only [InfiniteWord.getElem_infSlice, Nat.add_zero, Nat.zero_add,
      show i + (1 + 1) = i + 2 by omega, show i + (2 + 1) = i + 3 by omega] at h01 h12 h23
    exact hg.augPf_not_period_two i ⟨by omega, by omega⟩

/-- For every unfolding sequence `f` and every `n ≥ 3`, the subword complexity of `infPfRunLen0 f`
at length `n` equals that of `infPfWord0 (assocSeq f)` at length `n + 1`. -/
theorem IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_eq {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 3 ≤ n) :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 f) n =
      InfiniteWord.oneSidedComplexity
        (infPfWord0 (Papers.arxiv_2412_17930.assocSeq f)) (n + 1) := by
  rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def,
    ← hf.image_pfDiffWord_oneSidedLanguageOfLength_augPf n,
    (hf.assocSeq.injOn_pfDiffWord_oneSidedLanguageOfLength_augPf hn).ncard_image,
    hf.assocSeq.oneSidedLanguageOfLength_augPf_eq (n + 1)]

end ComplexityBridge

section RunLengthComplexity

/-- For every unfolding sequence `f` and every `n ≥ 6`, the subword complexity of the run-length
sequence `infPfRunLen0 f` at length `n` equals `4 * n + 4`. -/
theorem IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0 {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 6 ≤ n) :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 f) n = 4 * n + 4 := by
  rw [hf.oneSidedComplexity_infPfRunLen0_eq (by omega),
    hf.assocSeq.oneSidedComplexity_infPfWord0 (by omega)]
  omega

/-- For every unfolding sequence `f`, the run-length sequence `infPfRunLen0 f` has exactly `28`
factors of length `6`. -/
theorem IsUnfoldingSeq.oneSidedComplexity_infPfRunLen0_six {f : ℕ → ℤ} (hf : IsUnfoldingSeq f) :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 f) 6 = 28 := by
  simpa using hf.oneSidedComplexity_infPfRunLen0 (n := 6) le_rfl

/-- Every factor `x` of length `n ≥ 2` of the run-length sequence `infPfRunLen0 f` has at most
`2` distinct single-letter right extensions in `infPfRunLen0 f`. -/
theorem IsUnfoldingSeq.infPfRunLen0_right_extensions_le_two {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 2 ≤ n) {x : List ℕ}
    (hx : x ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n) :
    {a : ℕ | x ++ [a] ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) (n + 1)}.ncard ≤
      2 := by
  set S : Set ℕ :=
    {a : ℕ | x ++ [a] ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) (n + 1)}
  have hxlen : x.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hx
  have hslice : ∀ {i a}, InfiniteWord.infSlice (infPfRunLen0 f) i (n + 1) = x ++ [a] →
      InfiniteWord.infSlice (infPfRunLen0 f) i n = x ∧ infPfRunLen0 f (i + n) = a := by
    intro i a h
    refine ⟨?_, ?_⟩
    · have ht := congrArg (List.take n) h
      rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n),
        List.take_append_of_le_length hxlen.ge, List.take_of_length_le hxlen.le] at ht
      exact ht
    · have hget := list_getElem_of_eq h (i := n)
        (by rw [InfiniteWord.length_infSlice]; omega)
        (by rw [List.length_append, List.length_singleton, hxlen]; omega)
      simp only [InfiniteWord.getElem_infSlice, List.getElem_append_right (by rw [hxlen]),
        hxlen, Nat.sub_self, List.getElem_singleton] at hget
      exact hget
  have hS_sub : S ⊆ {1, 2, 3} := by
    rintro a ⟨i, hi⟩
    rw [← (hslice hi).2]
    rcases hf.infPfRunLen0_mem_one_two_three (i + n) with h | h | h <;> rw [h] <;> simp
  have hnot_all : ¬ (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S) := by
    rintro ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨i₃, hi₃⟩⟩
    obtain ⟨hs₁, ha₁⟩ := hslice hi₁
    obtain ⟨hs₂, ha₂⟩ := hslice hi₂
    obtain ⟨hs₃, ha₃⟩ := hslice hi₃
    set g := Papers.arxiv_2412_17930.assocSeq f
    have hg : IsUnfoldingSeq g := hf.assocSeq
    have hu1_end : augPf g (i₁ + n) = 1 :=
      (by simpa [g] using ((hf.infPfRunLen_eq_one_iff (n := i₁ + n + 1) (by omega)).mp ha₁).1)
    have hu3_end : augPf g (i₃ + n) = -1 :=
      (by simpa [g] using ((hf.infPfRunLen_eq_three_iff (n := i₃ + n + 1) (by omega)).mp ha₃).1)
    have hdiff : pfDiffWord (InfiniteWord.infSlice (augPf g) i₁ (n + 1)) =
        pfDiffWord (InfiniteWord.infSlice (augPf g) i₃ (n + 1)) := by
      rw [hf.pfDiffWord_infSlice_augPf i₁ n, hf.pfDiffWord_infSlice_augPf i₃ n, hs₁, hs₃]
    have hmem : ∀ (r : ℕ) (k : ℕ) (hk : k < (InfiniteWord.infSlice (augPf g) r (n + 1)).length),
        (InfiniteWord.infSlice (augPf g) r (n + 1))[k] = 1 ∨
          (InfiniteWord.infSlice (augPf g) r (n + 1))[k] = -1 := fun r k hk ↦ by
      rw [InfiniteWord.getElem_infSlice]
      exact hg.augPf_mem (r + k)
    have hne : InfiniteWord.infSlice (augPf g) i₁ (n + 1) ≠
        InfiniteWord.infSlice (augPf g) i₃ (n + 1) := by
      intro hEq
      have h := list_getElem_of_eq hEq (i := n)
        (by rw [InfiniteWord.length_infSlice]; omega)
        (by rw [InfiniteWord.length_infSlice]; omega)
      simp only [InfiniteWord.getElem_infSlice] at h
      omega
    have hall := (pfDiffWord_eq_imp_eq_or_all_eq (InfiniteWord.length_infSlice _ _ _)
      (InfiniteWord.length_infSlice _ _ _) (hmem i₁) (hmem i₃) hdiff).resolve_left hne
    have hx_two : ∀ t (ht : t < n), x[t]'(by omega) = 2 := fun t ht ↦ by
      have hdt := list_getElem_of_eq ((hf.pfDiffWord_infSlice_augPf i₁ n).trans hs₁) (i := t)
        (by rw [length_pfDiffWord, InfiniteWord.length_infSlice]; omega) (by omega)
      rw [getElem_pfDiffWord] at hdt
      have heq := hall t ht
      simp only [InfiniteWord.getElem_infSlice] at hdt heq
      change ((4 + augPf g (i₁ + (t + 1)) - augPf g (i₁ + t)) / 2).toNat = x[t] at hdt
      rw [heq] at hdt
      omega
    have hrun2 : ∀ t (ht : t < 3), infPfRunLen0 f (i₂ + t) = 2 := fun t ht ↦ by
      have h := list_getElem_of_eq hi₂ (i := t)
        (by rw [InfiniteWord.length_infSlice]; omega)
        (by rw [List.length_append, List.length_singleton, hxlen]; omega)
      simp only [InfiniteWord.getElem_infSlice] at h
      rw [h, List.getElem_append]
      split_ifs with hlt
      · exact hx_two t (by omega)
      · have htn : t = n := by omega
        subst htn
        simp [hxlen]
    have he01 : augPf g i₂ = augPf g (i₂ + 1) := by
      simpa [g] using (hf.infPfRunLen_eq_two_iff (n := i₂ + 1) (by omega)).mp (hrun2 0 (by omega))
    have he12 : augPf g (i₂ + 1) = augPf g (i₂ + 2) := by
      simpa [g] using (hf.infPfRunLen_eq_two_iff (n := i₂ + 2) (by omega)).mp (hrun2 1 (by omega))
    have he23 : augPf g (i₂ + 2) = augPf g (i₂ + 3) := by
      simpa [g] using (hf.infPfRunLen_eq_two_iff (n := i₂ + 3) (by omega)).mp (hrun2 2 (by omega))
    exact hg.augPf_not_period_two i₂ ⟨by omega, by omega⟩
  have hcard_le : ∀ (a b : ℕ), a ≠ b → S ⊆ {a, b} → S.ncard ≤ 2 := fun _ _ hab hsub ↦
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_pair hab])
  by_cases h1 : 1 ∈ S
  · by_cases h2 : 2 ∈ S
    · refine hcard_le 1 2 (by decide) fun a ha ↦ ?_
      rcases hS_sub ha with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
      · exact (hnot_all ⟨h1, h2, ha⟩).elim
    · refine hcard_le 1 3 (by decide) fun a ha ↦ ?_
      rcases hS_sub ha with rfl | rfl | rfl
      · exact Set.mem_insert _ _
      · exact (h2 ha).elim
      · exact Set.mem_insert_of_mem _ rfl
  · refine hcard_le 2 3 (by decide) fun a ha ↦ ?_
    rcases hS_sub ha with rfl | rfl | rfl
    · exact (h1 ha).elim
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl

private lemma oneSidedComplexity_succ_eq_add_right_special {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 2 ≤ n) :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 f) (n + 1) =
      InfiniteWord.oneSidedComplexity (infPfRunLen0 f) n +
        {x ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n |
          2 ≤ {a : ℕ | x ++ [a] ∈
            InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) (n + 1)}.ncard}.ncard := by
  classical
  set L := InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n
  set L' := InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) (n + 1)
  have hL_fin : L.Finite := hf.oneSidedLanguageOfLength_infPfRunLen0_finite n
  have hL'_fin : L'.Finite := hf.oneSidedLanguageOfLength_infPfRunLen0_finite (n + 1)
  set F := hL_fin.toFinset
  set F' := hL'_fin.toFinset
  have hmaps : ∀ y ∈ F', y.take n ∈ F := by
    intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    rcases hy with ⟨i, rfl⟩
    exact ⟨i, by rw [InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]⟩
  have hcard_L' : L'.ncard = ∑ x ∈ F, (F'.filter fun y ↦ y.take n = x).card := by
    rw [Set.ncard_eq_toFinset_card L' hL'_fin]
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ x ∈ F,
      (F'.filter fun y ↦ y.take n = x).card = {a : ℕ | x ++ [a] ∈ L'}.ncard := by
    intro x hx
    have hxL : x ∈ L := (Set.Finite.mem_toFinset hL_fin).mp hx
    have hxlen : x.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hxL
    have himg : (fun a : ℕ ↦ x ++ [a]) '' {a : ℕ | x ++ [a] ∈ L'} =
        ↑(F'.filter fun y ↦ y.take n = x) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Set.Finite.mem_toFinset, F']
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, by rw [List.take_append_of_le_length hxlen.ge, List.take_of_length_le hxlen.le]⟩
      · rintro ⟨hyL', htake⟩
        have hylen : y.length = n + 1 :=
          InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hyL'
        have hy_eq : x ++ [y[n]'(by omega)] = y := by
          refine List.ext_getElem (by simp [hxlen, hylen]) fun k hk₁ hk₂ ↦ ?_
          rw [List.getElem_append]
          split_ifs with hlt
          · have htk := list_getElem_of_eq htake (i := k)
              (by rw [List.length_take]; omega) hlt
            simpa [List.getElem_take] using htk.symm
          · have hkn : k = n := by omega
            subst hkn
            simp [hxlen]
        exact ⟨y[n]'(by omega), hy_eq.symm ▸ hyL', hy_eq⟩
    have hinj : ({a : ℕ | x ++ [a] ∈ L'}).InjOn (fun a : ℕ ↦ x ++ [a]) := fun a _ b _ h ↦ by
      simpa using h
    rw [← hinj.ncard_image, himg, Set.ncard_coe_finset]
  have hterm : ∀ x ∈ F,
      {a : ℕ | x ++ [a] ∈ L'}.ncard = 1 + if 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard then 1 else 0 := by
    intro x hx
    have hxL : x ∈ L := (Set.Finite.mem_toFinset hL_fin).mp hx
    have hle2 : {a : ℕ | x ++ [a] ∈ L'}.ncard ≤ 2 :=
      hf.infPfRunLen0_right_extensions_le_two hn hxL
    have hfin_ext : {a : ℕ | x ++ [a] ∈ L'}.Finite :=
      hL'_fin.preimage (fun a _ b _ h ↦ by simpa using h)
    have hpos : 1 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard := by
      rcases hxL with ⟨i, rfl⟩
      have hne : ({a : ℕ | InfiniteWord.infSlice (infPfRunLen0 f) i n ++ [a] ∈ L'}).Nonempty := by
        refine ⟨infPfRunLen0 f (i + n), i, ?_⟩
        rw [InfiniteWord.infSlice_add, InfiniteWord.infSlice_one]
      exact (Set.ncard_pos hfin_ext).mpr hne
    split_ifs <;> omega
  have hsum : ∑ x ∈ F, (F'.filter fun y ↦ y.take n = x).card =
      F.card + (F.filter fun x ↦ 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard).card := by
    calc
      ∑ x ∈ F, (F'.filter fun y ↦ y.take n = x).card =
          ∑ x ∈ F, (1 + if 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard then 1 else 0) :=
        Finset.sum_congr rfl fun x hx ↦ (hfiber x hx).trans (hterm x hx)
      _ = ∑ _x ∈ F, 1 + ∑ x ∈ F, (if 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard then 1 else 0) :=
        Finset.sum_add_distrib
      _ = F.card + (F.filter fun x ↦ 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard).card := by
        simp [Finset.sum_boole]
  have hspec_eq : (F.filter fun x ↦ 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard).card =
      {x ∈ L | 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [F]
  rw [InfiniteWord.oneSidedComplexity_def, InfiniteWord.oneSidedComplexity_def]
  change L'.ncard = L.ncard + {x ∈ L | 2 ≤ {a : ℕ | x ++ [a] ∈ L'}.ncard}.ncard
  rw [hcard_L', hsum, ← Set.ncard_eq_toFinset_card L hL_fin, hspec_eq]

/-- For every unfolding sequence `f` and every `n ≥ 6`, the run-length sequence `infPfRunLen0 f`
has exactly `4` right-special factors of length `n`. -/
theorem IsUnfoldingSeq.infPfRunLen0_right_special_card {f : ℕ → ℤ} (hf : IsUnfoldingSeq f)
    {n : ℕ} (hn : 6 ≤ n) :
    {x ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) n |
      2 ≤ {a : ℕ | x ++ [a] ∈
        InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 f) (n + 1)}.ncard}.ncard = 4 := by
  have hstep := oneSidedComplexity_succ_eq_add_right_special hf (by omega : 2 ≤ n)
  rw [hf.oneSidedComplexity_infPfRunLen0 (by omega : 6 ≤ n + 1),
    hf.oneSidedComplexity_infPfRunLen0 hn] at hstep
  omega

end RunLengthComplexity

section SharpnessAtFive

private lemma seqPrefix_assocSeq_regular_five :
    seqPrefix (assocSeq regularUnfolding) 5 = [1, -1, -1, -1, -1] := by
  rfl

private lemma regular_assoc_overlap_witness :
    [-1, 1, 1, -1, -1, 1] ∈
      pfEvenFactors (assocSeq regularUnfolding) 6 ∩
        pfOddFactors (assocSeq regularUnfolding) 6 := by
  set g := assocSeq regularUnfolding
  have hval : ∀ {k : ℕ}, 1 ≤ k → k < 32 → infPfWord g k = pfAt [1, -1, -1, -1, -1] k := by
    intro k hk1 hk2
    rw [infPfWord_eq_pfAt g (m := 5) hk1 (by omega), seqPrefix_assocSeq_regular_five]
  have hslice_eq : ∀ s r : ℕ, s + 1 = r → r + 6 ≤ 32 →
      InfiniteWord.infSlice (infPfWord0 g) s 6 =
        List.ofFn fun j : Fin 6 ↦ pfAt [1, -1, -1, -1, -1] (r + j.1) := by
    intro s r hsr hr
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    rw [List.length_ofFn] at hj₂
    simp only [InfiniteWord.getElem_infSlice, infPfWord0_apply, List.getElem_ofFn]
    rw [show s + j + 1 = r + j by omega]
    exact hval (by omega) (by omega)
  exact ⟨⟨2, by omega, by rw [hslice_eq _ 4 (by omega) (by omega)]; decide⟩,
    ⟨11, by rw [hslice_eq _ 23 (by omega) (by omega)]; decide⟩⟩

/-- Sharpness at `n = 5`: the run-length sequence of the regular paperfolding sequence has at most
`23` factors of length `5`. -/
theorem oneSidedComplexity_infPfRunLen0_regular_five_le :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 regularUnfolding) 5 ≤ 23 := by
  have huf : IsUnfoldingSeq regularUnfolding := isUnfoldingSeq_regularUnfolding
  set g := assocSeq regularUnfolding
  have hg : IsUnfoldingSeq g := huf.assocSeq
  rw [huf.oneSidedComplexity_infPfRunLen0_eq (n := 5) (by omega),
    InfiniteWord.oneSidedComplexity_def, oneSidedLanguageOfLength_infPfWord0_eq_union]
  change (pfEvenFactors g 6 ∪ pfOddFactors g 6).ncard ≤ 23
  have hinc := Set.ncard_union_add_ncard_inter (pfEvenFactors g 6) (pfOddFactors g 6)
    (hg.pfEvenFactors_finite 6) (hg.pfOddFactors_finite 6)
  have hsum := hg.ncard_pfEvenFactors_add_ncard_pfOddFactors (m := 6) (by omega)
  have hinter : 1 ≤ (pfEvenFactors g 6 ∩ pfOddFactors g 6).ncard :=
    (Set.ncard_pos ((hg.pfEvenFactors_finite 6).subset Set.inter_subset_left)).mpr
      ⟨[-1, 1, 1, -1, -1, 1], regular_assoc_overlap_witness⟩
  omega

/-- Sharpness of the `n ≥ 6` threshold: at `n = 5`, the subword complexity of the run-length
sequence of the regular paperfolding sequence is strictly less than `4 * 5 + 4 = 24`. -/
theorem oneSidedComplexity_infPfRunLen0_regular_five_ne :
    InfiniteWord.oneSidedComplexity (infPfRunLen0 regularUnfolding) 5 ≠ 4 * 5 + 4 := by
  have hle := oneSidedComplexity_infPfRunLen0_regular_five_le
  omega

/-- Counterexample at `n = 5` to the `n ≥ 5` upper bound of four right-special factors: the
run-length sequence of the regular paperfolding sequence has at least `5` right-special factors
of length `5`. -/
theorem five_le_infPfRunLen0_right_special_card_regular_five :
    5 ≤ {x ∈ InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 regularUnfolding) 5 |
      2 ≤ {a : ℕ | x ++ [a] ∈
        InfiniteWord.oneSidedLanguageOfLength (infPfRunLen0 regularUnfolding) 6}.ncard}.ncard := by
  have huf : IsUnfoldingSeq regularUnfolding := isUnfoldingSeq_regularUnfolding
  have hstep := oneSidedComplexity_succ_eq_add_right_special huf (n := 5) (by omega)
  rw [show (5 : ℕ) + 1 = 6 from rfl] at hstep
  have h6 := huf.oneSidedComplexity_infPfRunLen0_six
  have h5 := oneSidedComplexity_infPfRunLen0_regular_five_le
  omega

end SharpnessAtFive

end Papers.arxiv_2412_17930
