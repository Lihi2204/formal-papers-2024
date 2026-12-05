module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "Dyck Paths Enumerated by the Q-bonacci Numbers", arXiv:2406.16394,
   https://arxiv.org/abs/2406.16394v1, DOI: https://doi.org/10.4204/EPTCS.403.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16394.PeakBlocks

/-!
# Section 3.1: The Particular Case $q = 1/s$ ($\mathcal{D}_n^{1/s}$)

Formalization of Section 3.1 (*The particular case $q = 1/s$*, lines 113–172) of Barcucci, Bernini,
Bilotta, and Pinzani, *Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers*
(`arXiv:2406.16394v1`):

* **Definition 3.1 (`\label{1 su s}`, lines 120–122)**: `IsOneOverSDyck` and the explicit two-clause
  equivalence `isOneOverSDyck_iff_no_onePeak_or_followed` characterizing $\mathcal{D}_n^{1/s}$ as
  height-at-most-`2` Dyck paths where either $P = (UD)^n$ has no `1`-peaks or every non-last
  `1`-peak is followed by at least `s` consecutive `0`-valleys.
* **Building block factors** (lines 125–159): `oneOverSFullFactor` ($UUD(DU)^{s-1}D$) and
  `oneOverSPrefixFactor` ($U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D$), with step-list formulas
  `toList_oneOverSFullFactor` and `toList_oneOverSPrefixFactor`.
* **Four-case decomposition and equation (1)** (`\label{construction}`, lines 130–159):
  `oneOverSDyckFinset` on the canonical `DyckWord.semilengthFinset`, with
  `oneOverSDyckFinset_zero`, `oneOverSDyckFinset_one`, `oneOverSDyckFinset_of_two_le_le`,
  `oneOverSDyckFinset_of_gt` ($n > s$), and `oneOverSDyckFinset_of_gt_succ` ($n > s + 1$).
* **Enumerating sequence $w_n$** (lines 136, 163–170): `oneOverSSeq`,
  `oneOverSSeq_rec_of_gt_s`, and the main enumeration theorem `card_oneOverSDyckFinset`, plus
  non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2406_16394.IsOneOverSDyck`,
  `Papers.arxiv_2406_16394.isOneOverSDyck_iff_no_onePeak_or_followed`
* `Papers.arxiv_2406_16394.oneOverSFullFactor`,
  `Papers.arxiv_2406_16394.oneOverSPrefixFactor`
* `Papers.arxiv_2406_16394.oneOverSDyckFinset`,
  `Papers.arxiv_2406_16394.oneOverSDyckFinset_of_two_le_le`,
  `Papers.arxiv_2406_16394.oneOverSDyckFinset_of_gt`,
  `Papers.arxiv_2406_16394.oneOverSDyckFinset_of_gt_succ`
* `Papers.arxiv_2406_16394.oneOverSSeq`, `Papers.arxiv_2406_16394.card_oneOverSDyckFinset`

## Source correspondence

- `BAR_BER_BIL_PIN_revised_GASCom_2024_EPTCS_.tex`:
  - Section 3.1 (`The particular case q = 1/s`, lines 118–172): Definition 3.1,
    equation (1), 4-case generation of $\mathcal{D}_n^{1/s}$, and
    enumerating sequence $w_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_16394

open PaperLib.DyckWord hiding HeightBounded IsValley IsPeakAtHeight IsValleyAtHeight ConsecPeaksAt
  ConsecValleysAt heightBounded_def heightBounded_add_iff isValley_def isPeakAtHeight_def
  isValleyAtHeight_def consecPeaksAt_def consecValleysAt_def
open DyckWord DyckStep

/-! ### Definition 3.1 (`IsOneOverSDyck`) -/

/-- **Definition 3.1** (`\label{1 su s}`, Section 3.1, lines 120–122): a Dyck path `p` belongs to
$\mathcal{D}^{1/s}$ when `p` has height at most `2` and every `1`-peak in `p` is either followed by
at least `s` consecutive `0`-valleys (starting at step index `i + 2`) or is the last `1`-peak in
`p`. -/
def IsOneOverSDyck (s : ℕ) (p : DyckWord) : Prop :=
  p.HeightBounded 2 ∧
    ∀ i : ℕ, p.IsPeakAtHeight 1 i →
      p.ConsecValleysAt 0 s (i + 2) ∨ ∀ j > i, ¬ p.IsPeakAtHeight 1 j

/-- Definitional expansion of `IsOneOverSDyck`. -/
theorem isOneOverSDyck_def (s : ℕ) (p : DyckWord) :
    IsOneOverSDyck s p ↔
      p.HeightBounded 2 ∧
        ∀ i : ℕ, p.IsPeakAtHeight 1 i →
          p.ConsecValleysAt 0 s (i + 2) ∨ ∀ j > i, ¬ p.IsPeakAtHeight 1 j := by
  rw [IsOneOverSDyck]

/-- Bounded-index characterization of `IsOneOverSDyck`. -/
theorem isOneOverSDyck_iff {s : ℕ} {p : DyckWord} :
    IsOneOverSDyck s p ↔
      p.HeightBounded 2 ∧
        ∀ i < p.toList.length, p.IsPeakAtHeight 1 i →
          p.ConsecValleysAt 0 s (i + 2) ∨
            ∀ j < p.toList.length, i < j → ¬ p.IsPeakAtHeight 1 j := by
  rw [isOneOverSDyck_def]
  refine and_congr_right' ⟨fun h i _ hi ↦ ?_, fun h i hi ↦ ?_⟩
  · exact (h i hi).imp_right fun hno j _ hj ↦ hno j hj
  · have hi' := hi
    rw [isPeakAtHeight_def] at hi'
    obtain ⟨hlt, _⟩ := hi'
    refine (h i (by omega) hi).imp_right fun hno j hj hpj ↦ ?_
    have hpj' := hpj
    rw [isPeakAtHeight_def] at hpj'
    obtain ⟨hltj, _⟩ := hpj'
    exact hno j (by omega) hj hpj

/-- Decidability of `IsOneOverSDyck s`. -/
instance instDecidablePredIsOneOverSDyck (s : ℕ) : DecidablePred (IsOneOverSDyck s) := fun p ↦
  decidable_of_iff
    (p.HeightBounded 2 ∧
      ∀ i < p.toList.length, p.IsPeakAtHeight 1 i →
        p.ConsecValleysAt 0 s (i + 2) ∨
          ∀ j < p.toList.length, i < j → ¬ p.IsPeakAtHeight 1 j)
    isOneOverSDyck_iff.symm

@[simp]
theorem isOneOverSDyck_zero (s : ℕ) : IsOneOverSDyck s 0 := by
  rw [isOneOverSDyck_def]
  exact ⟨heightBounded_zero_left 2, fun i hi ↦ absurd hi (not_isPeakAtHeight_zero_word 1 i)⟩

/-- Every alternating word `zigZag m` satisfies `IsOneOverSDyck s`. -/
theorem isOneOverSDyck_zigZag (s m : ℕ) : IsOneOverSDyck s (zigZag m) := by
  rw [isOneOverSDyck_def]
  refine ⟨(heightBounded_def 2 (zigZag m)).mpr fun i ↦
      Nat.le_trans ((heightBounded_def 1 (zigZag m)).mp (heightBounded_zigZag_one m) i) (by decide),
    fun i hi ↦ absurd hi (not_isPeakAtHeight_one_zigZag m i)⟩

/-- Equivalence between `IsOneOverSDyck` and the explicit two-clause phrasing of Definition 3.1
(lines 120–122): `p` has height at most `2`, and either `p` has no `1`-peaks
(`p = zigZag p.semilength`) or `p` has at least one `1`-peak and every non-last `1`-peak is
followed by at least `s` consecutive `0`-valleys. -/
theorem isOneOverSDyck_iff_no_onePeak_or_followed {s : ℕ} {p : DyckWord} :
    IsOneOverSDyck s p ↔
      p.HeightBounded 2 ∧
        (p = zigZag p.semilength ∨
          (HasOnePeak p ∧
            ∀ i : ℕ, p.IsPeakAtHeight 1 i → (∃ j > i, p.IsPeakAtHeight 1 j) →
              p.ConsecValleysAt 0 s (i + 2))) := by
  rw [isOneOverSDyck_def]
  refine and_congr_right fun hmax ↦ ?_
  constructor
  · intro h
    by_cases hhas : HasOnePeak p
    · refine Or.inr ⟨hhas, fun i hi ⟨j, hj, hpj⟩ ↦ ?_⟩
      rcases h i hi with hval | hlast
      · exact hval
      · exact absurd hpj (hlast j hj)
    · exact Or.inl (not_not.mp (mt (hasOnePeak_iff_ne_zigZag hmax).mpr hhas))
  · rintro (heq | ⟨_, h⟩) i hi
    · rw [heq] at hi
      exact absurd hi (not_isPeakAtHeight_one_zigZag _ i)
    · by_cases hex : ∃ j > i, p.IsPeakAtHeight 1 j
      · exact Or.inl (h i hi hex)
      · push Not at hex
        exact Or.inr hex

/-! ### Building block factors $UUD(DU)^{s-1}D$ and $U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D$ -/

/-- The full building block factor $UUD(DU)^{s-1}D = \mathrm{elev}\, 1 + \mathrm{zigZag}\,(s - 1)$
for $\mathcal{D}_n^{1/s}$ (Section 3.1, lines 125–156). -/
def oneOverSFullFactor (s : ℕ) : DyckWord :=
  elev 1 + zigZag (s - 1)

/-- Definitional expansion of `oneOverSFullFactor`. -/
theorem oneOverSFullFactor_def (s : ℕ) :
    oneOverSFullFactor s = elev 1 + zigZag (s - 1) := by
  rw [oneOverSFullFactor]

@[simp]
theorem semilength_oneOverSFullFactor {s : ℕ} (hs : 1 ≤ s) :
    (oneOverSFullFactor s).semilength = s + 1 := by
  rw [oneOverSFullFactor_def, semilength_add, semilength_elev, semilength_zigZag]
  omega

/-- The initial-condition prefix factor $U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D$
$= UUD(DU)^{n-2}D = \mathrm{elev}\, 1 + \mathrm{zigZag}\,(n - 2)$ of semilength `n` for
`2 ≤ n ≤ s + 1` (Section 3.1, lines 145–159). -/
def oneOverSPrefixFactor (n : ℕ) : DyckWord :=
  elev 1 + zigZag (n - 2)

/-- Definitional expansion of `oneOverSPrefixFactor`. -/
theorem oneOverSPrefixFactor_def (n : ℕ) :
    oneOverSPrefixFactor n = elev 1 + zigZag (n - 2) := by
  rw [oneOverSPrefixFactor]

@[simp]
theorem semilength_oneOverSPrefixFactor {n : ℕ} (hn : 2 ≤ n) :
    (oneOverSPrefixFactor n).semilength = n := by
  rw [oneOverSPrefixFactor_def, semilength_add, semilength_elev, semilength_zigZag]
  omega

/-- At $n = s + 1$, `oneOverSPrefixFactor (s + 1)` coincides with `oneOverSFullFactor s`. -/
theorem oneOverSPrefixFactor_succ (s : ℕ) :
    oneOverSPrefixFactor (s + 1) = oneOverSFullFactor s := by
  rw [oneOverSPrefixFactor_def, oneOverSFullFactor_def]
  simp

/-- Explicit step-list representation of `oneOverSFullFactor s` as $UUD(DU)^{s-1}D$. -/
theorem toList_oneOverSFullFactor (s : ℕ) :
    (oneOverSFullFactor s).toList =
      [U, U, D] ++ (List.replicate (s - 1) [D, U]).flatten ++ [D] := by
  rw [oneOverSFullFactor_def, toList_elev_add_zigZag]
  simp [List.replicate]

/-- Explicit step-list representation of `oneOverSPrefixFactor n` for `2 ≤ n ≤ s + 1` as
$U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D$, where $p_{n-1}$ takes the prefix of semilength $n - 1$
(length $2(n - 1)$) of $UD(DU)^{s-1}$ (Section 3.1, lines 155, 159). -/
theorem toList_oneOverSPrefixFactor {s n : ℕ} (hn2 : 2 ≤ n) (hns : n ≤ s + 1) :
    (oneOverSPrefixFactor n).toList =
      [U] ++ (([U, D] ++ (List.replicate (s - 1) [D, U]).flatten).take (2 * (n - 1))) ++ [D] := by
  rw [oneOverSPrefixFactor_def, toList_elev_add_zigZag]
  have hmul : 2 * (n - 1) = 2 + 2 * (n - 2) := by omega
  have htake :
      (([U, D] ++ (List.replicate (s - 1) [D, U]).flatten).take (2 * (n - 1))) =
        [U, D] ++ (List.replicate (n - 2) [D, U]).flatten := by
    rw [hmul, List.take_add]
    congr 1
    simpa using take_two_mul_replicate_pair_flatten (k := n - 2) (m := s - 1) (by omega) D U
  rw [htake]
  simp [List.replicate]

/-! ### Prime-head structural decomposition of `IsOneOverSDyck` -/

/-- Prepending `elev 0` (`UD`) preserves `IsOneOverSDyck s`. -/
theorem isOneOverSDyck_elev_zero_add_iff {s : ℕ} {r : DyckWord} :
    IsOneOverSDyck s (elev 0 + r) ↔ IsOneOverSDyck s r := by
  rw [isOneOverSDyck_def, isOneOverSDyck_def, heightBounded_add_iff]
  have he0 : (elev 0).HeightBounded 2 := heightBounded_two_elev 0
  refine ⟨fun ⟨⟨_, hr2⟩, h⟩ ↦ ⟨hr2, fun i hi ↦ ?_⟩,
    fun ⟨hr2, h⟩ ↦ ⟨⟨he0, hr2⟩, fun i hi ↦ ?_⟩⟩
  · have hi' : (elev 0 + r).IsPeakAtHeight 1 (i + 2) :=
      isPeakAtHeight_one_elev_zero_add_iff.mpr ⟨by omega, by simpa using hi⟩
    rcases h (i + 2) hi' with hval | hlast
    · refine Or.inl ?_
      have hshift := (consecValleysAt_zero_elev_zero_add_iff (r := r) (v := s)
        (i := i + 2 + 2) (by omega)).mp hval
      simpa using hshift
    · refine Or.inr fun j hj hpj ↦ hlast (j + 2) (by omega) ?_
      exact isPeakAtHeight_one_elev_zero_add_iff.mpr ⟨by omega, by simpa using hpj⟩
  · obtain ⟨hge2, hi'⟩ := isPeakAtHeight_one_elev_zero_add_iff.mp hi
    rcases h (i - 2) hi' with hval | hlast
    · refine Or.inl ?_
      rw [consecValleysAt_zero_elev_zero_add_iff (by omega)]
      simpa [show i + 2 - 2 = i - 2 + 2 by omega] using hval
    · refine Or.inr fun j hj hpj ↦ ?_
      obtain ⟨_, hpj'⟩ := isPeakAtHeight_one_elev_zero_add_iff.mp hpj
      exact hlast (j - 2) (by omega) hpj'

/-- Prepending `zigZag m` (`(UD)^m`) preserves `IsOneOverSDyck s`. -/
theorem isOneOverSDyck_zigZag_add_iff {s m : ℕ} {r : DyckWord} :
    IsOneOverSDyck s (zigZag m + r) ↔ IsOneOverSDyck s r := by
  induction m with
  | zero => simp
  | succ m ih => rw [zigZag_succ, add_assoc, ← elev_zero, isOneOverSDyck_elev_zero_add_iff, ih]

/-- For `1 ≤ s` and `2 ≤ k`, no Dyck word of the form `elev k + r` belongs to $\mathcal{D}^{1/s}$
(because its first `1`-peak at `1` is immediately followed by a second `1`-peak at `3` with zero
intervening `0`-valleys). -/
theorem not_isOneOverSDyck_elev_add_of_two_le {s k : ℕ} (hs : 1 ≤ s) (hk : 2 ≤ k)
    (r : DyckWord) : ¬ IsOneOverSDyck s (elev k + r) := by
  intro h
  rw [isOneOverSDyck_def] at h
  have hp1 : (elev k + r).IsPeakAtHeight 1 1 :=
    isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨0, by omega, rfl⟩)
  have hp3 : (elev k + r).IsPeakAtHeight 1 3 :=
    isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨1, by omega, rfl⟩)
  rcases h.2 1 hp1 with hval | hlast
  · rw [consecValleysAt_def] at hval
    have hv0 := hval 0 hs
    rw [isValleyAtHeight_def] at hv0
    have hp3' := hp3
    rw [isPeakAtHeight_def] at hp3'
    obtain ⟨_, hD, _, _⟩ := hv0
    obtain ⟨_, hU, _, _⟩ := hp3'
    exact absurd (hU.symm.trans hD) (by decide)
  · exact hlast 3 (by decide) hp3

/-- Characterization of `IsOneOverSDyck s (elev 1 + r)` in terms of `IsOneOverSDyck s r` and
`leadingUDCount r`. -/
theorem isOneOverSDyck_elev_one_add_iff_leadingUDCount {s : ℕ} {r : DyckWord} :
    IsOneOverSDyck s (elev 1 + r) ↔
      IsOneOverSDyck s r ∧ (HasOnePeak r → s ≤ leadingUDCount r + 1) := by
  rw [isOneOverSDyck_def, isOneOverSDyck_def, heightBounded_add_iff]
  have he1 : (elev 1).HeightBounded 2 := heightBounded_two_elev 1
  constructor
  · rintro ⟨⟨_, hr2⟩, h⟩
    refine ⟨⟨hr2, fun i hi ↦ ?_⟩, fun hhas ↦ ?_⟩
    · have hi' : (elev 1 + r).IsPeakAtHeight 1 (i + 4) := by
        refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
        simpa using hi
      rcases h (i + 4) hi' with hval | hlast
      · refine Or.inl ?_
        have hshift := (consecValleysAt_zero_elev_add_shift (k := 1) (r := r) (v := s)
          (i := i + 4 + 2) (by omega)).mp hval
        simpa using hshift
      · refine Or.inr fun j hj hpj ↦ hlast (j + 4) (by omega) ?_
        refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
        simpa using hpj
    · have hp1 : (elev 1 + r).IsPeakAtHeight 1 1 :=
        isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨0, by decide, rfl⟩)
      rcases h 1 hp1 with hval | hlast
      · exact (consecValleysAt_zero_after_elev_of_hasOnePeak (k := 1) hr2 hhas).mp hval
      · obtain ⟨j, hj⟩ := hasOnePeak_iff.mp hhas
        have hpj : (elev 1 + r).IsPeakAtHeight 1 (j + 4) := by
          refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
          simpa using hj
        exact absurd hpj (hlast (j + 4) (by omega))
  · rintro ⟨⟨hr2, hr⟩, hlead⟩
    refine ⟨⟨he1, hr2⟩, fun i hi ↦ ?_⟩
    rcases isPeakAtHeight_one_elev_add_iff.mp hi with ⟨j, hj, rfl⟩ | ⟨hge4, hi'⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      by_cases hhas : HasOnePeak r
      · exact Or.inl
          ((consecValleysAt_zero_after_elev_of_hasOnePeak (k := 1) hr2 hhas).mpr (hlead hhas))
      · refine Or.inr fun j hj1 hpj ↦ ?_
        rcases isPeakAtHeight_one_elev_add_iff.mp hpj with ⟨m, hm, heq⟩ | ⟨_, hrp⟩
        · omega
        · exact hhas (hasOnePeak_iff.mpr ⟨j - 4, hrp⟩)
    · rcases hr (i - 4) hi' with hval | hlast
      · refine Or.inl ?_
        rw [consecValleysAt_zero_elev_add_shift (k := 1) (by omega)]
        simpa [show i + 2 - 4 = i - 4 + 2 by omega] using hval
      · refine Or.inr fun j hj hpj ↦ ?_
        rcases isPeakAtHeight_one_elev_add_iff.mp hpj with ⟨m, hm, heq⟩ | ⟨_, hrp⟩
        · omega
        · exact hlast (j - 4) (by omega) hrp

/-- **Factor decomposition of `IsOneOverSDyck s (elev 1 + r)`** for `1 ≤ s`: `elev 1 + r`
belongs to $\mathcal{D}^{1/s}$ if and only if either `r` is a short alternating suffix
`zigZag r.semilength` of semilength at most `s - 1` (producing `oneOverSPrefixFactor`), or
`r = zigZag (s - 1) + q` for a nonempty `q` satisfying `IsOneOverSDyck s q` (producing
`oneOverSFullFactor s + q`). -/
theorem isOneOverSDyck_elev_one_add_iff {s : ℕ} (hs : 1 ≤ s) {r : DyckWord} :
    IsOneOverSDyck s (elev 1 + r) ↔
      (r.semilength ≤ s - 1 ∧ r = zigZag r.semilength) ∨
        ∃ q : DyckWord, q ≠ 0 ∧ IsOneOverSDyck s q ∧ r = zigZag (s - 1) + q := by
  rw [isOneOverSDyck_elev_one_add_iff_leadingUDCount]
  constructor
  · rintro ⟨hr, hlead⟩
    have hr_max : r.HeightBounded 2 := (isOneOverSDyck_def s r).mp hr |>.1
    by_cases hhas : HasOnePeak r
    · have hle : s - 1 ≤ leadingUDCount r := by
        have := hlead hhas
        omega
      set q := zigZag (leadingUDCount r - (s - 1)) + leadingUDTail r
      have hr_eq : r = zigZag (s - 1) + q := by
        dsimp [q]
        rw [← add_assoc, ← zigZag_add, Nat.add_sub_of_le hle, zigZag_add_leadingUDTail]
      have hq_peak : HasOnePeak q := by
        rwa [hr_eq, hasOnePeak_zigZag_add_iff] at hhas
      have hq_ne : q ≠ 0 := by
        rintro h0
        rw [h0] at hq_peak
        exact not_hasOnePeak_zero hq_peak
      have hq_dyck : IsOneOverSDyck s q := by
        rwa [hr_eq, isOneOverSDyck_zigZag_add_iff] at hr
      exact Or.inr ⟨q, hq_ne, hq_dyck, hr_eq⟩
    · have hr_ud : r = zigZag r.semilength :=
        not_not.mp (mt (hasOnePeak_iff_ne_zigZag hr_max).mpr hhas)
      rcases le_or_gt r.semilength (s - 1) with hle | hgt
      · exact Or.inl ⟨hle, hr_ud⟩
      · refine Or.inr ⟨zigZag (r.semilength - (s - 1)), ?_, isOneOverSDyck_zigZag s _, ?_⟩
        · rw [ne_eq, zigZag_eq_zero_iff]; omega
        · rw [← zigZag_add, Nat.add_sub_of_le (by omega), ← hr_ud]
  · rintro (⟨_, hr_ud⟩ | ⟨q, _, hq, rfl⟩)
    · refine ⟨hr_ud ▸ isOneOverSDyck_zigZag s r.semilength, fun hhas ↦ ?_⟩
      rw [hr_ud] at hhas; exact absurd hhas (not_hasOnePeak_zigZag _)
    · refine ⟨isOneOverSDyck_zigZag_add_iff.mpr hq, fun _ ↦ ?_⟩
      rw [leadingUDCount_zigZag_add]; omega

/-- Every prefix factor `oneOverSPrefixFactor n` satisfies `IsOneOverSDyck s`. -/
theorem isOneOverSDyck_oneOverSPrefixFactor (s n : ℕ) :
    IsOneOverSDyck s (oneOverSPrefixFactor n) := by
  rw [oneOverSPrefixFactor_def, isOneOverSDyck_elev_one_add_iff_leadingUDCount]
  refine ⟨isOneOverSDyck_zigZag s (n - 2), fun hhas ↦ ?_⟩
  exact absurd hhas (not_hasOnePeak_zigZag _)

/-- Concatenating `oneOverSFullFactor s` (`UUD(DU)^{s-1}D`) with `q` satisfies `IsOneOverSDyck s`
if and only if `IsOneOverSDyck s q`. -/
theorem isOneOverSDyck_oneOverSFullFactor_add_iff {s : ℕ} (hs : 1 ≤ s) {q : DyckWord} :
    IsOneOverSDyck s (oneOverSFullFactor s + q) ↔ IsOneOverSDyck s q := by
  rw [oneOverSFullFactor_def, add_assoc, isOneOverSDyck_elev_one_add_iff_leadingUDCount,
    isOneOverSDyck_zigZag_add_iff, leadingUDCount_zigZag_add]
  exact ⟨fun h ↦ h.1, fun hq ↦ ⟨hq, fun _ ↦ by omega⟩⟩

/-! ### Finite set $\mathcal{D}_n^{1/s}$ and its 4-case recursive decomposition -/

/-- The finite set $\mathcal{D}_n^{1/s}$ of Dyck paths of semilength `n` and height at most `2`
satisfying Definition 3.1 (`IsOneOverSDyck s`). -/
def oneOverSDyckFinset (s n : ℕ) : Finset DyckWord :=
  {p ∈ semilengthFinset n | IsOneOverSDyck s p}

/-- Definitional expansion of `oneOverSDyckFinset`. -/
theorem oneOverSDyckFinset_def (s n : ℕ) :
    oneOverSDyckFinset s n = {p ∈ semilengthFinset n | IsOneOverSDyck s p} := by
  rw [oneOverSDyckFinset]

@[simp]
theorem mem_oneOverSDyckFinset {s n : ℕ} {p : DyckWord} :
    p ∈ oneOverSDyckFinset s n ↔ p.semilength = n ∧ IsOneOverSDyck s p := by
  rw [oneOverSDyckFinset_def, Finset.mem_filter, mem_semilengthFinset]

/-- First case of the Section 3.1 decomposition (line 153): $\mathcal{D}_0^{1/s} = \{\varepsilon\}$.
-/
@[simp]
theorem oneOverSDyckFinset_zero (s : ℕ) : oneOverSDyckFinset s 0 = {0} := by
  ext p
  simp only [mem_oneOverSDyckFinset, Finset.mem_singleton, semilength_eq_zero_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isOneOverSDyck_zero s⟩⟩

/-- Second case of the Section 3.1 decomposition (line 154): $\mathcal{D}_1^{1/s} = \{UD\}$. -/
@[simp]
theorem oneOverSDyckFinset_one (s : ℕ) : oneOverSDyckFinset s 1 = {elev 0} := by
  ext p
  simp only [mem_oneOverSDyckFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hsemi, _⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [semilength_zero] at hsemi
      omega
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp0
    have hin : p.insidePart = 0 := semilength_eq_zero_iff.mp (by omega)
    have hout : p.outsidePart = 0 := semilength_eq_zero_iff.mp (by omega)
    have hdecomp := nest_insidePart_add_outsidePart hp0
    rw [hin, hout, add_zero] at hdecomp
    rw [← hdecomp, elev_zero]
  · rintro rfl
    refine ⟨semilength_elev 0, ?_⟩
    rw [elev_zero, ← zigZag_one]
    exact isOneOverSDyck_zigZag s 1

/-- Disjointness of the two branches in the third case of the Section 3.1 generation of
$\mathcal{D}_n^{1/s}$ (`2 ≤ n ≤ s + 1`). -/
theorem disjoint_oneOverSDyckFinset_of_two_le_le (s n : ℕ) :
    Disjoint
      ((oneOverSDyckFinset s (n - 1)).image fun q ↦ elev 0 + q)
      {oneOverSPrefixFactor n} := by
  rw [Finset.disjoint_singleton_right, Finset.mem_image]
  rintro ⟨q, _, hq⟩
  rw [oneOverSPrefixFactor_def, elev_add_eq_elev_add_iff] at hq
  exact absurd hq.1 (by decide)

/-- **Third case of the Section 3.1 decomposition** (line 155): for `1 ≤ s` and `2 ≤ n ≤ s + 1`,
$\mathcal{D}_n^{1/s} = UD \cdot \mathcal{D}_{n-1}^{1/s} \cup
\{U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D\}$. -/
theorem oneOverSDyckFinset_of_two_le_le {s n : ℕ} (hs : 1 ≤ s) (hn2 : 2 ≤ n) (hns : n ≤ s + 1) :
    oneOverSDyckFinset s n =
      ((oneOverSDyckFinset s (n - 1)).image fun q ↦ elev 0 + q) ∪ {oneOverSPrefixFactor n} := by
  ext p
  simp only [mem_oneOverSDyckFinset, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨hsemi, hp⟩
    have hp0 : p ≠ 0 := by rintro rfl; rw [semilength_zero] at hsemi; omega
    have hp2 : p.HeightBounded 2 := (isOneOverSDyck_def s p).mp hp |>.1
    obtain ⟨heq, _⟩ := eq_elev_add_of_heightBounded_two hp0 hp2
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp0
    set k := p.insidePart.semilength
    set r := p.outsidePart
    rcases k with _ | _ | k
    · left
      rw [heq, isOneOverSDyck_elev_zero_add_iff] at hp
      exact ⟨r, ⟨by omega, hp⟩, heq.symm⟩
    · right
      rw [heq, isOneOverSDyck_elev_one_add_iff hs] at hp
      rcases hp with ⟨_, hr_ud⟩ | ⟨q, hq_ne, _, hr_eq⟩
      · have hr_semi : r.semilength = n - 2 := by omega
        rw [heq, hr_ud, hr_semi, ← oneOverSPrefixFactor_def]
      · have hq_pos : 1 ≤ q.semilength := by
          have := semilength_eq_zero_iff.not.mpr hq_ne; omega
        have hr_semi := congrArg semilength hr_eq
        rw [semilength_add, semilength_zigZag] at hr_semi; omega
    · rw [heq] at hp
      exact absurd hp (not_isOneOverSDyck_elev_add_of_two_le hs (by omega) r)
  · rintro (⟨q, ⟨hq_semi, hq⟩, rfl⟩ | rfl)
    · rw [semilength_add, semilength_elev, isOneOverSDyck_elev_zero_add_iff]
      exact ⟨by omega, hq⟩
    · exact ⟨semilength_oneOverSPrefixFactor hn2, isOneOverSDyck_oneOverSPrefixFactor s n⟩

/-- Disjointness of the two branches $UD \cdot \mathcal{D}_{n-1}^{1/s}$ and
$UUD(DU)^{s-1}D \cdot \mathcal{D}_{n-s-1}^{1/s}$ in the Section 3.1 generation of
$\mathcal{D}_n^{1/s}$. -/
theorem disjoint_oneOverSDyckFinset_image (s n : ℕ) :
    Disjoint
      ((oneOverSDyckFinset s (n - 1)).image fun q ↦ elev 0 + q)
      ((oneOverSDyckFinset s (n - s - 1)).image fun q ↦ oneOverSFullFactor s + q) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_image.mp hp₁ with ⟨q₁, _, rfl⟩
  rcases Finset.mem_image.mp hp₂ with ⟨q₂, _, heq⟩
  rw [oneOverSFullFactor_def, add_assoc, elev_add_eq_elev_add_iff] at heq
  exact absurd heq.1 (by decide)

/-- **Equation (1) (`\label{construction}`, Section 3.1, line 131)**: for `1 ≤ s` and `s < n`,
$\mathcal{D}_n^{1/s} = UD \cdot \mathcal{D}_{n-1}^{1/s} \cup
UUD(DU)^{s-1}D \cdot \mathcal{D}_{n-s-1}^{1/s}$. -/
theorem oneOverSDyckFinset_of_gt {s n : ℕ} (hs : 1 ≤ s) (hn : s < n) :
    oneOverSDyckFinset s n =
      ((oneOverSDyckFinset s (n - 1)).image fun q ↦ elev 0 + q) ∪
        ((oneOverSDyckFinset s (n - s - 1)).image fun q ↦ oneOverSFullFactor s + q) := by
  rcases eq_or_lt_of_le (by omega : s + 1 ≤ n) with rfl | hgt
  · rw [oneOverSDyckFinset_of_two_le_le hs (by omega) le_rfl]
    congr 1
    have hsub : s + 1 - s - 1 = 0 := by omega
    rw [hsub, oneOverSDyckFinset_zero, Finset.image_singleton, add_zero, oneOverSPrefixFactor_succ]
  · ext p
    simp only [mem_oneOverSDyckFinset, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hsemi, hp⟩
      have hp0 : p ≠ 0 := by rintro rfl; rw [semilength_zero] at hsemi; omega
      have hp2 : p.HeightBounded 2 := (isOneOverSDyck_def s p).mp hp |>.1
      obtain ⟨heq, _⟩ := eq_elev_add_of_heightBounded_two hp0 hp2
      have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp0
      set k := p.insidePart.semilength
      set r := p.outsidePart
      rcases k with _ | _ | k
      · left
        rw [heq, isOneOverSDyck_elev_zero_add_iff] at hp
        exact ⟨r, ⟨by omega, hp⟩, heq.symm⟩
      · right
        rw [heq, isOneOverSDyck_elev_one_add_iff hs] at hp
        rcases hp with ⟨hle, _⟩ | ⟨q, _, hq, hr_eq⟩
        · omega
        · have hr_semi := congrArg semilength hr_eq
          rw [semilength_add, semilength_zigZag] at hr_semi
          refine ⟨q, ⟨by omega, hq⟩, ?_⟩
          rw [oneOverSFullFactor_def, add_assoc, ← hr_eq, ← heq]
      · rw [heq] at hp
        exact absurd hp (not_isOneOverSDyck_elev_add_of_two_le hs (by omega) r)
    · rintro (⟨q, ⟨hq_semi, hq⟩, rfl⟩ | ⟨q, ⟨hq_semi, hq⟩, rfl⟩)
      · rw [semilength_add, semilength_elev, isOneOverSDyck_elev_zero_add_iff]
        exact ⟨by omega, hq⟩
      · rw [semilength_add, semilength_oneOverSFullFactor hs,
          isOneOverSDyck_oneOverSFullFactor_add_iff hs]
        exact ⟨by omega, hq⟩

/-- **Fourth case of the Section 3.1 decomposition** (line 156): for `1 ≤ s` and `s + 1 < n`,
$\mathcal{D}_n^{1/s} = UD \cdot \mathcal{D}_{n-1}^{1/s} \cup
UUD(DU)^{s-1}D \cdot \mathcal{D}_{n-s-1}^{1/s}$. -/
theorem oneOverSDyckFinset_of_gt_succ {s n : ℕ} (hs : 1 ≤ s) (hn : s + 1 < n) :
    oneOverSDyckFinset s n =
      ((oneOverSDyckFinset s (n - 1)).image fun q ↦ elev 0 + q) ∪
        ((oneOverSDyckFinset s (n - s - 1)).image fun q ↦ oneOverSFullFactor s + q) :=
  oneOverSDyckFinset_of_gt hs (by omega)

/-! ### Enumerating sequence $w_n$ (`oneOverSSeq`) and cardinality of $\mathcal{D}_n^{1/s}$ -/

/-- The enumerating sequence $w_n$ for $\mathcal{D}_n^{1/s}$ (Section 3.1, lines 163–170),
satisfying $w_0 = 1$, $w_n = n$ for $1 \le n \le s + 1$, and $w_n = w_{n-1} + w_{n-s-1}$ for
$n > s + 1$. -/
def oneOverSSeq (s : ℕ) (n : ℕ) : ℕ :=
  if _hn : n = 0 then 1
  else if n ≤ s + 1 then n
  else oneOverSSeq s (n - 1) + oneOverSSeq s (n - s - 1)
termination_by n

/-- Unfolding equation for `oneOverSSeq`. -/
theorem oneOverSSeq_def (s n : ℕ) :
    oneOverSSeq s n =
      if n = 0 then 1
      else if n ≤ s + 1 then n
      else oneOverSSeq s (n - 1) + oneOverSSeq s (n - s - 1) := by
  rw [oneOverSSeq]
  split_ifs <;> rfl

@[simp]
theorem oneOverSSeq_zero (s : ℕ) : oneOverSSeq s 0 = 1 := by
  rw [oneOverSSeq_def]
  simp

/-- For `1 ≤ n ≤ s + 1`, $w_n = n$ (line 167). -/
theorem oneOverSSeq_of_le {s n : ℕ} (hn1 : 1 ≤ n) (hns : n ≤ s + 1) :
    oneOverSSeq s n = n := by
  rw [oneOverSSeq_def]
  split_ifs <;> first | rfl | omega

@[simp]
theorem oneOverSSeq_one (s : ℕ) : oneOverSSeq s 1 = 1 :=
  oneOverSSeq_of_le le_rfl (by omega)

/-- For `s + 1 < n`, $w_n = w_{n-1} + w_{n-s-1}$ (line 168). -/
theorem oneOverSSeq_of_gt {s n : ℕ} (hn : s + 1 < n) :
    oneOverSSeq s n = oneOverSSeq s (n - 1) + oneOverSSeq s (n - s - 1) := by
  rw [oneOverSSeq_def]
  split_ifs <;> first | rfl | omega

/-- The recurrence $w_n = w_{n-1} + w_{n-s-1}$ holds for all `n > s` when `1 ≤ s`
(Section 3.1, line 136). -/
theorem oneOverSSeq_rec_of_gt_s {s n : ℕ} (hs : 1 ≤ s) (hn : s < n) :
    oneOverSSeq s n = oneOverSSeq s (n - 1) + oneOverSSeq s (n - s - 1) := by
  rcases eq_or_lt_of_le (by omega : s + 1 ≤ n) with rfl | hgt
  · have h1 : oneOverSSeq s (s + 1) = s + 1 := oneOverSSeq_of_le (by omega) le_rfl
    have h2 : oneOverSSeq s (s + 1 - 1) = s := by
      simpa using oneOverSSeq_of_le hs (by omega : s ≤ s + 1)
    have h3 : oneOverSSeq s (s + 1 - s - 1) = 1 := by
      have hsub : s + 1 - s - 1 = 0 := by omega
      rw [hsub, oneOverSSeq_zero]
    rw [h1, h2, h3]
  · exact oneOverSSeq_of_gt hgt

/-- **Main enumeration theorem for $\mathcal{D}_n^{1/s}$** (Section 3.1, lines 161–170): for
`1 ≤ s` and all `n : ℕ`, $|\mathcal{D}_n^{1/s}| = w_n$. -/
theorem card_oneOverSDyckFinset {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (oneOverSDyckFinset s n).card = oneOverSSeq s n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rcases le_or_gt (n + 2) (s + 1) with hle | hgt
      · rw [oneOverSDyckFinset_of_two_le_le hs (by omega) hle,
          Finset.card_union_of_disjoint (disjoint_oneOverSDyckFinset_of_two_le_le s (n + 2)),
          Finset.card_image_of_injective _ (add_right_injective (elev 0)),
          Finset.card_singleton, ih (n + 2 - 1) (by omega),
          oneOverSSeq_of_le (by omega) (by omega), oneOverSSeq_of_le (by omega) hle]
        omega
      · rw [oneOverSDyckFinset_of_gt_succ hs hgt,
          Finset.card_union_of_disjoint (disjoint_oneOverSDyckFinset_image s (n + 2)),
          Finset.card_image_of_injective _ (add_right_injective (elev 0)),
          Finset.card_image_of_injective _ (add_right_injective (oneOverSFullFactor s)),
          ih (n + 2 - 1) (by omega), ih (n + 2 - s - 1) (by omega), ← oneOverSSeq_of_gt hgt]

/-! ### Non-vacuity witnesses for $\mathcal{D}_n^{1/s}$ -/

/-- Non-trivial membership witness: for every `1 ≤ s`, `oneOverSFullFactor s + elev 1` belongs
to `oneOverSDyckFinset s (s + 3)` and contains two separated `1`-peaks. -/
theorem exists_oneOverSDyck_two_peaks {s : ℕ} (hs : 1 ≤ s) :
    ∃ p : DyckWord, p ∈ oneOverSDyckFinset s (s + 3) ∧
      p.IsPeakAtHeight 1 1 ∧ p.IsPeakAtHeight 1 (2 * s + 3) := by
  let p : DyckWord := oneOverSFullFactor s + elev 1
  have hp_dyck : IsOneOverSDyck s p := by
    dsimp [p]
    rw [isOneOverSDyck_oneOverSFullFactor_add_iff hs]
    simpa [oneOverSPrefixFactor_def] using isOneOverSDyck_oneOverSPrefixFactor s 2
  have hp_semi : p.semilength = s + 3 := by
    dsimp [p]
    rw [semilength_add, semilength_oneOverSFullFactor hs, semilength_elev]
  have hp_eq : p = elev 1 + (zigZag (s - 1) + elev 1) := by
    dsimp [p]
    rw [oneOverSFullFactor_def, add_assoc]
  have hp1 : p.IsPeakAtHeight 1 1 := by
    rw [hp_eq, isPeakAtHeight_one_elev_add_iff]
    exact Or.inl ⟨0, by decide, by simp⟩
  have hzz_len : (zigZag (s - 1)).toList.length = 2 * (s - 1) := length_toList_zigZag (s - 1)
  have hp2 : p.IsPeakAtHeight 1 (2 * s + 3) := by
    rw [hp_eq, isPeakAtHeight_one_elev_add_iff]
    refine Or.inr ⟨by omega, ?_⟩
    have hidx : 2 * s + 3 - 4 = (zigZag (s - 1)).toList.length + 1 := by
      rw [hzz_len]
      omega
    rw [hidx]
    change PaperLib.DyckWord.IsPeakAtHeight _ _ _
    rw [isPeakAtHeight_add_right_iff (by omega)]
    change DyckWord.IsPeakAtHeight _ _ _
    have hsub : (zigZag (s - 1)).toList.length + 1 - (zigZag (s - 1)).toList.length = 1 := by omega
    rw [hsub, ← add_zero (elev 1), isPeakAtHeight_one_elev_add_iff]
    exact Or.inl ⟨0, by decide, by simp⟩
  exact ⟨p, mem_oneOverSDyckFinset.mpr ⟨hp_semi, hp_dyck⟩, hp1, hp2⟩

end Papers.arxiv_2406_16394

end
