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

public import PaperLib.Combinatorics.Enumerative.BoundedDyck.PeakValley

/-!
# Leading Alternating Prefixes and Maximal `1`-Peak Blocks

Paper-specific decomposition infrastructure on `DyckWord` over
`PaperLib.Combinatorics.Enumerative.BoundedDyck.PeakValley` for Barcucci, Bernini, Bilotta, and
Pinzani, *Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers* (`arXiv:2406.16394v1`,
Section 2 and Section 3):

* **Leading `UD` extraction**: `leadingUDCount` counts leading `UD` (`elev 0`) prime factors and
  `leadingUDTail` extracts the remainder, giving `zigZag_add_leadingUDTail`.
* **Occurrence of `1`-peaks and maximal `1`-peak blocks**: `HasOnePeak` and
  `IsMaximalOnePeakBlockAt`, with shift equivalences across `elev 0 + r` and `elev k + r`,
  coverage/bound characterizations, and terminal characterizations for `IsMaximalOnePeakBlockAt`.
* **`0`-valley run measurements**: exact counts of consecutive `0`-valleys immediately following
  `elev k` inside `elev k + r` (`consecValleysAt_zero_after_elev_of_not_hasOnePeak` and
  `consecValleysAt_zero_after_elev_of_hasOnePeak`).

## Main declarations

* `Papers.arxiv_2406_16394.leadingUDCount`, `Papers.arxiv_2406_16394.leadingUDTail`,
  `Papers.arxiv_2406_16394.zigZag_add_leadingUDTail`
* `Papers.arxiv_2406_16394.HasOnePeak`, `Papers.arxiv_2406_16394.hasOnePeak_iff_ne_zigZag`
* `Papers.arxiv_2406_16394.IsMaximalOnePeakBlockAt`,
  `Papers.arxiv_2406_16394.isMaximalOnePeakBlockAt_elev_add_iff`,
  `Papers.arxiv_2406_16394.exists_isMaximalOnePeakBlockAt_of_isPeakAtHeight`,
  `Papers.arxiv_2406_16394.forall_not_consecPeaksAt_one_iff_forall_isMaximalOnePeakBlockAt_le`
* `Papers.arxiv_2406_16394.consecValleysAt_zero_after_elev_of_not_hasOnePeak`,
  `Papers.arxiv_2406_16394.consecValleysAt_zero_after_elev_of_hasOnePeak`

## Source correspondence

- `BAR_BER_BIL_PIN_revised_GASCom_2024_EPTCS_.tex`:
  - Section 2 (Preliminaries, lines 75–85) and Section 3 (Definitions `\label{1 su s}` and
    `\label{r su s}`, lines 118–197): maximal blocks of consecutive `1`-peaks, counting trailing
    `0`-valleys after a block of `1`-peaks, and `UD`-prefix extraction.

## Formalization Notes

None.
-/

public section

namespace DyckWord

/-- Dot-notation alias `p.HeightBounded h` for `PaperLib.DyckWord.HeightBounded h p`. -/
abbrev HeightBounded (p : DyckWord) (h : ℕ) : Prop :=
  PaperLib.DyckWord.HeightBounded h p

/-- Dot-notation alias `p.IsValley k` for `PaperLib.DyckWord.IsValley p k`. -/
abbrev IsValley (p : DyckWord) (k : ℕ) : Prop :=
  PaperLib.DyckWord.IsValley p k

/-- Dot-notation alias `p.IsPeakAtHeight h i` for `PaperLib.DyckWord.IsPeakAtHeight p h i`. -/
abbrev IsPeakAtHeight (p : DyckWord) (h i : ℕ) : Prop :=
  PaperLib.DyckWord.IsPeakAtHeight p h i

/-- Dot-notation alias `p.IsValleyAtHeight h i` for `PaperLib.DyckWord.IsValleyAtHeight p h i`. -/
abbrev IsValleyAtHeight (p : DyckWord) (h i : ℕ) : Prop :=
  PaperLib.DyckWord.IsValleyAtHeight p h i

/-- Dot-notation alias `p.ConsecPeaksAt h k i` for `PaperLib.DyckWord.ConsecPeaksAt p h k i`. -/
abbrev ConsecPeaksAt (p : DyckWord) (h k i : ℕ) : Prop :=
  PaperLib.DyckWord.ConsecPeaksAt p h k i

/-- Dot-notation alias `p.ConsecValleysAt h v i` for `PaperLib.DyckWord.ConsecValleysAt p h v i`.
-/
abbrev ConsecValleysAt (p : DyckWord) (h v i : ℕ) : Prop :=
  PaperLib.DyckWord.ConsecValleysAt p h v i

/-- Definitional expansion of `DyckWord.HeightBounded`. -/
theorem heightBounded_def (n : ℕ) (d : DyckWord) :
    d.HeightBounded n ↔ ∀ k : ℕ, d.height k ≤ n :=
  PaperLib.DyckWord.heightBounded_def n d

/-- Concatenation law for `DyckWord.HeightBounded`. -/
theorem heightBounded_add_iff (n : ℕ) (d₁ d₂ : DyckWord) :
    (d₁ + d₂).HeightBounded n ↔ d₁.HeightBounded n ∧ d₂.HeightBounded n :=
  PaperLib.DyckWord.heightBounded_add_iff n d₁ d₂

/-- Definitional expansion of `DyckWord.IsValley`. -/
theorem isValley_def (p : DyckWord) (k : ℕ) :
    p.IsValley k ↔ p.toList[k]? = some DyckStep.D ∧ p.toList[k + 1]? = some DyckStep.U :=
  PaperLib.DyckWord.isValley_def p k

/-- Definitional expansion of `DyckWord.IsPeakAtHeight`. -/
theorem isPeakAtHeight_def (p : DyckWord) (h i : ℕ) :
    p.IsPeakAtHeight h i ↔
      ∃ hi : i + 1 < p.toList.length,
        p.toList[i]'(Nat.lt_of_succ_lt hi) = DyckStep.U ∧ p.toList[i + 1]'hi = DyckStep.D ∧
          p.height (i + 2) = h :=
  PaperLib.DyckWord.isPeakAtHeight_def p h i

/-- Definitional expansion of `DyckWord.IsValleyAtHeight`. -/
theorem isValleyAtHeight_def (p : DyckWord) (h i : ℕ) :
    p.IsValleyAtHeight h i ↔
      ∃ hi : i + 1 < p.toList.length,
        p.toList[i]'(Nat.lt_of_succ_lt hi) = DyckStep.D ∧ p.toList[i + 1]'hi = DyckStep.U ∧
          p.height (i + 1) = h :=
  PaperLib.DyckWord.isValleyAtHeight_def p h i

/-- Definitional expansion of `DyckWord.ConsecPeaksAt`. -/
theorem consecPeaksAt_def (p : DyckWord) (h k i : ℕ) :
    p.ConsecPeaksAt h k i ↔ ∀ j < k, p.IsPeakAtHeight h (i + 2 * j) :=
  PaperLib.DyckWord.consecPeaksAt_def p h k i

/-- Definitional expansion of `DyckWord.ConsecValleysAt`. -/
theorem consecValleysAt_def (p : DyckWord) (h v i : ℕ) :
    p.ConsecValleysAt h v i ↔ ∀ j < v, p.IsValleyAtHeight h (i + 2 * j) :=
  PaperLib.DyckWord.consecValleysAt_def p h v i

end DyckWord

namespace Papers.arxiv_2406_16394

open PaperLib.DyckWord hiding HeightBounded IsValley IsPeakAtHeight IsValleyAtHeight ConsecPeaksAt
  ConsecValleysAt heightBounded_def heightBounded_add_iff isValley_def isPeakAtHeight_def
  isValleyAtHeight_def consecPeaksAt_def consecValleysAt_def
open DyckWord DyckStep

private theorem toList_add_eq (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList :=
  rfl

private theorem elev_add_ne_zero (k : ℕ) (r : DyckWord) : elev k + r ≠ 0 := by
  intro h
  have hsemi := congrArg semilength h
  simp at hsemi

/-! ### Reused step-list helpers for `replicate` prefix formulas -/

/-- Length of `(List.replicate m [a, b]).flatten` is `2 * m`. -/
theorem length_replicate_pair_flatten (m : ℕ) (a b : DyckStep) :
    (List.replicate m [a, b]).flatten.length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    change 2 + 2 * m = 2 * (m + 1)
    omega

/-- Taking the first `2 * k` steps of `(List.replicate m [a, b]).flatten` (`k ≤ m`) returns
`(List.replicate k [a, b]).flatten`. -/
theorem take_two_mul_replicate_pair_flatten {k m : ℕ} (hk : k ≤ m) (a b : DyckStep) :
    ((List.replicate m [a, b]).flatten).take (2 * k) = (List.replicate k [a, b]).flatten := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rcases m with _ | m
    · omega
    · rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
      have hmul : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
      rw [hmul]
      change a :: b :: List.take (2 * k) (List.replicate m [a, b]).flatten =
        a :: b :: (List.replicate k [a, b]).flatten
      rw [ih (by omega)]

/-! ### Leading `UD` extraction -/

/-- Number of leading `UD` (`elev 0`) prime factors at the start of a Dyck word `p`. -/
def leadingUDCount (p : DyckWord) : ℕ :=
  if _hp : p = 0 then 0
  else if p.insidePart = 0 then leadingUDCount p.outsidePart + 1
  else 0
termination_by p.semilength
decreasing_by exact semilength_outsidePart_lt _hp

/-- Remaining suffix of `p` after stripping all leading `UD` (`elev 0`) prime factors. -/
def leadingUDTail (p : DyckWord) : DyckWord :=
  if _hp : p = 0 then 0
  else if p.insidePart = 0 then leadingUDTail p.outsidePart
  else p
termination_by p.semilength
decreasing_by exact semilength_outsidePart_lt _hp

/-- Recursive unfolding equation for `leadingUDCount`. -/
theorem leadingUDCount_def (p : DyckWord) :
    leadingUDCount p =
      if p = 0 then 0 else if p.insidePart = 0 then leadingUDCount p.outsidePart + 1 else 0 := by
  rw [leadingUDCount]
  split_ifs <;> rfl

/-- Recursive unfolding equation for `leadingUDTail`. -/
theorem leadingUDTail_def (p : DyckWord) :
    leadingUDTail p =
      if p = 0 then 0 else if p.insidePart = 0 then leadingUDTail p.outsidePart else p := by
  rw [leadingUDTail]
  split_ifs <;> rfl

@[simp]
theorem leadingUDCount_zero : leadingUDCount 0 = 0 := by
  rw [leadingUDCount_def]
  simp

@[simp]
theorem leadingUDTail_zero : leadingUDTail 0 = 0 := by
  rw [leadingUDTail_def]
  simp

@[simp]
theorem leadingUDCount_elev_zero_add (r : DyckWord) :
    leadingUDCount (elev 0 + r) = leadingUDCount r + 1 := by
  rw [leadingUDCount_def]
  simp only [elev_add_ne_zero 0 r, ite_false, insidePart_add (elev_ne_zero 0), insidePart_elev,
    zigZag_zero, ite_true, outsidePart_add (elev_ne_zero 0), outsidePart_elev, zero_add]

@[simp]
theorem leadingUDTail_elev_zero_add (r : DyckWord) :
    leadingUDTail (elev 0 + r) = leadingUDTail r := by
  rw [leadingUDTail_def]
  simp only [elev_add_ne_zero 0 r, ite_false, insidePart_add (elev_ne_zero 0), insidePart_elev,
    zigZag_zero, ite_true, outsidePart_add (elev_ne_zero 0), outsidePart_elev, zero_add]

/-- When `1 ≤ k`, `elev k + r` starts with an elevated factor of semilength `≥ 2`, so its leading
`UD` count is `0`. -/
theorem leadingUDCount_elev_add_of_pos {k : ℕ} (hk : 1 ≤ k) (r : DyckWord) :
    leadingUDCount (elev k + r) = 0 := by
  have hin : (elev k + r).insidePart ≠ 0 := by
    rw [insidePart_add (elev_ne_zero k), insidePart_elev, ne_eq, zigZag_eq_zero_iff]
    omega
  rw [leadingUDCount_def]
  simp only [elev_add_ne_zero k r, hin, ite_false]

/-- When `1 ≤ k`, `elev k + r` has no leading `UD` factors, so `leadingUDTail` is `elev k + r`. -/
theorem leadingUDTail_elev_add_of_pos {k : ℕ} (hk : 1 ≤ k) (r : DyckWord) :
    leadingUDTail (elev k + r) = elev k + r := by
  have hin : (elev k + r).insidePart ≠ 0 := by
    rw [insidePart_add (elev_ne_zero k), insidePart_elev, ne_eq, zigZag_eq_zero_iff]
    omega
  rw [leadingUDTail_def]
  simp only [elev_add_ne_zero k r, hin, ite_false]

@[simp]
theorem leadingUDCount_zigZag_add (m : ℕ) (p : DyckWord) :
    leadingUDCount (zigZag m + p) = m + leadingUDCount p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [zigZag_succ, add_assoc, ← elev_zero, leadingUDCount_elev_zero_add, ih]
    omega

@[simp]
theorem leadingUDTail_zigZag_add (m : ℕ) (p : DyckWord) :
    leadingUDTail (zigZag m + p) = leadingUDTail p := by
  induction m with
  | zero => simp
  | succ m ih => rw [zigZag_succ, add_assoc, ← elev_zero, leadingUDTail_elev_zero_add, ih]

@[simp]
theorem leadingUDCount_zigZag (m : ℕ) : leadingUDCount (zigZag m) = m := by
  simpa using leadingUDCount_zigZag_add m 0

@[simp]
theorem leadingUDTail_zigZag (m : ℕ) : leadingUDTail (zigZag m) = 0 := by
  simpa using leadingUDTail_zigZag_add m 0

/-- Decomposition of any Dyck word `p` into its maximal prefix `zigZag (leadingUDCount p)` of
`UD` prime factors followed by `leadingUDTail p`. -/
theorem zigZag_add_leadingUDTail (p : DyckWord) :
    zigZag (leadingUDCount p) + leadingUDTail p = p := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [leadingUDCount_def, leadingUDTail_def]
    simp only [hp, ite_false]
    by_cases hin : p.insidePart = 0
    · have hlt := semilength_outsidePart_lt hp
      have ih := zigZag_add_leadingUDTail p.outsidePart
      simp only [hin, ite_true]
      rw [zigZag_succ, add_assoc, ih, ← hin, nest_insidePart_add_outsidePart hp]
    · simp only [hin, ite_false, zigZag_zero, zero_add]
termination_by p.semilength

/-- Stripping leading `UD` factors preserves any height bound `HeightBounded h`. -/
theorem heightBounded_leadingUDTail {h : ℕ} {p : DyckWord} (hp : p.HeightBounded h) :
    (leadingUDTail p).HeightBounded h := by
  rw [← zigZag_add_leadingUDTail p, heightBounded_add_iff] at hp
  exact hp.2

/-- Stripping leading `UD` factors preserves height at most `2`. -/
theorem heightBounded_two_leadingUDTail {p : DyckWord} (hp : p.HeightBounded 2) :
    (leadingUDTail p).HeightBounded 2 :=
  heightBounded_leadingUDTail hp

/-- Either `leadingUDTail p = 0`, or `leadingUDTail p` starts with a prime factor whose
`insidePart` has semilength at least `1`. -/
theorem leadingUDTail_eq_zero_or_one_le_semilength_insidePart (p : DyckWord) :
    leadingUDTail p = 0 ∨ 1 ≤ (leadingUDTail p).insidePart.semilength := by
  by_cases hp : p = 0
  · exact Or.inl (by simp [hp])
  · rw [leadingUDTail_def]
    simp only [hp, ite_false]
    by_cases hin : p.insidePart = 0
    · have hlt := semilength_outsidePart_lt hp
      simp only [hin, ite_true]
      exact leadingUDTail_eq_zero_or_one_le_semilength_insidePart p.outsidePart
    · simp only [hin, ite_false]
      have hsemi : p.insidePart.semilength ≠ 0 := semilength_eq_zero_iff.not.mpr hin
      exact Or.inr (by omega)
termination_by p.semilength

/-- `leadingUDTail p = 0` holds if and only if `p = zigZag p.semilength`. -/
theorem leadingUDTail_eq_zero_iff {p : DyckWord} :
    leadingUDTail p = 0 ↔ p = zigZag p.semilength := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ by rw [hp, leadingUDTail_zigZag]⟩
  have h := zigZag_add_leadingUDTail p
  rw [h0, add_zero] at h
  have hsemi := congrArg semilength h
  rw [semilength_zigZag] at hsemi
  exact h.symm.trans (congrArg zigZag hsemi)

/-- `leadingUDCount p` never exceeds `p.semilength`. -/
theorem leadingUDCount_le_semilength (p : DyckWord) :
    leadingUDCount p ≤ p.semilength := by
  have h := congrArg semilength (zigZag_add_leadingUDTail p)
  rw [semilength_add, semilength_zigZag] at h
  omega

/-! ### `HasOnePeak` and maximal `1`-peak blocks -/

/-- Predicate stating that the Dyck path `p` contains at least one `1`-peak. -/
def HasOnePeak (p : DyckWord) : Prop :=
  ∃ i < p.toList.length, p.IsPeakAtHeight 1 i

/-- Definitional expansion of `HasOnePeak`. -/
theorem hasOnePeak_def (p : DyckWord) :
    HasOnePeak p ↔ ∃ i < p.toList.length, p.IsPeakAtHeight 1 i :=
  Iff.rfl

/-- Unbounded existential characterization of `HasOnePeak`. -/
theorem hasOnePeak_iff {p : DyckWord} :
    HasOnePeak p ↔ ∃ i : ℕ, p.IsPeakAtHeight 1 i := by
  rw [hasOnePeak_def]
  constructor
  · rintro ⟨i, _, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    rw [isPeakAtHeight_def] at hi
    obtain ⟨hlt, hrest⟩ := hi
    exact ⟨i, by omega, by rw [isPeakAtHeight_def]; exact ⟨hlt, hrest⟩⟩

/-- Decidability of `HasOnePeak`. -/
instance instDecidablePredHasOnePeak : DecidablePred HasOnePeak := fun p ↦
  inferInstanceAs (Decidable (∃ i < p.toList.length, p.IsPeakAtHeight 1 i))

@[simp]
theorem not_hasOnePeak_zero : ¬ HasOnePeak 0 := by
  rw [hasOnePeak_iff]
  rintro ⟨i, hi⟩
  exact not_isPeakAtHeight_zero_word 1 i hi

@[simp]
theorem not_hasOnePeak_zigZag (m : ℕ) : ¬ HasOnePeak (zigZag m) := by
  rw [hasOnePeak_iff]
  rintro ⟨i, hi⟩
  exact not_isPeakAtHeight_one_zigZag m i hi

/-- A maximal block of `k ≥ 1` consecutive `1`-peaks starting at step index `i`, neither preceded
by a `1`-peak at `i - 2` nor followed by a `1`-peak at `i + 2 * k`. -/
def IsMaximalOnePeakBlockAt (p : DyckWord) (k i : ℕ) : Prop :=
  0 < k ∧ p.ConsecPeaksAt 1 k i ∧ (i < 2 ∨ ¬ p.IsPeakAtHeight 1 (i - 2)) ∧
    ¬ p.IsPeakAtHeight 1 (i + 2 * k)

/-- Definitional expansion of `IsMaximalOnePeakBlockAt`. -/
theorem isMaximalOnePeakBlockAt_def (p : DyckWord) (k i : ℕ) :
    IsMaximalOnePeakBlockAt p k i ↔
      0 < k ∧ p.ConsecPeaksAt 1 k i ∧ (i < 2 ∨ ¬ p.IsPeakAtHeight 1 (i - 2)) ∧
        ¬ p.IsPeakAtHeight 1 (i + 2 * k) :=
  Iff.rfl

/-- Decidability of `IsMaximalOnePeakBlockAt`. -/
instance instDecidableIsMaximalOnePeakBlockAt (p : DyckWord) (k i : ℕ) :
    Decidable (IsMaximalOnePeakBlockAt p k i) :=
  inferInstanceAs
    (Decidable (0 < k ∧ p.ConsecPeaksAt 1 k i ∧ (i < 2 ∨ ¬ p.IsPeakAtHeight 1 (i - 2)) ∧
      ¬ p.IsPeakAtHeight 1 (i + 2 * k)))

/-- Upper bounds on block length `k` and starting index `i` from `IsMaximalOnePeakBlockAt`. -/
theorem bounds_of_isMaximalOnePeakBlockAt {p : DyckWord} {k i : ℕ}
    (hm : IsMaximalOnePeakBlockAt p k i) :
    k < p.toList.length + 1 ∧ i < p.toList.length + 1 := by
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨hk, hc, _, _⟩ := hm
  have hlast := hc (k - 1) (by omega)
  rw [isPeakAtHeight_def] at hlast
  obtain ⟨hlt, _⟩ := hlast
  omega

/-- Any maximal `1`-peak block ends at or before `p.toList.length`:
`i + 2 * k + 1 ≤ p.toList.length`. -/
theorem end_le_length_of_isMaximalOnePeakBlockAt {p : DyckWord} {k i : ℕ}
    (hm : IsMaximalOnePeakBlockAt p k i) : i + 2 * k + 1 ≤ p.toList.length := by
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨hk, hc, _, _⟩ := hm
  have hlast := hc (k - 1) (by omega)
  rw [isPeakAtHeight_def] at hlast
  obtain ⟨hlt, _, _, hh⟩ := hlast
  have hidx : i + 2 * (k - 1) + 2 = i + 2 * k := by omega
  rw [hidx] at hh
  have hlt_len : i + 2 * k < p.toList.length := by
    by_contra! hge
    have h0 := height_eq_zero_of_ge p (k := i + 2 * k)
      (by rw [p.two_mul_semilength_eq_length]; exact hge)
    omega
  omega

/-- Any maximal `1`-peak block terminating at `i + 2 * t + 1 = p.toList.length` leaves `1 ≤ i`
and suffix `p.toList.drop i = (List.replicate t [U, D]).flatten ++ [D]`, i.e., `(UD)^t D`. -/
theorem suffix_eq_of_isMaximalOnePeakBlockAt_terminal {p : DyckWord} {t i : ℕ}
    (hm : IsMaximalOnePeakBlockAt p t i) (hend : i + 2 * t + 1 = p.toList.length) :
    1 ≤ i ∧ p.toList.drop i = (List.replicate t [U, D]).flatten ++ [D] := by
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨ht, hc, _, _⟩ := hm
  have hp0 := hc 0 ht
  have hi_pos : 1 ≤ i := by
    have hhi := (height_of_isPeakAtHeight hp0).1
    rcases i with _ | i
    · rw [height_zero] at hhi; omega
    · omega
  have hlast := hc (t - 1) (by omega)
  rw [isPeakAtHeight_def] at hlast
  obtain ⟨hlt_last, _, _, hh_last⟩ := hlast
  have hidx1 : i + 2 * (t - 1) + 2 = i + 2 * t := by omega
  rw [hidx1] at hh_last
  have hD_end : p.toList[i + 2 * t]'(by omega) = D := by
    rcases DyckStep.dichotomy (p.toList[i + 2 * t]'(by omega)) with hU | hD
    · have hu := height_succ_of_U (by omega : i + 2 * t < p.toList.length) hU
      have h0 := height_eq_zero_of_ge p (k := i + 2 * t + 1)
        (by rw [p.two_mul_semilength_eq_length, hend])
      omega
    · exact hD
  refine ⟨hi_pos, List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_⟩
  · rw [List.length_drop, List.length_append, length_replicate_pair_flatten, List.length_singleton]
    omega
  · rw [List.getElem_drop]
    have hlt_len : i + k < p.toList.length := by
      rw [List.length_drop] at hk₁
      omega
    have hk_bound : k < 2 * t + 1 := by
      rw [List.length_drop] at hk₁
      omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk_bound) with rfl | hkt
    · have hge : (List.replicate t [U, D]).flatten.length ≤ 2 * t := by
        rw [length_replicate_pair_flatten]
      rw [List.getElem_append_right hge]
      simp only [length_replicate_pair_flatten, Nat.sub_self, List.getElem_singleton]
      exact hD_end
    · have hlt_rep : k < (List.replicate t [U, D]).flatten.length := by
        rw [length_replicate_pair_flatten]; exact hkt
      rw [List.getElem_append_left hlt_rep]
      have hrep_get : ((List.replicate t [U, D]).flatten)[k]'hlt_rep =
          (zigZag t).toList[k]'(by rw [length_toList_zigZag]; exact hkt) := by
        simp only [toList_zigZag]
      rw [hrep_get, getElem_toList_zigZag (by rw [length_toList_zigZag]; exact hkt)]
      rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · have hck := hc m (by omega)
        rw [isPeakAtHeight_def] at hck
        obtain ⟨_, hU, _, _⟩ := hck
        have hmod : 2 * m % 2 = 0 := by omega
        simp only [hmod, ite_true]
        simpa [show i + 2 * m = i + (2 * m) by rfl] using hU
      · have hck := hc m (by omega)
        rw [isPeakAtHeight_def] at hck
        obtain ⟨_, _, hD, _⟩ := hck
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        simp only [hmod, ite_false]
        simpa [show i + (2 * m + 1) = i + 2 * m + 1 by omega] using hD

/-- In a height-at-most-`2` Dyck path, every maximal `1`-peak block either terminates the path
(`i + 2 * k + 1 = p.toList.length`) or is immediately followed by a `0`-valley at `i + 2 * k`. -/
theorem isValleyAtHeight_zero_or_end_of_isMaximalOnePeakBlockAt {p : DyckWord} {k i : ℕ}
    (hmax : p.HeightBounded 2) (hm : IsMaximalOnePeakBlockAt p k i) :
    i + 2 * k + 1 = p.toList.length ∨ p.IsValleyAtHeight 0 (i + 2 * k) := by
  have hend_le := end_le_length_of_isMaximalOnePeakBlockAt hm
  rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def] at hm
  obtain ⟨hk, hc, _, hno⟩ := hm
  have hlast := hc (k - 1) (by omega)
  rw [isPeakAtHeight_def] at hlast
  obtain ⟨hlt_last, _, _, hh_last⟩ := hlast
  have hidx1 : i + 2 * (k - 1) + 2 = i + 2 * k := by omega
  rw [hidx1] at hh_last
  have hlt_next : i + 2 * k < p.toList.length := by omega
  have hstepD : p.toList[i + 2 * k] = D := by
    rcases DyckStep.dichotomy p.toList[i + 2 * k] with hU | hD
    · have h2 : p.height (i + 2 * k + 1) = 2 := by
        rw [height_succ_of_U hlt_next hU, hh_last]
      have hlt_after : i + 2 * k + 1 < p.toList.length := by
        by_contra! hge
        have h0 := height_eq_zero_of_ge p (k := i + 2 * k + 1)
          (by rw [p.two_mul_semilength_eq_length]; exact hge)
        omega
      have hstepD' : p.toList[i + 2 * k + 1] = D := by
        rcases DyckStep.dichotomy p.toList[i + 2 * k + 1] with hU' | hD'
        · have h3 := height_succ_of_U hlt_after hU'
          have hbd := (heightBounded_def 2 p).mp hmax (i + 2 * k + 1 + 1)
          omega
        · exact hD'
      have hpeak_next : p.IsPeakAtHeight 1 (i + 2 * k) := by
        rw [isPeakAtHeight_def]
        exact ⟨hlt_after, hU, hstepD', by rw [height_succ_of_D hlt_after hstepD', h2]⟩
      exact absurd hpeak_next hno
    · exact hD
  have hheight0 : p.height (i + 2 * k + 1) = 0 := by
    rw [height_succ_of_D hlt_next hstepD, hh_last]
  rcases eq_or_lt_of_le hend_le with hend | hcont
  · exact Or.inl hend
  · refine Or.inr ?_
    rw [isValleyAtHeight_def]
    refine ⟨hcont, hstepD, ?_, hheight0⟩
    rcases DyckStep.dichotomy p.toList[i + 2 * k + 1] with hU | hD
    · exact hU
    · have hpos := height_pos_of_D hcont hD
      omega

private theorem left_extend_onePeak {p : DyckWord} :
    ∀ n i : ℕ, i / 2 = n → p.IsPeakAtHeight 1 i →
      ∃ i₀ a : ℕ, i = i₀ + 2 * a ∧ (i₀ < 2 ∨ ¬ p.IsPeakAtHeight 1 (i₀ - 2)) ∧
        ∀ j ≤ a, p.IsPeakAtHeight 1 (i₀ + 2 * j)
  | n, i, hn, hi => by
    by_cases hprev : i < 2 ∨ ¬ p.IsPeakAtHeight 1 (i - 2)
    · refine ⟨i, 0, by omega, hprev, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simpa using hi
    · push Not at hprev
      have hlt : (i - 2) / 2 < n := by omega
      obtain ⟨i₀, a', hi_eq, hleft, hall⟩ :=
        left_extend_onePeak ((i - 2) / 2) (i - 2) rfl hprev.2
      refine ⟨i₀, a' + 1, by omega, hleft, fun j hj ↦ ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hlt_j
      · have heq : i₀ + 2 * (a' + 1) = i := by omega
        rwa [heq]
      · exact hall j (by omega)
termination_by n => n

private theorem right_extend_onePeak {p : DyckWord} :
    ∀ d i₀ a : ℕ, p.toList.length - (i₀ + 2 * a) = d →
      (i₀ < 2 ∨ ¬ p.IsPeakAtHeight 1 (i₀ - 2)) →
      (∀ j ≤ a, p.IsPeakAtHeight 1 (i₀ + 2 * j)) →
      ∃ k : ℕ, a < k ∧ IsMaximalOnePeakBlockAt p k i₀
  | d, i₀, a, hd, hleft, hall => by
    by_cases hnext : p.IsPeakAtHeight 1 (i₀ + 2 * (a + 1))
    · have hnext' := hnext
      rw [isPeakAtHeight_def] at hnext'
      obtain ⟨hlt, _⟩ := hnext'
      have ha_peak := hall a le_rfl
      rw [isPeakAtHeight_def] at ha_peak
      obtain ⟨hlt_a, _⟩ := ha_peak
      have hd_lt : p.toList.length - (i₀ + 2 * (a + 1)) < d := by omega
      have hall' : ∀ j ≤ a + 1, p.IsPeakAtHeight 1 (i₀ + 2 * j) := by
        intro j hj
        rcases eq_or_lt_of_le hj with rfl | hlt_j
        · exact hnext
        · exact hall j (by omega)
      obtain ⟨k, hk_gt, hm⟩ :=
        right_extend_onePeak (p.toList.length - (i₀ + 2 * (a + 1))) i₀ (a + 1) rfl hleft hall'
      exact ⟨k, by omega, hm⟩
    · refine ⟨a + 1, by omega, ?_⟩
      rw [isMaximalOnePeakBlockAt_def, consecPeaksAt_def]
      exact ⟨by omega, fun j hj ↦ hall j (by omega), hleft, hnext⟩
termination_by d => d

/-- Every `1`-peak in `p` belongs to some maximal `1`-peak block `IsMaximalOnePeakBlockAt p k i₀`.
-/
theorem exists_isMaximalOnePeakBlockAt_of_isPeakAtHeight {p : DyckWord} {i : ℕ}
    (hi : p.IsPeakAtHeight 1 i) :
    ∃ k i₀ j : ℕ, j < k ∧ i = i₀ + 2 * j ∧ IsMaximalOnePeakBlockAt p k i₀ := by
  obtain ⟨i₀, a, hi_eq, hleft, hall⟩ := left_extend_onePeak (i / 2) i rfl hi
  obtain ⟨k, hk_gt, hm⟩ :=
    right_extend_onePeak (p.toList.length - (i₀ + 2 * a)) i₀ a rfl hleft hall
  exact ⟨k, i₀, a, hk_gt, hi_eq, hm⟩

/-- Avoiding `r + 1` consecutive `1`-peaks (`1 ≤ r`) is equivalent to having every maximal
`1`-peak block of length at most `r`. -/
theorem forall_not_consecPeaksAt_one_iff_forall_isMaximalOnePeakBlockAt_le {p : DyckWord} {r : ℕ}
    (hr : 1 ≤ r) :
    (∀ i : ℕ, ¬ p.ConsecPeaksAt 1 (r + 1) i) ↔
      ∀ k i : ℕ, IsMaximalOnePeakBlockAt p k i → k ≤ r := by
  constructor
  · intro hno k i hm
    by_contra! hgt
    rw [isMaximalOnePeakBlockAt_def] at hm
    exact hno i (consecPeaksAt_mono (by omega) hm.2.1)
  · intro hle i hc
    rw [consecPeaksAt_def] at hc
    have h0 := hc 0 (by omega)
    obtain ⟨i₀, a, hi_eq, hleft, hall⟩ := left_extend_onePeak (i / 2) i rfl h0
    have hall_ext : ∀ j ≤ a + r, p.IsPeakAtHeight 1 (i₀ + 2 * j) := by
      intro j hj
      rcases le_or_gt j a with hja | hja
      · exact hall j hja
      · have hj_lt : j - a < r + 1 := by omega
        have hc' := hc (j - a) hj_lt
        have hidx : i + 2 * (j - a) = i₀ + 2 * j := by omega
        rwa [hidx] at hc'
    obtain ⟨k, hk_gt, hm⟩ :=
      right_extend_onePeak (p.toList.length - (i₀ + 2 * (a + r))) i₀ (a + r) rfl hleft hall_ext
    have hkr := hle k i₀ hm
    omega

/-! ### Prime-head shift equivalences for `elev 0 + r` and `elev k + r` -/

/-- `1`-peaks in `elev 0 + r` occur exclusively in `r`, shifted by `2`. -/
theorem isPeakAtHeight_one_elev_zero_add_iff {r : DyckWord} {i : ℕ} :
    (elev 0 + r).IsPeakAtHeight 1 i ↔ 2 ≤ i ∧ r.IsPeakAtHeight 1 (i - 2) := by
  have hlen : (elev 0).toList.length = 2 := length_toList_elev 0
  have hlist : (elev 0 + r).toList = U :: D :: r.toList := by
    rw [toList_add_eq, toList_elev, zigZag_zero]
    rfl
  rcases lt_or_ge i 2 with hi | hi
  · refine iff_of_false ?_ (by omega)
    rcases i with _ | i
    · rw [isPeakAtHeight_def]
      rintro ⟨_, _, _, hh⟩
      have h0 : (elev 0 + r).height 2 = 0 := by
        simpa [hlen] using height_length_add (elev 0) r 0
      exact absurd (h0.symm.trans hh) (by decide)
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [isPeakAtHeight_def]
      rintro ⟨hlt, hU, _, _⟩
      have hD : (elev 0 + r).toList[1] = D := by
        rw [List.getElem_of_eq hlist (by omega)]; rfl
      exact absurd (hD.symm.trans hU) (by decide)
  · constructor
    · intro hp
      refine ⟨hi, ?_⟩
      simpa [hlen] using (isPeakAtHeight_add_right_iff (p := elev 0) (by omega)).mp hp
    · rintro ⟨_, hp⟩
      exact (isPeakAtHeight_add_right_iff (p := elev 0) (by omega)).mpr (by simpa [hlen] using hp)

/-- `1`-valleys in `elev 0 + r` occur exclusively in `r`, shifted by `2`. -/
theorem isValleyAtHeight_one_elev_zero_add_iff {r : DyckWord} {i : ℕ} :
    (elev 0 + r).IsValleyAtHeight 1 i ↔ 2 ≤ i ∧ r.IsValleyAtHeight 1 (i - 2) := by
  have hlen : (elev 0).toList.length = 2 := length_toList_elev 0
  have hlist : (elev 0 + r).toList = U :: D :: r.toList := by
    rw [toList_add_eq, toList_elev, zigZag_zero]
    rfl
  rcases lt_or_ge i 2 with hi | hi
  · refine iff_of_false ?_ (by omega)
    rcases i with _ | i
    · rw [isValleyAtHeight_def]
      rintro ⟨hlt, hD, _, _⟩
      have hU : (elev 0 + r).toList[0] = U := by
        rw [List.getElem_of_eq hlist (by omega)]; rfl
      exact absurd (hU.symm.trans hD) (by decide)
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [isValleyAtHeight_def]
      rintro ⟨_, _, _, hh⟩
      have h0 : (elev 0 + r).height 2 = 0 := by
        simpa [hlen] using height_length_add (elev 0) r 0
      exact absurd (h0.symm.trans hh) (by decide)
  · constructor
    · intro hv
      refine ⟨hi, ?_⟩
      simpa [hlen] using (isValleyAtHeight_add_right_iff (p := elev 0) (by omega)).mp hv
    · rintro ⟨_, hv⟩
      exact (isValleyAtHeight_add_right_iff (p := elev 0) (by omega)).mpr (by simpa [hlen] using hv)

/-- For `2 ≤ i`, `0`-valley runs in `elev 0 + r` starting at `i` correspond to `0`-valley runs in
`r` starting at `i - 2`. -/
theorem consecValleysAt_zero_elev_zero_add_iff {r : DyckWord} {v i : ℕ} (hi : 2 ≤ i) :
    (elev 0 + r).ConsecValleysAt 0 v i ↔ r.ConsecValleysAt 0 v (i - 2) := by
  have hlen : (elev 0).toList.length = 2 := length_toList_elev 0
  simpa [hlen] using consecValleysAt_add_right_iff (p := elev 0) (r := r) (h := 0) (v := v)
    (by rw [hlen]; exact hi)

/-- Maximal `1`-peak blocks in `elev 0 + r` correspond to maximal `1`-peak blocks in `r` shifted
by `2`. -/
theorem isMaximalOnePeakBlockAt_elev_zero_add_iff {r : DyckWord} {k i : ℕ} :
    IsMaximalOnePeakBlockAt (elev 0 + r) k i ↔ 2 ≤ i ∧ IsMaximalOnePeakBlockAt r k (i - 2) := by
  rw [isMaximalOnePeakBlockAt_def, isMaximalOnePeakBlockAt_def, consecPeaksAt_def,
    consecPeaksAt_def]
  rcases lt_or_ge i 2 with hi | hi
  · refine iff_of_false ?_ (by omega)
    rintro ⟨hk, hc, _, _⟩
    have h0 := (isPeakAtHeight_one_elev_zero_add_iff.mp (by simpa using hc 0 hk)).1
    omega
  · constructor
    · rintro ⟨hk, hc, hleft, hright⟩
      refine ⟨hi, hk, fun j hj ↦ ?_, ?_, fun hp ↦ hright ?_⟩
      · have hstep := isPeakAtHeight_one_elev_zero_add_iff.mp (hc j hj)
        simpa [show i + 2 * j - 2 = i - 2 + 2 * j by omega] using hstep.2
      · rcases lt_or_ge i 4 with hi4 | hi4
        · exact Or.inl (by omega)
        · exact Or.inr fun hp ↦ (hleft.resolve_left (by omega))
            (isPeakAtHeight_one_elev_zero_add_iff.mpr ⟨by omega, hp⟩)
      · exact isPeakAtHeight_one_elev_zero_add_iff.mpr
          ⟨by omega, by simpa [show i + 2 * k - 2 = i - 2 + 2 * k by omega] using hp⟩
    · rintro ⟨_, hk, hc, hleft, hright⟩
      refine ⟨hk, fun j hj ↦ ?_, Or.inr fun hprev ↦ ?_, fun hnext ↦ ?_⟩
      · exact isPeakAtHeight_one_elev_zero_add_iff.mpr
          ⟨by omega, by simpa [show i + 2 * j - 2 = i - 2 + 2 * j by omega] using hc j hj⟩
      · obtain ⟨hge2, hp⟩ := isPeakAtHeight_one_elev_zero_add_iff.mp hprev
        exact (hleft.resolve_left (by omega)) hp
      · obtain ⟨_, hp⟩ := isPeakAtHeight_one_elev_zero_add_iff.mp hnext
        exact hright (by simpa [show i + 2 * k - 2 = i - 2 + 2 * k by omega] using hp)

@[simp]
theorem hasOnePeak_elev_zero_add_iff {r : DyckWord} :
    HasOnePeak (elev 0 + r) ↔ HasOnePeak r := by
  rw [hasOnePeak_iff, hasOnePeak_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i - 2, (isPeakAtHeight_one_elev_zero_add_iff.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i + 2, isPeakAtHeight_one_elev_zero_add_iff.mpr ⟨by omega, by simpa using hi⟩⟩⟩

@[simp]
theorem hasOnePeak_zigZag_add_iff {m : ℕ} {r : DyckWord} :
    HasOnePeak (zigZag m + r) ↔ HasOnePeak r := by
  induction m with
  | zero => simp
  | succ m ih => rw [zigZag_succ, add_assoc, ← elev_zero, hasOnePeak_elev_zero_add_iff, ih]

/-- Characterization of `1`-peaks in `elev k + r` (valid for all `k : ℕ` and `r : DyckWord`):
either `i = 1 + 2 * j` with `j < k` inside the initial `elev k` factor, or `2 * k + 2 ≤ i` and
`r.IsPeakAtHeight 1 (i - (2 * k + 2))`. -/
theorem isPeakAtHeight_one_elev_add_iff {k : ℕ} {r : DyckWord} {i : ℕ} :
    (elev k + r).IsPeakAtHeight 1 i ↔
      (∃ j < k, i = 1 + 2 * j) ∨ (2 * k + 2 ≤ i ∧ r.IsPeakAtHeight 1 (i - (2 * k + 2))) := by
  have hlen_elev : (elev k).toList.length = 2 * k + 2 := length_toList_elev k
  rcases le_or_gt (2 * k + 2) i with hge | hlt
  · have hno : ¬ ∃ j < k, i = 1 + 2 * j := by rintro ⟨j, hj, rfl⟩; omega
    rw [or_iff_right hno]
    refine ⟨fun hp ↦ ⟨hge, ?_⟩, fun ⟨_, hp⟩ ↦ ?_⟩
    · simpa [hlen_elev] using (isPeakAtHeight_add_right_iff (p := elev k) (by omega)).mp hp
    · exact (isPeakAtHeight_add_right_iff (p := elev k) (by omega)).mpr
        (by simpa [hlen_elev] using hp)
  · have hnoR : ¬ (2 * k + 2 ≤ i ∧ r.IsPeakAtHeight 1 (i - (2 * k + 2))) := by omega
    rw [or_iff_left hnoR]
    constructor
    · rw [isPeakAtHeight_def]
      rintro ⟨hlt_len, hU, hD, hh⟩
      rcases eq_or_lt_of_le (by omega : i ≤ 2 * k + 1) with rfl | hi_lt
      · have hstep := getElem_elev_add_left (k := k) (r := r) (i := 2 * k + 1) (by omega)
          (by omega)
        simp at hstep
        exact absurd (hstep.symm.trans hU) (by decide)
      · rcases eq_or_lt_of_le (by omega : i ≤ 2 * k) with rfl | hi_lt2
        · have hh0 := height_elev_add_left (k := k) (r := r) (i := 2 * k + 2) le_rfl
          simp at hh0
          omega
        · have hh_val := height_elev_add_left (k := k) (r := r) (i := i + 2) (by omega)
          have hne0 : i + 2 ≠ 0 := by omega
          have hne2 : i + 2 ≠ 2 * k + 2 := by omega
          simp only [hne0, hne2, or_self, ite_false] at hh_val
          have hodd : i % 2 = 1 := by
            by_contra heven
            have hmod : (i + 2) % 2 = 0 := by omega
            simp only [hmod, ite_true] at hh_val
            omega
          exact ⟨i / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have htot : (elev k + r).toList.length = 2 * k + 2 + r.toList.length := by
        rw [toList_add_eq, List.length_append, length_toList_elev]
      rw [isPeakAtHeight_def]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have hs := getElem_elev_add_left (k := k) (r := r) (i := 1 + 2 * j) (by omega) (by omega)
        have h1 : 1 + 2 * j ≠ 0 := by omega
        have h2 : 1 + 2 * j ≠ 2 * k + 1 := by omega
        have h3 : (1 + 2 * j - 1) % 2 = 0 := by omega
        simpa [h1, h2, h3] using hs
      · have hs := getElem_elev_add_left (k := k) (r := r) (i := 1 + 2 * j + 1) (by omega)
          (by omega)
        have h1 : 1 + 2 * j + 1 ≠ 0 := by omega
        have h2 : 1 + 2 * j + 1 ≠ 2 * k + 1 := by omega
        have h3 : (1 + 2 * j + 1 - 1) % 2 ≠ 0 := by omega
        simpa [h1, h2, h3] using hs
      · have hh := height_elev_add_left (k := k) (r := r) (i := 1 + 2 * j + 2) (by omega)
        have h1 : ¬ (1 + 2 * j + 2 = 0 ∨ 1 + 2 * j + 2 = 2 * k + 2) := by omega
        have h3 : ¬ ((1 + 2 * j + 2) % 2 = 0) := by omega
        simp only [h1, h3, ite_false] at hh
        exact hh

/-- When `1 ≤ k`, `elev k + r` always contains a `1`-peak (at step index `1`). -/
theorem hasOnePeak_elev_add_of_pos {k : ℕ} (hk : 1 ≤ k) (r : DyckWord) :
    HasOnePeak (elev k + r) :=
  hasOnePeak_iff.mpr ⟨1, isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨0, by omega, by simp⟩)⟩

/-- **Characterization of `HasOnePeak` for height-at-most-`2` Dyck words**: when
`p.HeightBounded 2`, `p` contains a `1`-peak if and only if `p ≠ zigZag p.semilength`. -/
theorem hasOnePeak_iff_ne_zigZag {p : DyckWord} (hmax : p.HeightBounded 2) :
    HasOnePeak p ↔ p ≠ zigZag p.semilength := by
  refine ⟨fun hp heq ↦ not_hasOnePeak_zigZag _ (heq ▸ hp), fun hne ↦ ?_⟩
  have htail_ne : leadingUDTail p ≠ 0 := mt leadingUDTail_eq_zero_iff.mp hne
  have hsemi_pos : 1 ≤ (leadingUDTail p).insidePart.semilength :=
    (leadingUDTail_eq_zero_or_one_le_semilength_insidePart p).resolve_left htail_ne
  obtain ⟨htail_eq, _⟩ :=
    eq_elev_add_of_heightBounded_two htail_ne (heightBounded_two_leadingUDTail hmax)
  rw [← zigZag_add_leadingUDTail p, hasOnePeak_zigZag_add_iff, htail_eq]
  exact hasOnePeak_elev_add_of_pos hsemi_pos _

/-- Decomposition of maximal `1`-peak blocks in `elev k + r` when `1 ≤ k`: either the initial
block of length `m = k` at index `i = 1`, or a maximal `1`-peak block in `r` at index
`i - (2 * k + 2)` with `2 * k + 2 ≤ i`. -/
theorem isMaximalOnePeakBlockAt_elev_add_iff {k : ℕ} (hk : 1 ≤ k) {r : DyckWord} {m i : ℕ} :
    IsMaximalOnePeakBlockAt (elev k + r) m i ↔
      (i = 1 ∧ m = k) ∨ (2 * k + 2 ≤ i ∧ IsMaximalOnePeakBlockAt r m (i - (2 * k + 2))) := by
  rw [isMaximalOnePeakBlockAt_def, isMaximalOnePeakBlockAt_def, consecPeaksAt_def,
    consecPeaksAt_def]
  rcases le_or_gt (2 * k + 2) i with hge | hlt
  · rw [or_iff_right (by omega : ¬ (i = 1 ∧ m = k))]
    constructor
    · rintro ⟨hm, hc, hleft, hright⟩
      refine ⟨hge, hm, fun j hj ↦ ?_, ?_, fun hp ↦ hright ?_⟩
      · rcases isPeakAtHeight_one_elev_add_iff.mp (hc j hj) with ⟨j', hj', heq⟩ | ⟨_, hrp⟩
        · omega
        · simpa [show i + 2 * j - (2 * k + 2) = i - (2 * k + 2) + 2 * j by omega] using hrp
      · rcases lt_or_ge i (2 * k + 4) with hi4 | hi4
        · exact Or.inl (by omega)
        · refine Or.inr fun hp ↦ (hleft.resolve_left (by omega))
            (isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩))
          simpa [show i - 2 - (2 * k + 2) = i - (2 * k + 2) - 2 by omega] using hp
      · refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
        simpa [show i + 2 * m - (2 * k + 2) = i - (2 * k + 2) + 2 * m by omega] using hp
    · rintro ⟨_, hm, hc, hleft, hright⟩
      refine ⟨hm, fun j hj ↦ ?_, Or.inr fun hprev ↦ ?_, fun hnext ↦ ?_⟩
      · refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
        simpa [show i + 2 * j - (2 * k + 2) = i - (2 * k + 2) + 2 * j by omega] using hc j hj
      · rcases isPeakAtHeight_one_elev_add_iff.mp hprev with ⟨j', hj', heq⟩ | ⟨hge2, hrprev⟩
        · omega
        · exact (hleft.resolve_left (by omega))
            (by simpa [show i - 2 - (2 * k + 2) = i - (2 * k + 2) - 2 by omega] using hrprev)
      · rcases isPeakAtHeight_one_elev_add_iff.mp hnext with ⟨j', hj', heq⟩ | ⟨_, hrnext⟩
        · omega
        · exact hright
            (by simpa [show i + 2 * m - (2 * k + 2) = i - (2 * k + 2) + 2 * m by omega]
              using hrnext)
  · rw [or_iff_left (by omega : ¬ (2 * k + 2 ≤ i ∧ 0 < m ∧
        (∀ j < m, r.IsPeakAtHeight 1 (i - (2 * k + 2) + 2 * j)) ∧
        (i - (2 * k + 2) < 2 ∨ ¬r.IsPeakAtHeight 1 (i - (2 * k + 2) - 2)) ∧
        ¬r.IsPeakAtHeight 1 (i - (2 * k + 2) + 2 * m)))]
    constructor
    · rintro ⟨hm, hc, hleft, hright⟩
      rcases isPeakAtHeight_one_elev_add_iff.mp (by simpa using hc 0 hm) with
        ⟨j₀, hj₀, hi_eq⟩ | ⟨hge, _⟩
      · have hj₀_zero : j₀ = 0 := by
          by_contra hj_pos
          exact (hleft.resolve_left (by omega))
            (isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨j₀ - 1, by omega, by omega⟩))
        subst hj₀_zero
        have hi1 : i = 1 := by omega
        subst hi1
        have hm_le : m ≤ k := by
          by_contra hm_gt
          rcases isPeakAtHeight_one_elev_add_iff.mp (hc k (by omega)) with
            ⟨j', hj', heq⟩ | ⟨hge, _⟩ <;> omega
        have hk_le : k ≤ m := by
          by_contra hm_lt
          exact hright (isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨m, by omega, rfl⟩))
        exact ⟨rfl, by omega⟩
      · omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨by omega, fun j hj ↦ isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨j, hj, rfl⟩),
        Or.inl (by decide), ?_⟩
      rw [isPeakAtHeight_one_elev_add_iff]
      rintro (⟨j, hj, heq⟩ | ⟨hge, _⟩) <;> omega

/-! ### Exact `0`-valley run measurements after `elev k` -/

/-- For `2 * k + 2 ≤ i`, `0`-valley runs in `elev k + r` starting at `i` shift to `i - (2 * k + 2)`
in `r`. -/
theorem consecValleysAt_zero_elev_add_shift {k : ℕ} {r : DyckWord} {v i : ℕ}
    (hi : 2 * k + 2 ≤ i) :
    (elev k + r).ConsecValleysAt 0 v i ↔ r.ConsecValleysAt 0 v (i - (2 * k + 2)) := by
  have hlen : (elev k).toList.length = 2 * k + 2 := length_toList_elev k
  simpa [hlen] using consecValleysAt_add_right_iff (p := elev k) (r := r) (h := 0) (v := v)
    (by rw [hlen]; exact hi)

/-- For `p ≠ 0` and `j < m`, `p + (zigZag m + t)` has a `0`-valley at
`p.toList.length - 1 + 2 * j`. -/
private theorem isValleyAtHeight_zero_after_nonempty {p t : DyckWord} (hp : p ≠ 0) {m j : ℕ}
    (hj : j < m) :
    (p + (zigZag m + t)).IsValleyAtHeight 0 (p.toList.length - 1 + 2 * j) := by
  have hnil : p.toList ≠ [] := toList_ne_nil.mpr hp
  have hp_pos : 0 < p.toList.length := List.length_pos_of_ne_nil hnil
  have hlastD : p.toList[p.toList.length - 1] = D := by
    rw [← List.getLast_eq_getElem hnil]; exact getLast_eq_D p hnil
  have hlen_tot : (p + (zigZag m + t)).toList.length =
      p.toList.length + 2 * m + t.toList.length := by
    rw [toList_add_eq, toList_add_eq, List.length_append, List.length_append, length_toList_zigZag,
      Nat.add_assoc]
  have hlist_tot : (p + (zigZag m + t)).toList = p.toList ++ ((zigZag m).toList ++ t.toList) := rfl
  rw [isValleyAtHeight_def]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rcases j with _ | j
    · simp only [Nat.mul_zero, Nat.add_zero]
      rw [List.getElem_of_eq hlist_tot (by omega), List.getElem_append_left (by omega)]
      exact hlastD
    · rw [List.getElem_of_eq hlist_tot (by omega), List.getElem_append_right (by omega)]
      have hlt_zz :
          p.toList.length - 1 + 2 * (j + 1) - p.toList.length < (zigZag m).toList.length := by
        rw [length_toList_zigZag]; omega
      have hmod : (p.toList.length - 1 + 2 * (j + 1) - p.toList.length) % 2 ≠ 0 := by omega
      rw [List.getElem_append_left hlt_zz, getElem_toList_zigZag hlt_zz]
      simp [hmod]
  · rw [List.getElem_of_eq hlist_tot (by omega), List.getElem_append_right (by omega)]
    have hlt_zz : p.toList.length - 1 + 2 * j + 1 - p.toList.length < (zigZag m).toList.length := by
      rw [length_toList_zigZag]; omega
    have hmod : (p.toList.length - 1 + 2 * j + 1 - p.toList.length) % 2 = 0 := by omega
    rw [List.getElem_append_left hlt_zz, getElem_toList_zigZag hlt_zz]
    simp [hmod]
  · have hidx : p.toList.length - 1 + 2 * j + 1 = p.toList.length + 2 * j := by omega
    rw [hidx, height_length_add, height_add_left (by rw [length_toList_zigZag]; omega),
      height_zigZag]
    simp

/-- For `r` of height at most `2` without `1`-peaks (`¬ HasOnePeak r`), the maximal number of
consecutive `0`-valleys in `elev k + r` starting at `2 * k + 1` is `r.semilength`:
`(elev k + r).ConsecValleysAt 0 v (2 * k + 1) ↔ v ≤ r.semilength`. -/
theorem consecValleysAt_zero_after_elev_of_not_hasOnePeak {k : ℕ} {r : DyckWord}
    (hmax : r.HeightBounded 2) (hno : ¬ HasOnePeak r) {v : ℕ} :
    (elev k + r).ConsecValleysAt 0 v (2 * k + 1) ↔ v ≤ r.semilength := by
  have hr_eq : r = zigZag r.semilength :=
    not_not.mp (mt (hasOnePeak_iff_ne_zigZag hmax).mpr hno)
  rw [consecValleysAt_def]
  constructor
  · intro hc
    by_contra hgt
    have hlast := hc r.semilength (by omega)
    rw [isValleyAtHeight_def] at hlast
    obtain ⟨hlt, _⟩ := hlast
    have hlen : (elev k + r).toList.length = 2 * k + 2 + 2 * r.semilength := by
      rw [toList_add_eq, List.length_append, length_toList_elev, ← two_mul_semilength_eq_length]
    omega
  · intro hv j hj
    have hidx : 2 * k + 1 = (elev k).toList.length - 1 := by rw [length_toList_elev]; omega
    conv in 2 * k + 1 + 2 * j => rw [hidx]
    have hconv : elev k + r = elev k + (zigZag r.semilength + 0) := by rw [add_zero, ← hr_eq]
    rw [hconv]
    exact isValleyAtHeight_zero_after_nonempty (elev_ne_zero k) (lt_of_lt_of_le hj hv)

/-- For `r` of height at most `2` containing at least one `1`-peak (`HasOnePeak r`), the maximal
number of consecutive `0`-valleys in `elev k + r` starting at `2 * k + 1` is
`leadingUDCount r + 1`:
`(elev k + r).ConsecValleysAt 0 v (2 * k + 1) ↔ v ≤ leadingUDCount r + 1`. -/
theorem consecValleysAt_zero_after_elev_of_hasOnePeak {k : ℕ} {r : DyckWord}
    (hmax : r.HeightBounded 2) (hhas : HasOnePeak r) {v : ℕ} :
    (elev k + r).ConsecValleysAt 0 v (2 * k + 1) ↔ v ≤ leadingUDCount r + 1 := by
  have hr_ne : r ≠ zigZag r.semilength := (hasOnePeak_iff_ne_zigZag hmax).mp hhas
  have htail_ne : leadingUDTail r ≠ 0 := mt leadingUDTail_eq_zero_iff.mp hr_ne
  have hsemi_pos : 1 ≤ (leadingUDTail r).insidePart.semilength :=
    (leadingUDTail_eq_zero_or_one_le_semilength_insidePart r).resolve_left htail_ne
  obtain ⟨htail_eq, _⟩ :=
    eq_elev_add_of_heightBounded_two htail_ne (heightBounded_two_leadingUDTail hmax)
  set m := leadingUDCount r
  set d := (leadingUDTail r).insidePart.semilength
  set s := (leadingUDTail r).outsidePart
  have hr_decomp : r = zigZag m + (elev d + s) := by rw [← htail_eq, zigZag_add_leadingUDTail]
  have htot_eq : elev k + r = (elev k + zigZag m) + (elev d + s) := by rw [hr_decomp, add_assoc]
  have hlist_eq : (elev k + r).toList = (elev k + zigZag m).toList ++ (elev d + s).toList := by
    rw [htot_eq]; rfl
  have hpref_len : (elev k + zigZag m).toList.length = 2 * k + 2 + 2 * m := by
    rw [toList_add_eq, List.length_append, length_toList_elev, length_toList_zigZag]
  rw [consecValleysAt_def]
  constructor
  · intro hc
    by_contra hgt
    have hval := hc (m + 1) (by omega)
    rw [isValleyAtHeight_def] at hval
    obtain ⟨hlt, hD, _, _⟩ := hval
    have hstepU : (elev k + r).toList[2 * k + 1 + 2 * (m + 1)] = U := by
      rw [List.getElem_of_eq hlist_eq (by omega), List.getElem_append_right (by omega)]
      have hsub : 2 * k + 1 + 2 * (m + 1) - (elev k + zigZag m).toList.length = 1 := by omega
      have h1bounds : 1 < (elev d + s).toList.length := by
        rw [toList_add_eq, List.length_append, length_toList_elev]; omega
      have hs1 := getElem_elev_add_left (k := d) (r := s) (i := 1) (by omega) h1bounds
      have h1ne : (1 : ℕ) ≠ 2 * d + 1 := by omega
      simp only [Nat.one_ne_zero, h1ne, ite_false, Nat.sub_self, Nat.zero_mod, ite_true] at hs1
      simpa [hsub] using hs1
    exact absurd (hstepU.symm.trans hD) (by decide)
  · intro hv j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (lt_of_lt_of_le hj hv)) with hj_lt | rfl
    · have hidx : 2 * k + 1 = (elev k).toList.length - 1 := by rw [length_toList_elev]; omega
      conv in 2 * k + 1 + 2 * j => rw [hidx]
      rw [hr_decomp]
      exact isValleyAtHeight_zero_after_nonempty (elev_ne_zero k) hj_lt
    · have hnil_left : (elev k + zigZag m).toList ≠ [] :=
        toList_ne_nil.mpr (elev_add_ne_zero k (zigZag m))
      have hlastD : (elev k + zigZag m).toList[2 * k + 1 + 2 * m] = D := by
        have hidx : 2 * k + 1 + 2 * m = (elev k + zigZag m).toList.length - 1 := by omega
        simp only [hidx, ← List.getLast_eq_getElem hnil_left]
        exact getLast_eq_D (elev k + zigZag m) hnil_left
      have htot_len : (elev k + r).toList.length =
          (2 * k + 2 + 2 * m) + (2 * d + 2 + s.toList.length) := by
        rw [hlist_eq, List.length_append, hpref_len, toList_add_eq, List.length_append,
          length_toList_elev]
      rw [isValleyAtHeight_def]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [List.getElem_of_eq hlist_eq (by omega), List.getElem_append_left (by omega)]
        exact hlastD
      · rw [List.getElem_of_eq hlist_eq (by omega), List.getElem_append_right (by omega)]
        have hsub : 2 * k + 1 + 2 * m + 1 - (elev k + zigZag m).toList.length = 0 := by omega
        have h0bounds : 0 < (elev d + s).toList.length := by
          rw [toList_add_eq, List.length_append, length_toList_elev]; omega
        have hs0 := getElem_elev_add_left (k := d) (r := s) (i := 0) (by omega) h0bounds
        simp only [ite_true] at hs0
        simpa [hsub] using hs0
      · rw [htot_eq]
        have hidx : 2 * k + 1 + 2 * m + 1 = (elev k + zigZag m).toList.length + 0 := by omega
        rw [hidx, height_length_add, height_zero]

end Papers.arxiv_2406_16394

end
