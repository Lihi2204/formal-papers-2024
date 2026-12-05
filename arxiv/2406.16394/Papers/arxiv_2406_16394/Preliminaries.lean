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
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Section 2: Preliminaries (`D_n^q`) and Generalized Fibonacci Enumeration

Formalization of Section 2 (*Preliminaries*, lines 73–110) and the transition remark at the start of
Section 3.1 (line 114) of Barcucci, Bernini, Bilotta, and Pinzani,
*Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers* (`arXiv:2406.16394v1`):

* **Peak–valley avoidance duality at height at most `2`** (line 81): reused from
  `PaperLib.DyckWord.forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one` in
  `PaperLib.Combinatorics.Enumerative.BoundedDyck.PeakValley` and re-expressed for `IsQBoundedDyck`
  in `isQBoundedDyck_iff_avoid_valleys`.
* **The family $\mathcal{D}_n^q$ and its prime-factor union decomposition** (lines 81–100):
  `IsQBoundedDyck`, `qBoundedDyckFinset` (defined on the canonical `DyckWord.semilengthFinset`),
  `qBoundedDyckFinset_eq_biUnion`, and `setOf_isQBoundedDyck_eq_iUnion`.
* **Enumeration by the $(q+1)$-generalized Fibonacci numbers** (lines 101–110):
  `card_qBoundedDyckFinset` connects `qBoundedDyckFinset` directly to `Nat.kBonacci (q + 1) (n + q)`
  with `q = 1` Fibonacci specialization `card_qBoundedDyckFinset_one` (`Nat.fib (n + 1)`).
* **Boundary valley property and sharpness** (line 114):
  `consecPeaksAt_one_followed_by_zero_valley`, `exists_qBoundedDyck_boundary`, and
  `not_isQBoundedDyck_elev_succ`.

## Main declarations

* `Papers.arxiv_2406_16394.IsQBoundedDyck`,
  `Papers.arxiv_2406_16394.isQBoundedDyck_iff_avoid_valleys`,
  `Papers.arxiv_2406_16394.isQBoundedDyck_elev_add_iff`
* `Papers.arxiv_2406_16394.qBoundedDyckFinset`,
  `Papers.arxiv_2406_16394.qBoundedDyckFinset_eq_biUnion`,
  `Papers.arxiv_2406_16394.setOf_isQBoundedDyck_eq_iUnion`
* `Papers.arxiv_2406_16394.card_qBoundedDyckFinset`,
  `Papers.arxiv_2406_16394.card_qBoundedDyckFinset_one`
* `Papers.arxiv_2406_16394.consecPeaksAt_one_followed_by_zero_valley`,
  `Papers.arxiv_2406_16394.exists_qBoundedDyck_boundary`,
  `Papers.arxiv_2406_16394.not_isQBoundedDyck_elev_succ`

## Source correspondence

- `BAR_BER_BIL_PIN_revised_GASCom_2024_EPTCS_.tex`:
  - Section 2 (`Preliminaries`, lines 73–110): $\mathcal{D}_n^q$, $1$-peak / $1$-valley avoidance
    equivalence, decomposition into $U(UD)^j D \cdot \mathcal{D}_{n-1-j}^q$, and enumeration by
    $f_n^{(q+1)}$.
  - Section 3.1 opening observation (line 114): any $q$ consecutive $1$-peaks in $\mathcal{D}_n^q$
    are followed by a $0$-valley (or terminate the path).

## Formalization Notes

None.
-/

public section

namespace Nat

/-- The `k`-step Fibonacci (`k`-bonacci) sequence: `0` for `n < k - 1`, `1` for `n = k - 1`,
and the sum of the previous `k` terms for `n ≥ k` (with `k = 0` identically `0`). -/
def kBonacci (k : ℕ) : ℕ → ℕ
  | n =>
    if _hk : k = 0 then 0
    else if n + 1 < k then 0
    else if n + 1 = k then 1
    else ∑ i ∈ (Finset.Ico (n - k) n).attach, kBonacci k i.1
termination_by n => n
decreasing_by
  exact (Finset.mem_Ico.mp i.2).2

/-- `Nat.kBonacci k n = 0` for `n + 1 < k`. -/
theorem kBonacci_eq_zero_of_lt {k n : ℕ} (h : n + 1 < k) : kBonacci k n = 0 := by
  rw [kBonacci]
  have hk : k ≠ 0 := by omega
  simp [hk, h]

/-- `Nat.kBonacci k (k - 1) = 1` for `1 ≤ k`. -/
theorem kBonacci_sub_one {k : ℕ} (hk : 1 ≤ k) : kBonacci k (k - 1) = 1 := by
  rw [kBonacci]
  have hk0 : k ≠ 0 := by omega
  have heq : k - 1 + 1 = k := by omega
  simp [hk0, heq]

/-- Recurrence `Nat.kBonacci k (n + k) = ∑ i ∈ Ico n (n + k), Nat.kBonacci k i` for `1 ≤ k`. -/
theorem kBonacci_add_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kBonacci k (n + k) = ∑ i ∈ Finset.Ico n (n + k), kBonacci k i := by
  rw [kBonacci]
  have hk0 : k ≠ 0 := by omega
  have hlt : ¬ (n + k + 1 < k) := by omega
  have hne : n + k + 1 ≠ k := by omega
  simp only [hk0, ↓reduceDIte, hlt, ↓reduceIte, hne]
  rw [Finset.sum_attach (Finset.Ico (n + k - k) (n + k)) (kBonacci k), Nat.add_sub_cancel]

/-- `Nat.kBonacci 2` coincides with the standard Fibonacci sequence `Nat.fib`. -/
theorem kBonacci_two_eq_fib (n : ℕ) : kBonacci 2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact kBonacci_eq_zero_of_lt (by omega)
    | 1 => exact kBonacci_sub_one (k := 2) (by omega)
    | m + 2 =>
      rw [kBonacci_add_eq_sum (k := 2) (by omega) m, Nat.fib_add_two]
      have hico : Finset.Ico m (m + 2) = {m, m + 1} := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hico, Finset.sum_pair (by omega), ih m (by omega), ih (m + 1) (by omega)]

end Nat

namespace Papers.arxiv_2406_16394

open PaperLib.DyckWord hiding HeightBounded IsValley IsPeakAtHeight IsValleyAtHeight ConsecPeaksAt
  ConsecValleysAt heightBounded_def heightBounded_add_iff isValley_def isPeakAtHeight_def
  isValleyAtHeight_def consecPeaksAt_def consecValleysAt_def
open DyckWord DyckStep

/-! ### Section 2: Predicate `IsQBoundedDyck` and $\mathcal{D}_n^q$ -/

/-- Predicate defining the class $\mathcal{D}^q$ of Dyck words of height at most `2` avoiding
`q + 1` consecutive `1`-peaks (Section 2, line 81). -/
def IsQBoundedDyck (q : ℕ) (p : DyckWord) : Prop :=
  p.HeightBounded 2 ∧ ∀ i : ℕ, ¬ p.ConsecPeaksAt 1 (q + 1) i

/-- Definitional expansion of `IsQBoundedDyck`. -/
theorem isQBoundedDyck_def (q : ℕ) (p : DyckWord) :
    IsQBoundedDyck q p ↔ p.HeightBounded 2 ∧ ∀ i : ℕ, ¬ p.ConsecPeaksAt 1 (q + 1) i := by
  rw [IsQBoundedDyck]

/-- Bounded-index characterization of `IsQBoundedDyck`. -/
theorem isQBoundedDyck_iff {q : ℕ} {p : DyckWord} :
    IsQBoundedDyck q p ↔
      p.HeightBounded 2 ∧ ∀ i < p.toList.length, ¬ p.ConsecPeaksAt 1 (q + 1) i := by
  rw [isQBoundedDyck_def]
  refine and_congr_right' ⟨fun h i _ ↦ h i, fun h i hc ↦ ?_⟩
  rw [consecPeaksAt_def] at hc
  have hp0 := hc 0 (Nat.succ_pos q)
  rw [isPeakAtHeight_def] at hp0
  obtain ⟨hlt, _⟩ := hp0
  exact h i (by omega) (by rw [consecPeaksAt_def]; exact hc)

/-- Decidability of `IsQBoundedDyck q`. -/
instance instDecidablePredIsQBoundedDyck (q : ℕ) : DecidablePred (IsQBoundedDyck q) := fun p ↦
  decidable_of_iff
    (p.HeightBounded 2 ∧ ∀ i < p.toList.length, ¬ p.ConsecPeaksAt 1 (q + 1) i)
    isQBoundedDyck_iff.symm

@[simp]
theorem isQBoundedDyck_zero (q : ℕ) : IsQBoundedDyck q 0 := by
  rw [isQBoundedDyck_def]
  refine ⟨heightBounded_zero_left 2, fun i hc ↦ ?_⟩
  rw [consecPeaksAt_def] at hc
  exact not_isPeakAtHeight_zero_word 1 i (hc 0 (Nat.succ_pos q))

/-- Every alternating word `zigZag m` belongs to $\mathcal{D}^q$. -/
theorem isQBoundedDyck_zigZag (q m : ℕ) : IsQBoundedDyck q (zigZag m) := by
  rw [isQBoundedDyck_def]
  refine ⟨(heightBounded_def 2 (zigZag m)).mpr fun i ↦
      Nat.le_trans ((heightBounded_def 1 (zigZag m)).mp (heightBounded_zigZag_one m) i) (by decide),
    fun i hc ↦ ?_⟩
  rw [consecPeaksAt_def] at hc
  exact not_isPeakAtHeight_one_zigZag m i (hc 0 (Nat.succ_pos q))

/-- For `1 ≤ q`, `IsQBoundedDyck q p` is equivalently characterized by having height at most `2` and
avoiding `q` consecutive `1`-valleys (Section 2, line 81). -/
theorem isQBoundedDyck_iff_avoid_valleys {q : ℕ} {p : DyckWord} (hq : 1 ≤ q) :
    IsQBoundedDyck q p ↔ p.HeightBounded 2 ∧ ∀ i : ℕ, ¬ p.ConsecValleysAt 1 q i := by
  rw [isQBoundedDyck_def]
  exact and_congr_right fun hmax ↦
    forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one hmax hq

/-- **Prime-head decomposition for `IsQBoundedDyck`**: `elev j + r` satisfies `IsQBoundedDyck q`
if and only if `j ≤ q` and `r` satisfies `IsQBoundedDyck q`. -/
theorem isQBoundedDyck_elev_add_iff {q j : ℕ} {r : DyckWord} :
    IsQBoundedDyck q (elev j + r) ↔ j ≤ q ∧ IsQBoundedDyck q r := by
  rw [isQBoundedDyck_def, isQBoundedDyck_def, heightBounded_add_iff]
  have helev2 : (elev j).HeightBounded 2 := heightBounded_two_elev j
  constructor
  · rintro ⟨⟨_, hr2⟩, hno⟩
    refine ⟨?_, hr2, fun i hrc ↦ ?_⟩
    · by_contra hj
      refine hno 1 ?_
      rw [consecPeaksAt_def]
      intro k hk
      exact isPeakAtHeight_one_elev_add_iff.mpr (Or.inl ⟨k, by omega, rfl⟩)
    · refine hno (2 * j + 2 + i) ?_
      rw [consecPeaksAt_def] at hrc ⊢
      intro k hk
      refine isPeakAtHeight_one_elev_add_iff.mpr (Or.inr ⟨by omega, ?_⟩)
      have hidx : 2 * j + 2 + i + 2 * k - (2 * j + 2) = i + 2 * k := by omega
      rw [hidx]
      exact hrc k hk
  · rintro ⟨hjq, hr2, hrno⟩
    refine ⟨⟨helev2, hr2⟩, fun i hc ↦ ?_⟩
    rw [consecPeaksAt_def] at hc
    rcases le_or_gt (2 * j + 2) i with hge | hlt
    · refine hrno (i - (2 * j + 2)) ?_
      rw [consecPeaksAt_def]
      intro k hk
      rcases isPeakAtHeight_one_elev_add_iff.mp (hc k hk) with ⟨m, hm, heq⟩ | ⟨_, hrp⟩
      · omega
      · have hidx : i + 2 * k - (2 * j + 2) = i - (2 * j + 2) + 2 * k := by omega
        rwa [← hidx]
    · have hp0 : (elev j + r).IsPeakAtHeight 1 i := by simpa using hc 0 (Nat.succ_pos q)
      rcases isPeakAtHeight_one_elev_add_iff.mp hp0 with ⟨m, hm, rfl⟩ | ⟨hge, _⟩
      · have hlast : j - m < q + 1 := by omega
        rcases isPeakAtHeight_one_elev_add_iff.mp (hc (j - m) hlast) with
          ⟨m', hm', heq⟩ | ⟨hge, _⟩ <;> omega
      · omega

/-- Every elevated prime factor `elev j` with `j ≤ q` satisfies `IsQBoundedDyck q`. -/
theorem isQBoundedDyck_elev_of_le {q j : ℕ} (hj : j ≤ q) :
    IsQBoundedDyck q (elev j) := by
  simpa using (isQBoundedDyck_elev_add_iff (q := q) (j := j) (r := 0)).mpr
    ⟨hj, isQBoundedDyck_zero q⟩

/-- Structural characterization of `IsQBoundedDyck q` on a nonempty Dyck word `p` via
`p.insidePart` and `p.outsidePart`. -/
theorem isQBoundedDyck_iff_inside_outside {q : ℕ} {p : DyckWord} (hp : p ≠ 0) :
    IsQBoundedDyck q p ↔
      p.insidePart.HeightBounded 1 ∧ p.insidePart.semilength ≤ q ∧
        IsQBoundedDyck q p.outsidePart := by
  constructor
  · intro hpq
    have h2 : p.HeightBounded 2 := (isQBoundedDyck_def q p).mp hpq |>.1
    have hin : p.insidePart.HeightBounded 1 :=
      ((heightBounded_two_iff_inside_outside hp).mp h2).1
    obtain ⟨heq, _⟩ := eq_elev_add_of_heightBounded_two hp h2
    rw [heq, isQBoundedDyck_elev_add_iff] at hpq
    exact ⟨hin, hpq.1, hpq.2⟩
  · rintro ⟨hin, hle, hout⟩
    have heq : p = elev p.insidePart.semilength + p.outsidePart := by
      rw [elev_def, ← eq_zigZag_of_heightBounded_one hin, nest_insidePart_add_outsidePart hp]
    rw [heq, isQBoundedDyck_elev_add_iff]
    exact ⟨hle, hout⟩

/-- The finite set $\mathcal{D}_n^q$ of Dyck paths of semilength `n` and height at most `2`
avoiding `q + 1` consecutive `1`-peaks (Section 2, line 81). -/
def qBoundedDyckFinset (q n : ℕ) : Finset DyckWord :=
  {p ∈ semilengthFinset n | IsQBoundedDyck q p}

/-- Definitional expansion of `qBoundedDyckFinset`. -/
theorem qBoundedDyckFinset_def (q n : ℕ) :
    qBoundedDyckFinset q n = {p ∈ semilengthFinset n | IsQBoundedDyck q p} := by
  rw [qBoundedDyckFinset]

@[simp]
theorem mem_qBoundedDyckFinset {q n : ℕ} {p : DyckWord} :
    p ∈ qBoundedDyckFinset q n ↔ p.semilength = n ∧ IsQBoundedDyck q p := by
  rw [qBoundedDyckFinset_def, Finset.mem_filter, mem_semilengthFinset]

@[simp]
theorem qBoundedDyckFinset_zero (q : ℕ) : qBoundedDyckFinset q 0 = {0} := by
  ext p
  simp only [mem_qBoundedDyckFinset, Finset.mem_singleton, semilength_eq_zero_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isQBoundedDyck_zero q⟩⟩

/-- **Section 2 recursive decomposition of $\mathcal{D}_n^q$** (lines 96–99): for `1 ≤ n`,
$\mathcal{D}_n^q = \bigcup_{j=0}^{\min(q, n-1)} U(UD)^j D \cdot \mathcal{D}_{n-1-j}^q$. -/
theorem qBoundedDyckFinset_eq_biUnion {q n : ℕ} (hn : 1 ≤ n) :
    qBoundedDyckFinset q n =
      (Finset.Iic (min q (n - 1))).biUnion fun j ↦
        (qBoundedDyckFinset q (n - 1 - j)).image fun r ↦ elev j + r := by
  ext p
  simp only [mem_qBoundedDyckFinset, Finset.mem_biUnion, Finset.mem_Iic, le_min_iff,
    Finset.mem_image]
  constructor
  · rintro ⟨hsemi, hpq⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [semilength_zero] at hsemi
      omega
    have h2 : p.HeightBounded 2 := (isQBoundedDyck_def q p).mp hpq |>.1
    obtain ⟨heq, _⟩ := eq_elev_add_of_heightBounded_two hp0 h2
    obtain ⟨_, hle, hout⟩ := (isQBoundedDyck_iff_inside_outside hp0).mp hpq
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp0
    refine ⟨p.insidePart.semilength, ⟨hle, by omega⟩, p.outsidePart, ⟨by omega, hout⟩, heq.symm⟩
  · rintro ⟨j, ⟨hjq, hjn⟩, r, ⟨hrsemi, hrq⟩, rfl⟩
    rw [semilength_add, semilength_elev, isQBoundedDyck_elev_add_iff]
    exact ⟨by omega, hjq, hrq⟩

/-- Set-level form of the Section 2 recursive decomposition (lines 96–99):
$\mathcal{D}_n^q = \bigcup_{j \le q} U(UD)^j D \cdot \mathcal{D}_{n-1-j}^q$ for `1 ≤ n`. -/
theorem setOf_isQBoundedDyck_eq_iUnion {q n : ℕ} (hn : 1 ≤ n) :
    {p : DyckWord | p.semilength = n ∧ IsQBoundedDyck q p} =
      ⋃ j ≤ q,
        (fun r ↦ elev j + r) ''
          {r : DyckWord | r.semilength + 1 + j = n ∧ IsQBoundedDyck q r} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨hsemi, hpq⟩
    have hp0 : p ≠ 0 := by
      rintro rfl
      rw [semilength_zero] at hsemi
      omega
    have h2 : p.HeightBounded 2 := (isQBoundedDyck_def q p).mp hpq |>.1
    obtain ⟨heq, _⟩ := eq_elev_add_of_heightBounded_two hp0 h2
    obtain ⟨_, hle, hout⟩ := (isQBoundedDyck_iff_inside_outside hp0).mp hpq
    have hsum := semilength_insidePart_add_semilength_outsidePart_add_one hp0
    exact ⟨p.insidePart.semilength, hle, p.outsidePart, ⟨by omega, hout⟩, heq.symm⟩
  · rintro ⟨j, hjq, r, ⟨hrsemi, hrq⟩, rfl⟩
    rw [semilength_add, semilength_elev, isQBoundedDyck_elev_add_iff]
    exact ⟨by omega, hjq, hrq⟩

/-! ### Section 2: Generalized Fibonacci recurrence on `Nat.kBonacci` and cardinality -/

/-- Shifted `Nat.kBonacci` base value: $f_0^{(q+1)} = F_q^{(q+1)} = 1$ (Section 2, line 105). -/
@[simp]
theorem kBonacci_shift_zero (q : ℕ) : Nat.kBonacci (q + 1) q = 1 := by
  simpa using Nat.kBonacci_sub_one (k := q + 1) (by omega)

/-- Shifted `Nat.kBonacci` recurrence over `Finset.Iic (min q (n - 1))` for `1 ≤ n`. -/
theorem kBonacci_shift_eq_sum_Iic {q n : ℕ} (hn : 1 ≤ n) :
    Nat.kBonacci (q + 1) (n + q) =
      ∑ j ∈ Finset.Iic (min q (n - 1)), Nat.kBonacci (q + 1) (n - 1 - j + q) := by
  have hshift : n + q = (n - 1) + (q + 1) := by omega
  rw [hshift, Nat.kBonacci_add_eq_sum (by omega) (n - 1)]
  have hsplit : Finset.Ico (n - 1) (n - 1 + (q + 1)) =
      Finset.Ico (n - 1) (max q (n - 1)) ∪ Finset.Ico (max q (n - 1)) (n - 1 + (q + 1)) := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint
      (Finset.Ico (n - 1) (max q (n - 1)))
      (Finset.Ico (max q (n - 1)) (n - 1 + (q + 1))) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hzero :
      ∑ m ∈ Finset.Ico (n - 1) (max q (n - 1)), Nat.kBonacci (q + 1) m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    exact Nat.kBonacci_eq_zero_of_lt (by omega)
  rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  refine (Finset.sum_bij (fun j _ ↦ n - 1 - j + q) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Iic, le_min_iff] at hj
    rw [Finset.mem_Ico]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [Finset.mem_Iic, le_min_iff] at hj₁ hj₂
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    refine ⟨n - 1 + q - m, ?_, by omega⟩
    rw [Finset.mem_Iic, le_min_iff]
    omega
  · intro j _
    rfl

/-- Displayed Section 2 recurrence (lines 103–108): for `1 ≤ n`,
`f_n^{(q+1)} = ∑ i ∈ Icc 1 (q + 1), if i ≤ n then f_{n - i}^{(q+1)} else 0`, matching
`Nat.kBonacci (q + 1) (n + q)`. -/
theorem kBonacci_shift_eq_sum_Icc {q n : ℕ} (hn : 1 ≤ n) :
    Nat.kBonacci (q + 1) (n + q) =
      ∑ i ∈ Finset.Icc 1 (q + 1),
        if i ≤ n then Nat.kBonacci (q + 1) (n - i + q) else 0 := by
  rw [kBonacci_shift_eq_sum_Iic hn, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Iic, le_min_iff] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi
    refine ⟨i - 1, ?_, by omega⟩
    rw [Finset.mem_Iic, le_min_iff]
    omega
  · intro j hj
    rw [Finset.mem_Iic, le_min_iff] at hj
    have hidx : n - 1 - j = n - (j + 1) := by omega
    rw [hidx]

/-- **Enumeration of $\mathcal{D}_n^q$ by the $(q+1)$-generalized Fibonacci numbers**
(Section 2, lines 101–109): $|\mathcal{D}_n^q| = f_n^{(q+1)} = \mathrm{Nat.kBonacci}\,(q+1)\,(n+q)$
for all `q, n : ℕ`. -/
theorem card_qBoundedDyckFinset (q n : ℕ) :
    (qBoundedDyckFinset q n).card = Nat.kBonacci (q + 1) (n + q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := by omega
      rw [qBoundedDyckFinset_eq_biUnion hn1, Finset.card_biUnion]
      · have hcard :
            (∑ j ∈ Finset.Iic (min q (n - 1)),
              ((qBoundedDyckFinset q (n - 1 - j)).image fun r ↦ elev j + r).card) =
            ∑ j ∈ Finset.Iic (min q (n - 1)), Nat.kBonacci (q + 1) (n - 1 - j + q) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.card_image_of_injective _ (add_right_injective (elev j))]
          exact ih (n - 1 - j) (by omega)
        rw [hcard, kBonacci_shift_eq_sum_Iic hn1]
      · intro j₁ _ j₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨r₂, _, heq⟩
        exact hne (elev_add_eq_elev_add_iff.mp heq.symm).1

/-- Classical Fibonacci specialization at `q = 1` (Section 2, line 110):
$|\mathcal{D}_n^1| = F_{n+1}$. -/
theorem card_qBoundedDyckFinset_one (n : ℕ) :
    (qBoundedDyckFinset 1 n).card = Nat.fib (n + 1) := by
  rw [card_qBoundedDyckFinset, Nat.kBonacci_two_eq_fib]

/-- Opening Section 3.1 property (line 114): if `P ∈ \mathcal{D}_n^q` (`1 ≤ q`) contains `q`
consecutive `1`-peaks starting at step index `i`, then either those `q` peaks terminate `P`
(`i + 2 * q + 1 = P.toList.length`) or they are immediately followed by a `0`-valley at
`i + 2 * q`. -/
theorem consecPeaksAt_one_followed_by_zero_valley {q : ℕ} (hq : 1 ≤ q) {p : DyckWord}
    (hp : IsQBoundedDyck q p) {i : ℕ} (hc : p.ConsecPeaksAt 1 q i) :
    i + 2 * q + 1 = p.toList.length ∨ p.IsValleyAtHeight 0 (i + 2 * q) := by
  rw [isQBoundedDyck_def] at hp
  exact isValleyAtHeight_zero_or_end_of_consecPeaksAt_one hp.1 hq hp.2 hc

/-! ### Non-vacuity and sharpness witnesses for $\mathcal{D}_n^q$ -/

/-- Boundary membership witness: `elev q ∈ qBoundedDyckFinset q (q + 1)` for every `q : ℕ`. -/
theorem exists_qBoundedDyck_boundary (q : ℕ) :
    ∃ p : DyckWord, p ∈ qBoundedDyckFinset q (q + 1) ∧ p.ConsecPeaksAt 1 q 1 := by
  refine ⟨elev q, mem_qBoundedDyckFinset.mpr ⟨semilength_elev q, isQBoundedDyck_elev_of_le le_rfl⟩,
    ?_⟩
  rw [consecPeaksAt_def]
  intro j hj
  have := isPeakAtHeight_one_elev_add_iff (k := q) (r := 0) (i := 1 + 2 * j)
  rw [add_zero] at this
  exact this.mpr (Or.inl ⟨j, hj, rfl⟩)

/-- Sharpness of `elev` membership in $\mathcal{D}^q$: `elev (q + 1)` fails `IsQBoundedDyck q`. -/
theorem not_isQBoundedDyck_elev_succ (q : ℕ) :
    ¬ IsQBoundedDyck q (elev (q + 1)) := by
  intro h
  have hle : q + 1 ≤ q := by
    have h' := h
    rw [← add_zero (elev (q + 1)), isQBoundedDyck_elev_add_iff] at h'
    exact h'.1
  omega

end Papers.arxiv_2406_16394

end
