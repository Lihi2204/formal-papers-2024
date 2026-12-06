module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121v2, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Minimal Excludant Statistics for Overpartitions

Combinatorial formalization of Section 1 definitions, restricted classes, arithmetic mex sums,
and overpartition example evaluations from Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma,
*"On new minimal excludants of overpartitions related to some $q$-series of Ramanujan"*
(`arXiv:2409.06121v2`), working directly on canonical `Nat.Partition.IsOverpartition`,
`Nat.Partition.overpartitions`, `Nat.Partition.IsOddOverpartition`, and
`Nat.Partition.oddOverpartitions`:

1. Four minimal excludant statistics: `omex`, `omoex`, `tildeOmex`, and `tildeOmoex` (together
   with the part ordering `overpartitionPartLt` and part-occurrence predicate
   `occursInOverpartition`).
2. Restricted overpartition sets and counts: `restrictedOmexCount` (`\overline{m}(n)`),
   `restrictedOmoexCount` (`\overline{m}_o(n)`), `restrictedTildeOmexCount` (`\widetilde{m}(n)`),
   and `restrictedTildeOmoexCount` (`\widetilde{m}_o(n)`).
3. Arithmetic mex sum functions: both the unrestricted Section 1.2 sums `sigmaOmex`, `sigmaOmoex`
   and the restricted / half-shifted sums `sigmaRestrictedOmex`, `sigmaRestrictedOmoex`,
   `sigmaRestrictedHalfOmoex` governing the Section 3.4--3.5 $q$-series.
4. Benchmark Section 1 example evaluations `\pi_1`--`\pi_8`.

## Main declarations

- Statistics & order: `omex`, `omoex`, `overpartitionPartLt`, `occursInOverpartition`,
  `tildeOmex`, `tildeOmoex`.
- Restricted counts: `IsRestrictedOmex`, `restrictedOmex`, `restrictedOmexCount`,
  `IsRestrictedOmoex`, `restrictedOmoex`, `restrictedOmoexCount`, `IsRestrictedTildeOmex`,
  `restrictedTildeOmex`, `restrictedTildeOmexCount`, `IsRestrictedTildeOmoex`,
  `restrictedTildeOmoex`, `restrictedTildeOmoexCount`.
- Arithmetic mex sums: `sigmaOmex`, `sigmaOmoex`, `sigmaRestrictedOmex`, `sigmaRestrictedOmoex`,
  `sigmaRestrictedHalfOmoex`.
- Section 1 examples: `omex_pi1`, `omex_pi2`, `omoex_pi3`, `omoex_pi4`, `tildeOmex_pi5`,
  `tildeOmex_pi6`, `tildeOmoex_pi7`, `tildeOmoex_pi8`.

## Source correspondence

- Definition 1.1: `omex`, `omex_eq_iff`, `omex_pi1`, `omex_pi2`, `restrictedOmexCount`.
- Definition 1.3: `omoex`, `omoex_eq_iff`, `omoex_pi3`, `omoex_pi4`, `restrictedOmoexCount`.
- Definition 1.5: `overpartitionPartLt`, `occursInOverpartition`, `tildeOmex`,
  `tildeOmex_eq_iff`, `tildeOmex_pi5`, `tildeOmex_pi6`, `restrictedTildeOmexCount`.
- Definition 1.7: `tildeOmoex`, `tildeOmoex_eq_iff`, `tildeOmoex_pi7`, `tildeOmoex_pi8`,
  `restrictedTildeOmoexCount`.
- Section 1.2 (`\sigma\mathrm{omex}`, `\sigma\mathrm{omoex}`): `sigmaOmex`, `sigmaOmoex`,
  `sigmaRestrictedOmex`, `sigmaRestrictedOmoex`, `sigmaRestrictedHalfOmoex`.

## Formalization Notes

- In Example 1.4 (`\pi_3 = \overline{7} + \overline{7} + 3 + 1`, `arXiv:2409.06121v2`), the part
  `7` is overlined twice, whereas by definition only the first occurrence of a part size may be
  overlined; `omoex_pi3` evaluates the single-overlined overpartition `\overline{7} + 7 + 3 + 1`
  (`p = [7, 7, 3, 1]`, `S = {7}`).
- Section 1.2 defines `\sigma\mathrm{omex}(n)` and `\sigma\mathrm{omoex}(n)` over all
  overpartitions (resp. odd overpartitions) of `n`, whereas Sections 3.4--3.5 expand
  `sigmaRestrictedOmex` and `sigmaRestrictedHalfOmoex`.
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition

/-! ### Private Witness Helpers -/

private theorem exists_notMem_parts {n : ℕ} (p : Nat.Partition n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ p.parts :=
  ⟨n + 1, Nat.succ_pos n, fun h ↦ by have := le_of_mem_parts h; omega⟩

private theorem exists_odd_notMem_parts {n : ℕ} (p : Nat.Partition n) :
    ∃ m : ℕ, Odd m ∧ m ∉ p.parts :=
  ⟨2 * n + 1, ⟨n, rfl⟩, fun h ↦ by have := le_of_mem_parts h; omega⟩

private theorem exists_notMem_finset (S : Finset ℕ) : ∃ m : ℕ, 1 ≤ m ∧ m ∉ S :=
  ⟨(S.sup id) + 1, Nat.succ_pos _, fun h ↦ by
    have hle : (S.sup id) + 1 ≤ S.sup id := Finset.le_sup (f := id) h
    omega⟩

private theorem exists_odd_notMem_finset (S : Finset ℕ) : ∃ m : ℕ, Odd m ∧ m ∉ S :=
  ⟨2 * (S.sup id) + 1, ⟨S.sup id, rfl⟩, fun h ↦ by
    have hle : 2 * (S.sup id) + 1 ≤ S.sup id := Finset.le_sup (f := id) h
    omega⟩

/-! ### Four Overpartition Minimal Excludant Statistics -/

section Definitions

/-- Smallest positive integer not occurring as a part (overlined or non-overlined) of `x`. -/
def omex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ :=
  Nat.find (exists_notMem_parts x.1)

/-- `omex x` is always at least `1`. -/
theorem omex_pos {n : ℕ} (x : Nat.Partition n × Finset ℕ) : 1 ≤ omex x :=
  (Nat.find_spec (exists_notMem_parts x.1)).1

/-- `omex x` does not occur as a part of `x.1`. -/
theorem notMem_omex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : omex x ∉ x.1.parts :=
  (Nat.find_spec (exists_notMem_parts x.1)).2

/-- Every positive integer strictly smaller than `omex x` occurs in `x.1.parts`. -/
theorem mem_of_lt_omex {n : ℕ} {x : Nat.Partition n × Finset ℕ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j < omex x) : j ∈ x.1.parts := by
  by_contra hnot
  exact Nat.find_min (exists_notMem_parts x.1) hjm ⟨hj1, hnot⟩

/-- `omex x ≤ n + 1` for every `x : Nat.Partition n × Finset ℕ`. -/
theorem omex_le_succ {n : ℕ} (x : Nat.Partition n × Finset ℕ) : omex x ≤ n + 1 :=
  Nat.find_min' (exists_notMem_parts x.1)
    ⟨Nat.succ_pos n, fun h ↦ by have := le_of_mem_parts h; omega⟩

/-- Characterization of `omex x = m`. -/
theorem omex_eq_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    omex x = m ↔ 1 ≤ m ∧ m ∉ x.1.parts ∧ ∀ j, 1 ≤ j → j < m → j ∈ x.1.parts := by
  constructor
  · rintro rfl
    exact ⟨omex_pos x, notMem_omex x, fun j hj1 hjm ↦ mem_of_lt_omex hj1 hjm⟩
  · rintro ⟨hm1, hnot, hmem⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_notMem_parts x.1) ⟨hm1, hnot⟩
    · by_contra! hlt
      exact notMem_omex x (hmem _ (omex_pos x) hlt)

/-- Smallest positive odd integer not occurring as a part (overlined or non-overlined) of `x`. -/
def omoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ :=
  Nat.find (exists_odd_notMem_parts x.1)

/-- `omoex x` is always odd. -/
theorem odd_omoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Odd (omoex x) :=
  (Nat.find_spec (exists_odd_notMem_parts x.1)).1

/-- `omoex x` is always at least `1`. -/
theorem omoex_pos {n : ℕ} (x : Nat.Partition n × Finset ℕ) : 1 ≤ omoex x :=
  (odd_omoex x).pos

/-- `omoex x` does not occur as a part of `x.1`. -/
theorem notMem_omoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : omoex x ∉ x.1.parts :=
  (Nat.find_spec (exists_odd_notMem_parts x.1)).2

/-- Every odd integer strictly smaller than `omoex x` occurs in `x.1.parts`. -/
theorem mem_of_odd_lt_omoex {n : ℕ} {x : Nat.Partition n × Finset ℕ} {j : ℕ}
    (hj : Odd j) (hjm : j < omoex x) : j ∈ x.1.parts := by
  by_contra hnot
  exact Nat.find_min (exists_odd_notMem_parts x.1) hjm ⟨hj, hnot⟩

/-- `omoex x ≤ 2 * n + 1` for every `x : Nat.Partition n × Finset ℕ`. -/
theorem omoex_le_two_mul_succ {n : ℕ} (x : Nat.Partition n × Finset ℕ) : omoex x ≤ 2 * n + 1 :=
  Nat.find_min' (exists_odd_notMem_parts x.1)
    ⟨⟨n, rfl⟩, fun h ↦ by have := le_of_mem_parts h; omega⟩

/-- Characterization of `omoex x = m`. -/
theorem omoex_eq_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    omoex x = m ↔ Odd m ∧ m ∉ x.1.parts ∧ ∀ j, Odd j → j < m → j ∈ x.1.parts := by
  constructor
  · rintro rfl
    exact ⟨odd_omoex x, notMem_omoex x, fun j hj hjm ↦ mem_of_odd_lt_omoex hj hjm⟩
  · rintro ⟨hm, hnot, hmem⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_odd_notMem_parts x.1) ⟨hm, hnot⟩
    · by_contra! hlt
      exact notMem_omoex x (hmem _ (odd_omoex x) hlt)

/-- Ordering `1 < \overline{1} < 2 < \overline{2} < \cdots` on parts `(m, overlined)` (`false` for
non-overlined `m`, `true` for overlined `\overline{m}`). -/
@[expose] def overpartitionPartLt (a b : ℕ × Bool) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true)

theorem overpartitionPartLt_def (a b : ℕ × Bool) :
    overpartitionPartLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) := Iff.rfl

@[simp, grind =]
theorem overpartitionPartLt_iff {a b : ℕ × Bool} :
    overpartitionPartLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true) := Iff.rfl

/-- Decidability of `overpartitionPartLt`. -/
instance instDecidableOverpartitionPartLt (a b : ℕ × Bool) :
    Decidable (overpartitionPartLt a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = false ∧ b.2 = true)))

/-- Occurrence of a tagged part `(m, b)` in an overpartition `x = (p, S)`: an overlined part
`\overline{m}` (`b = true`) occurs iff `m ∈ S`, while a non-overlined part `m` (`b = false`)
occurs iff `m ∈ p.parts - S.val`. -/
@[expose] def occursInOverpartition {n : ℕ} (x : Nat.Partition n × Finset ℕ) (a : ℕ × Bool) :
    Prop :=
  if a.2 then a.1 ∈ x.2 else a.1 ∈ x.1.parts - x.2.val

theorem occursInOverpartition_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) (a : ℕ × Bool) :
    occursInOverpartition x a ↔ if a.2 then a.1 ∈ x.2 else a.1 ∈ x.1.parts - x.2.val := Iff.rfl

@[simp, grind =]
theorem occursInOverpartition_true_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    occursInOverpartition x (m, true) ↔ m ∈ x.2 := by
  simp [occursInOverpartition_def]

@[simp, grind =]
theorem occursInOverpartition_false_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    occursInOverpartition x (m, false) ↔ m ∈ x.1.parts - x.2.val := by
  simp [occursInOverpartition_def]

/-- Multiplicity criterion for non-overlined occurrence of `m` in an overpartition `(p, S)`:
if `m ∈ S`, `m` occurs non-overlined iff `2 ≤ p.parts.count m`; if `m ∉ S`, iff `m ∈ p.parts`. -/
theorem occursInOverpartition_false_iff_counts {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : IsOverpartition x.1 x.2) (m : ℕ) :
    occursInOverpartition x (m, false) ↔
      (m ∈ x.2 → 2 ≤ x.1.parts.count m) ∧ (m ∉ x.2 → m ∈ x.1.parts) := by
  rw [occursInOverpartition_false_iff, ← Multiset.count_pos, Multiset.count_sub]
  simp only [Multiset.count_eq_of_nodup x.2.nodup, Finset.mem_val]
  by_cases hm : m ∈ x.2
  · have hpos : 1 ≤ x.1.parts.count m :=
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp (hx hm))
    simp [hm]; omega
  · simp [hm, Multiset.count_pos]

/-- Decidability of `occursInOverpartition`. -/
instance instDecidableOccursInOverpartition {n : ℕ} (x : Nat.Partition n × Finset ℕ)
    (a : ℕ × Bool) : Decidable (occursInOverpartition x a) :=
  inferInstanceAs (Decidable (if a.2 then a.1 ∈ x.2 else a.1 ∈ x.1.parts - x.2.val))

/-- Smallest positive integer `m` whose overlined counterpart `\overline{m}` does not occur in
`x` (`m ∉ x.2`), returning the underlying integer `m` representing `\overline{m}`. -/
def tildeOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ :=
  Nat.find (exists_notMem_finset x.2)

/-- `tildeOmex x` is always at least `1`. -/
theorem tildeOmex_pos {n : ℕ} (x : Nat.Partition n × Finset ℕ) : 1 ≤ tildeOmex x :=
  (Nat.find_spec (exists_notMem_finset x.2)).1

/-- `tildeOmex x` does not belong to `x.2`. -/
theorem notMem_tildeOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : tildeOmex x ∉ x.2 :=
  (Nat.find_spec (exists_notMem_finset x.2)).2

/-- Every positive integer strictly smaller than `tildeOmex x` belongs to `x.2`. -/
theorem mem_of_lt_tildeOmex {n : ℕ} {x : Nat.Partition n × Finset ℕ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j < tildeOmex x) : j ∈ x.2 := by
  by_contra hnot
  exact Nat.find_min (exists_notMem_finset x.2) hjm ⟨hj1, hnot⟩

/-- `tildeOmex x ≤ n + 1` whenever `IsOverpartition x.1 x.2`. -/
theorem tildeOmex_le_succ {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : IsOverpartition x.1 x.2) : tildeOmex x ≤ n + 1 :=
  Nat.find_min' (exists_notMem_finset x.2)
    ⟨Nat.succ_pos n, fun h ↦ by
      have := le_of_mem_parts (Multiset.mem_toFinset.mp (hx h)); omega⟩

/-- Characterization of `tildeOmex x = m`. -/
theorem tildeOmex_eq_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    tildeOmex x = m ↔ 1 ≤ m ∧ m ∉ x.2 ∧ ∀ j, 1 ≤ j → j < m → j ∈ x.2 := by
  constructor
  · rintro rfl
    exact ⟨tildeOmex_pos x, notMem_tildeOmex x, fun j hj1 hjm ↦ mem_of_lt_tildeOmex hj1 hjm⟩
  · rintro ⟨hm1, hnot, hmem⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_notMem_finset x.2) ⟨hm1, hnot⟩
    · by_contra! hlt
      exact notMem_tildeOmex x (hmem _ (tildeOmex_pos x) hlt)

/-- Smallest positive odd integer `m` whose overlined counterpart `\overline{m}` does not occur in
`x` (`m ∉ x.2`), returning the underlying odd integer `m` representing `\overline{m}`. -/
def tildeOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : ℕ :=
  Nat.find (exists_odd_notMem_finset x.2)

/-- `tildeOmoex x` is always odd. -/
theorem odd_tildeOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Odd (tildeOmoex x) :=
  (Nat.find_spec (exists_odd_notMem_finset x.2)).1

/-- `tildeOmoex x` is always at least `1`. -/
theorem tildeOmoex_pos {n : ℕ} (x : Nat.Partition n × Finset ℕ) : 1 ≤ tildeOmoex x :=
  (odd_tildeOmoex x).pos

/-- `tildeOmoex x` does not belong to `x.2`. -/
theorem notMem_tildeOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : tildeOmoex x ∉ x.2 :=
  (Nat.find_spec (exists_odd_notMem_finset x.2)).2

/-- Every odd integer strictly smaller than `tildeOmoex x` belongs to `x.2`. -/
theorem mem_of_odd_lt_tildeOmoex {n : ℕ} {x : Nat.Partition n × Finset ℕ} {j : ℕ}
    (hj : Odd j) (hjm : j < tildeOmoex x) : j ∈ x.2 := by
  by_contra hnot
  exact Nat.find_min (exists_odd_notMem_finset x.2) hjm ⟨hj, hnot⟩

/-- `tildeOmoex x ≤ 2 * n + 1` whenever `IsOverpartition x.1 x.2`. -/
theorem tildeOmoex_le_two_mul_succ {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hx : IsOverpartition x.1 x.2) : tildeOmoex x ≤ 2 * n + 1 :=
  Nat.find_min' (exists_odd_notMem_finset x.2)
    ⟨⟨n, rfl⟩, fun h ↦ by
      have := le_of_mem_parts (Multiset.mem_toFinset.mp (hx h)); omega⟩

/-- Characterization of `tildeOmoex x = m`. -/
theorem tildeOmoex_eq_iff {n : ℕ} (x : Nat.Partition n × Finset ℕ) (m : ℕ) :
    tildeOmoex x = m ↔ Odd m ∧ m ∉ x.2 ∧ ∀ j, Odd j → j < m → j ∈ x.2 := by
  constructor
  · rintro rfl
    exact ⟨odd_tildeOmoex x, notMem_tildeOmoex x, fun j hj hjm ↦ mem_of_odd_lt_tildeOmoex hj hjm⟩
  · rintro ⟨hm, hnot, hmem⟩
    apply le_antisymm
    · exact Nat.find_min' (exists_odd_notMem_finset x.2) ⟨hm, hnot⟩
    · by_contra! hlt
      exact notMem_tildeOmoex x (hmem _ (odd_tildeOmoex x) hlt)

end Definitions

/-! ### Restricted Overpartition Classes and Arithmetic Sums -/

section RestrictedClasses

/-- An overpartition `x` satisfies `IsRestrictedOmex` if no positive integer smaller than `omex x`
is overlined (`j ∉ x.2`). -/
@[expose] def IsRestrictedOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  IsOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omex x → j ∉ x.2

theorem isRestrictedOmex_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsRestrictedOmex x ↔ IsOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omex x → j ∉ x.2 := Iff.rfl

@[simp, grind =]
theorem isRestrictedOmex_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedOmex x ↔ IsOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omex x → j ∉ x.2 := Iff.rfl

/-- Decidability of `IsRestrictedOmex`. -/
instance instDecidableIsRestrictedOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    Decidable (IsRestrictedOmex x) :=
  decidable_of_iff (IsOverpartition x.1 x.2 ∧ ∀ j < omex x, 1 ≤ j → j ∉ x.2) <| by
    simp only [isRestrictedOmex_iff]
    exact and_congr_right fun _ ↦ ⟨fun h j hj1 hjm ↦ h j hjm hj1, fun h j hjm hj1 ↦ h j hj1 hjm⟩

/-- The finite set of overpartitions of `n` counted by `\overline{m}(n)`. -/
@[expose] def restrictedOmex (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter IsRestrictedOmex

theorem restrictedOmex_def (n : ℕ) :
    restrictedOmex n = (overpartitions n).filter IsRestrictedOmex := rfl

@[simp, grind =]
theorem mem_restrictedOmex {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedOmex n ↔ IsRestrictedOmex x := by
  simp [restrictedOmex_def, isRestrictedOmex_iff]

/-- The counting function `\overline{m}(n)` of restricted overpartitions for `omex`. -/
@[expose] def restrictedOmexCount (n : ℕ) : ℕ := (restrictedOmex n).card

theorem restrictedOmexCount_def (n : ℕ) : restrictedOmexCount n = (restrictedOmex n).card := rfl

/-- `restrictedOmexCount n ≤ overpartitionCount n`. -/
theorem restrictedOmexCount_le_overpartitionCount (n : ℕ) :
    restrictedOmexCount n ≤ overpartitionCount n := by
  rw [restrictedOmexCount_def, overpartitionCount_def, restrictedOmex_def]
  exact Finset.card_filter_le _ _

/-- An odd overpartition `x` satisfies `IsRestrictedOmoex` if no positive integer smaller than
`omoex x` is overlined (`j ∉ x.2`). -/
@[expose] def IsRestrictedOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  IsOddOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omoex x → j ∉ x.2

theorem isRestrictedOmoex_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsRestrictedOmoex x ↔ IsOddOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omoex x → j ∉ x.2 :=
  Iff.rfl

@[simp, grind =]
theorem isRestrictedOmoex_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedOmoex x ↔ IsOddOverpartition x.1 x.2 ∧ ∀ j, 1 ≤ j → j < omoex x → j ∉ x.2 :=
  Iff.rfl

/-- Decidability of `IsRestrictedOmoex`. -/
instance instDecidableIsRestrictedOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    Decidable (IsRestrictedOmoex x) :=
  decidable_of_iff (IsOddOverpartition x.1 x.2 ∧ ∀ j < omoex x, 1 ≤ j → j ∉ x.2) <| by
    simp only [isRestrictedOmoex_iff]
    exact and_congr_right fun _ ↦ ⟨fun h j hj1 hjm ↦ h j hjm hj1, fun h j hjm hj1 ↦ h j hj1 hjm⟩

/-- The finite set of odd overpartitions of `n` counted by `\overline{m}_o(n)`. -/
@[expose] def restrictedOmoex (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (oddOverpartitions n).filter IsRestrictedOmoex

theorem restrictedOmoex_def (n : ℕ) :
    restrictedOmoex n = (oddOverpartitions n).filter IsRestrictedOmoex := rfl

@[simp, grind =]
theorem mem_restrictedOmoex {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedOmoex n ↔ IsRestrictedOmoex x := by
  simp [restrictedOmoex_def, isRestrictedOmoex_iff]

/-- The counting function `\overline{m}_o(n)` of restricted odd overpartitions for `omoex`. -/
@[expose] def restrictedOmoexCount (n : ℕ) : ℕ := (restrictedOmoex n).card

theorem restrictedOmoexCount_def (n : ℕ) : restrictedOmoexCount n = (restrictedOmoex n).card := rfl

/-- `restrictedOmoexCount n ≤ oddOverpartitionCount n`. -/
theorem restrictedOmoexCount_le_oddOverpartitionCount (n : ℕ) :
    restrictedOmoexCount n ≤ oddOverpartitionCount n := by
  rw [restrictedOmoexCount_def, oddOverpartitionCount_def, restrictedOmoex_def]
  exact Finset.card_filter_le _ _

/-- An overpartition `x` satisfies `IsRestrictedTildeOmex` if every overlined and non-overlined
positive integer strictly smaller than `\overline{\mathrm{tildeOmex}(x)}` under
`overpartitionPartLt` occurs in `x`. -/
@[expose] def IsRestrictedTildeOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  IsOverpartition x.1 x.2 ∧
    ∀ m b, 1 ≤ m → overpartitionPartLt (m, b) (tildeOmex x, true) → occursInOverpartition x (m, b)

theorem isRestrictedTildeOmex_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsRestrictedTildeOmex x ↔
      IsOverpartition x.1 x.2 ∧
        ∀ m b, 1 ≤ m → overpartitionPartLt (m, b) (tildeOmex x, true) →
          occursInOverpartition x (m, b) := Iff.rfl

@[simp, grind =]
theorem isRestrictedTildeOmex_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedTildeOmex x ↔
      IsOverpartition x.1 x.2 ∧
        ∀ m b, 1 ≤ m → overpartitionPartLt (m, b) (tildeOmex x, true) →
          occursInOverpartition x (m, b) := Iff.rfl

/-- Multiplicity form of `IsRestrictedTildeOmex`: all `1 ≤ j < tildeOmex x` occur at least twice
in `x.1.parts` (and in `x.2`), and `tildeOmex x` occurs in `x.1.parts`. -/
theorem isRestrictedTildeOmex_iff_counts {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedTildeOmex x ↔
      IsOverpartition x.1 x.2 ∧
        (∀ j, 1 ≤ j → j < tildeOmex x → j ∈ x.2 ∧ 2 ≤ x.1.parts.count j) ∧
        tildeOmex x ∈ x.1.parts := by
  rw [isRestrictedTildeOmex_iff]
  refine ⟨fun ⟨hx, hocc⟩ ↦ ⟨hx, fun j hj1 hjt ↦ ?_, ?_⟩, fun ⟨hx, hlt, hm⟩ ↦ ⟨hx, ?_⟩⟩
  · have ht := (occursInOverpartition_true_iff x j).mp
      (hocc j true hj1 (by simp [overpartitionPartLt_iff, hjt]))
    have hf := ((occursInOverpartition_false_iff_counts hx j).mp
      (hocc j false hj1 (by simp [overpartitionPartLt_iff, hjt]))).1 ht
    exact ⟨ht, hf⟩
  · exact ((occursInOverpartition_false_iff_counts hx (tildeOmex x)).mp
      (hocc (tildeOmex x) false (tildeOmex_pos x) (by simp [overpartitionPartLt_iff]))).2
      (notMem_tildeOmex x)
  · intro m b hm1 hlt
    rw [overpartitionPartLt_iff] at hlt
    rcases hlt with hmt | ⟨hmx, hb, _⟩
    · cases b
      · exact (occursInOverpartition_false_iff_counts hx m).mpr
          ⟨fun _ ↦ (hlt m hm1 hmt).2, fun hnot ↦ absurd (hlt m hm1 hmt).1 hnot⟩
      · exact (occursInOverpartition_true_iff x m).mpr (hlt m hm1 hmt).1
    · dsimp only at hmx hb
      subst hmx; subst hb
      exact (occursInOverpartition_false_iff_counts hx (tildeOmex x)).mpr
        ⟨fun hmem ↦ absurd hmem (notMem_tildeOmex x), fun _ ↦ hm⟩

/-- Decidability of `IsRestrictedTildeOmex`. -/
instance instDecidableIsRestrictedTildeOmex {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    Decidable (IsRestrictedTildeOmex x) :=
  decidable_of_iff
    (IsOverpartition x.1 x.2 ∧
      (∀ j < tildeOmex x, 1 ≤ j → j ∈ x.2 ∧ 2 ≤ x.1.parts.count j) ∧
      tildeOmex x ∈ x.1.parts) <| by
    simp only [isRestrictedTildeOmex_iff_counts]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h j hj1 hjt ↦ h j hjt hj1, fun h j hjt hj1 ↦ h j hj1 hjt⟩

/-- The finite set of overpartitions of `n` counted by `\widetilde{m}(n)`. -/
@[expose] def restrictedTildeOmex (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter IsRestrictedTildeOmex

theorem restrictedTildeOmex_def (n : ℕ) :
    restrictedTildeOmex n = (overpartitions n).filter IsRestrictedTildeOmex := rfl

@[simp, grind =]
theorem mem_restrictedTildeOmex {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedTildeOmex n ↔ IsRestrictedTildeOmex x := by
  simp [restrictedTildeOmex_def]

/-- The counting function `\widetilde{m}(n)` of restricted overpartitions for `tildeOmex`. -/
@[expose] def restrictedTildeOmexCount (n : ℕ) : ℕ := (restrictedTildeOmex n).card

theorem restrictedTildeOmexCount_def (n : ℕ) :
    restrictedTildeOmexCount n = (restrictedTildeOmex n).card := rfl

/-- At `n = 0`, `\widetilde{m}(0) = 0`. -/
@[simp]
theorem restrictedTildeOmexCount_zero : restrictedTildeOmexCount 0 = 0 := by
  rw [restrictedTildeOmexCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := (isRestrictedTildeOmex_iff_counts.mp (mem_restrictedTildeOmex.mp hx)).2.2
  have h2 := le_of_mem_parts h1
  have hpos := tildeOmex_pos x
  omega

/-- `restrictedTildeOmexCount n ≤ overpartitionCount n`. -/
theorem restrictedTildeOmexCount_le_overpartitionCount (n : ℕ) :
    restrictedTildeOmexCount n ≤ overpartitionCount n := by
  rw [restrictedTildeOmexCount_def, overpartitionCount_def, restrictedTildeOmex_def]
  exact Finset.card_filter_le _ _

/-- An odd overpartition `x` satisfies `IsRestrictedTildeOmoex` if every overlined and
non-overlined odd positive integer strictly smaller than `\overline{\mathrm{tildeOmoex}(x)}` under
`overpartitionPartLt` occurs in `x`. -/
@[expose] def IsRestrictedTildeOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  IsOddOverpartition x.1 x.2 ∧
    ∀ m b, Odd m → overpartitionPartLt (m, b) (tildeOmoex x, true) →
      occursInOverpartition x (m, b)

theorem isRestrictedTildeOmoex_def {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsRestrictedTildeOmoex x ↔
      IsOddOverpartition x.1 x.2 ∧
        ∀ m b, Odd m → overpartitionPartLt (m, b) (tildeOmoex x, true) →
          occursInOverpartition x (m, b) := Iff.rfl

@[simp, grind =]
theorem isRestrictedTildeOmoex_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedTildeOmoex x ↔
      IsOddOverpartition x.1 x.2 ∧
        ∀ m b, Odd m → overpartitionPartLt (m, b) (tildeOmoex x, true) →
          occursInOverpartition x (m, b) := Iff.rfl

/-- Multiplicity form of `IsRestrictedTildeOmoex`: all odd `j < tildeOmoex x` occur at least twice
in `x.1.parts` (and in `x.2`), and `tildeOmoex x` occurs in `x.1.parts`. -/
theorem isRestrictedTildeOmoex_iff_counts {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedTildeOmoex x ↔
      IsOddOverpartition x.1 x.2 ∧
        (∀ j, Odd j → j < tildeOmoex x → j ∈ x.2 ∧ 2 ≤ x.1.parts.count j) ∧
        tildeOmoex x ∈ x.1.parts := by
  rw [isRestrictedTildeOmoex_iff]
  refine ⟨fun ⟨hx, hocc⟩ ↦ ⟨hx, fun j hjo hjt ↦ ?_, ?_⟩, fun ⟨hx, hlt, hm⟩ ↦ ⟨hx, ?_⟩⟩
  · have hx' : IsOverpartition x.1 x.2 := (isOddOverpartition_iff.mp hx).2
    have ht := (occursInOverpartition_true_iff x j).mp
      (hocc j true hjo (by simp [overpartitionPartLt_iff, hjt]))
    have hf := ((occursInOverpartition_false_iff_counts hx' j).mp
      (hocc j false hjo (by simp [overpartitionPartLt_iff, hjt]))).1 ht
    exact ⟨ht, hf⟩
  · have hx' : IsOverpartition x.1 x.2 := (isOddOverpartition_iff.mp hx).2
    exact ((occursInOverpartition_false_iff_counts hx' (tildeOmoex x)).mp
      (hocc (tildeOmoex x) false (odd_tildeOmoex x) (by simp [overpartitionPartLt_iff]))).2
      (notMem_tildeOmoex x)
  · intro m b hmo hlt
    have hx' : IsOverpartition x.1 x.2 := (isOddOverpartition_iff.mp hx).2
    rw [overpartitionPartLt_iff] at hlt
    rcases hlt with hmt | ⟨hmx, hb, _⟩
    · cases b
      · exact (occursInOverpartition_false_iff_counts hx' m).mpr
          ⟨fun _ ↦ (hlt m hmo hmt).2, fun hnot ↦ absurd (hlt m hmo hmt).1 hnot⟩
      · exact (occursInOverpartition_true_iff x m).mpr (hlt m hmo hmt).1
    · dsimp only at hmx hb
      subst hmx; subst hb
      exact (occursInOverpartition_false_iff_counts hx' (tildeOmoex x)).mpr
        ⟨fun hmem ↦ absurd hmem (notMem_tildeOmoex x), fun _ ↦ hm⟩

/-- Decidability of `IsRestrictedTildeOmoex`. -/
instance instDecidableIsRestrictedTildeOmoex {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    Decidable (IsRestrictedTildeOmoex x) :=
  decidable_of_iff
    (IsOddOverpartition x.1 x.2 ∧
      (∀ j < tildeOmoex x, j % 2 = 1 → j ∈ x.2 ∧ 2 ≤ x.1.parts.count j) ∧
      tildeOmoex x ∈ x.1.parts) <| by
    simp only [isRestrictedTildeOmoex_iff_counts, Nat.odd_iff]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨fun h j hjo hjl ↦ h j hjl hjo, fun h j hjl hjo ↦ h j hjo hjl⟩

/-- The finite set of odd overpartitions of `n` counted by `\widetilde{m}_o(n)`. -/
@[expose] def restrictedTildeOmoex (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (oddOverpartitions n).filter IsRestrictedTildeOmoex

theorem restrictedTildeOmoex_def (n : ℕ) :
    restrictedTildeOmoex n = (oddOverpartitions n).filter IsRestrictedTildeOmoex := rfl

@[simp, grind =]
theorem mem_restrictedTildeOmoex {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedTildeOmoex n ↔ IsRestrictedTildeOmoex x := by
  simp [restrictedTildeOmoex_def]

/-- The counting function `\widetilde{m}_o(n)` of restricted odd overpartitions for `tildeOmoex`. -/
@[expose] def restrictedTildeOmoexCount (n : ℕ) : ℕ := (restrictedTildeOmoex n).card

theorem restrictedTildeOmoexCount_def (n : ℕ) :
    restrictedTildeOmoexCount n = (restrictedTildeOmoex n).card := rfl

/-- At `n = 0`, `\widetilde{m}_o(0) = 0`. -/
@[simp]
theorem restrictedTildeOmoexCount_zero : restrictedTildeOmoexCount 0 = 0 := by
  rw [restrictedTildeOmoexCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have h1 := (isRestrictedTildeOmoex_iff_counts.mp (mem_restrictedTildeOmoex.mp hx)).2.2
  have h2 := le_of_mem_parts h1
  have hpos := tildeOmoex_pos x
  omega

/-- `restrictedTildeOmoexCount n ≤ oddOverpartitionCount n`. -/
theorem restrictedTildeOmoexCount_le_oddOverpartitionCount (n : ℕ) :
    restrictedTildeOmoexCount n ≤ oddOverpartitionCount n := by
  rw [restrictedTildeOmoexCount_def, oddOverpartitionCount_def, restrictedTildeOmoex_def]
  exact Finset.card_filter_le _ _

/-- The Section 1.2 unrestricted sum `\sigma\mathrm{omex}(n) = \sum_{\pi \vdash n} \mathrm{omex}
(\pi)` over all overpartitions of `n`. -/
@[expose] def sigmaOmex (n : ℕ) : ℕ := ∑ x ∈ overpartitions n, omex x

theorem sigmaOmex_def (n : ℕ) : sigmaOmex n = ∑ x ∈ overpartitions n, omex x := rfl

@[simp]
theorem sigmaOmex_zero : sigmaOmex 0 = 1 := by
  rw [sigmaOmex_def]
  have hmap : overpartitions 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp [Subsingleton.elim p default, Finset.subset_empty]
  rw [hmap, Finset.sum_singleton, (omex_eq_iff (default, ∅) 1).mpr]
  exact ⟨le_rfl, by simp, fun j hj1 hjm ↦ absurd hjm (by omega)⟩

/-- Upper bound `sigmaOmex n ≤ (n + 1) * overpartitionCount n`. -/
theorem sigmaOmex_le (n : ℕ) : sigmaOmex n ≤ (n + 1) * overpartitionCount n := by
  rw [sigmaOmex_def, overpartitionCount_def]
  calc ∑ x ∈ overpartitions n, omex x
      ≤ ∑ _x ∈ overpartitions n, (n + 1) := Finset.sum_le_sum fun x _ ↦ omex_le_succ x
    _ = (n + 1) * (overpartitions n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The Section 1.2 unrestricted sum `\sigma\mathrm{omoex}(n) = \sum_{\pi \vdash n}
\mathrm{omoex}(\pi)` over all odd overpartitions of `n`. -/
@[expose] def sigmaOmoex (n : ℕ) : ℕ := ∑ x ∈ oddOverpartitions n, omoex x

theorem sigmaOmoex_def (n : ℕ) : sigmaOmoex n = ∑ x ∈ oddOverpartitions n, omoex x := rfl

@[simp]
theorem sigmaOmoex_zero : sigmaOmoex 0 = 1 := by
  rw [sigmaOmoex_def]
  have hmap : oddOverpartitions 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp [Subsingleton.elim p default, odds, restricted, Finset.subset_empty]
  rw [hmap, Finset.sum_singleton, (omoex_eq_iff (default, ∅) 1).mpr]
  exact ⟨⟨0, rfl⟩, by simp, fun j hj _ ↦ absurd hj.pos (by omega)⟩

/-- Upper bound `sigmaOmoex n ≤ (2 * n + 1) * oddOverpartitionCount n`. -/
theorem sigmaOmoex_le (n : ℕ) : sigmaOmoex n ≤ (2 * n + 1) * oddOverpartitionCount n := by
  rw [sigmaOmoex_def, oddOverpartitionCount_def]
  calc ∑ x ∈ oddOverpartitions n, omoex x
      ≤ ∑ _x ∈ oddOverpartitions n, (2 * n + 1) :=
        Finset.sum_le_sum fun x _ ↦ omoex_le_two_mul_succ x
    _ = (2 * n + 1) * (oddOverpartitions n).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The restricted arithmetic mex sum `\sum_{\pi \in \mathcal{A}(n)} \mathrm{omex}(\pi)`
matching the generating series in Section 3.4. -/
@[expose] def sigmaRestrictedOmex (n : ℕ) : ℕ := ∑ x ∈ restrictedOmex n, omex x

theorem sigmaRestrictedOmex_def (n : ℕ) :
    sigmaRestrictedOmex n = ∑ x ∈ restrictedOmex n, omex x := rfl

/-- Upper bound `sigmaRestrictedOmex n ≤ (n + 1) * overpartitionCount n`. -/
theorem sigmaRestrictedOmex_le (n : ℕ) :
    sigmaRestrictedOmex n ≤ (n + 1) * overpartitionCount n := by
  rw [sigmaRestrictedOmex_def]
  calc ∑ x ∈ restrictedOmex n, omex x
      ≤ ∑ x ∈ overpartitions n, omex x :=
        Finset.sum_le_sum_of_subset (fun x hx ↦ mem_overpartitions.mpr (mem_restrictedOmex.mp hx).1)
    _ ≤ (n + 1) * overpartitionCount n := sigmaOmex_le n

/-- The restricted odd arithmetic mex sum `\sum_{\pi \in \mathcal{A}_o(n)} \mathrm{omoex}(\pi)`.
-/
@[expose] def sigmaRestrictedOmoex (n : ℕ) : ℕ := ∑ x ∈ restrictedOmoex n, omoex x

theorem sigmaRestrictedOmoex_def (n : ℕ) :
    sigmaRestrictedOmoex n = ∑ x ∈ restrictedOmoex n, omoex x := rfl

/-- The half-shifted restricted odd mex sum `\sum_{\pi \in \mathcal{A}_o(n)}
(\mathrm{omoex}(\pi) + 1) / 2` matching the generating series in Section 3.5. -/
@[expose] def sigmaRestrictedHalfOmoex (n : ℕ) : ℕ := ∑ x ∈ restrictedOmoex n, (omoex x + 1) / 2

theorem sigmaRestrictedHalfOmoex_def (n : ℕ) :
    sigmaRestrictedHalfOmoex n = ∑ x ∈ restrictedOmoex n, (omoex x + 1) / 2 := rfl

/-- Linear relation `2 * sigmaRestrictedHalfOmoex n = sigmaRestrictedOmoex n + restrictedOmoexCount
n`. -/
theorem two_mul_sigmaRestrictedHalfOmoex (n : ℕ) :
    2 * sigmaRestrictedHalfOmoex n = sigmaRestrictedOmoex n + restrictedOmoexCount n := by
  rw [sigmaRestrictedHalfOmoex_def, sigmaRestrictedOmoex_def, restrictedOmoexCount_def,
    Finset.mul_sum, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  obtain ⟨k, hk⟩ := odd_omoex x
  omega

/-- Upper bound `sigmaRestrictedOmoex n ≤ (2 * n + 1) * oddOverpartitionCount n`. -/
theorem sigmaRestrictedOmoex_le (n : ℕ) :
    sigmaRestrictedOmoex n ≤ (2 * n + 1) * oddOverpartitionCount n := by
  rw [sigmaRestrictedOmoex_def]
  calc ∑ x ∈ restrictedOmoex n, omoex x
      ≤ ∑ x ∈ oddOverpartitions n, omoex x :=
        Finset.sum_le_sum_of_subset
          (fun x hx ↦ mem_oddOverpartitions.mpr (mem_restrictedOmoex.mp hx).1)
    _ ≤ (2 * n + 1) * oddOverpartitionCount n := sigmaOmoex_le n

/-- Upper bound `sigmaRestrictedHalfOmoex n ≤ (n + 1) * oddOverpartitionCount n`. -/
theorem sigmaRestrictedHalfOmoex_le (n : ℕ) :
    sigmaRestrictedHalfOmoex n ≤ (n + 1) * oddOverpartitionCount n := by
  have h2 := two_mul_sigmaRestrictedHalfOmoex n
  have h1 := sigmaRestrictedOmoex_le n
  have h3 := restrictedOmoexCount_le_oddOverpartitionCount n
  have h4 : (2 * n + 1) * oddOverpartitionCount n + oddOverpartitionCount n =
      2 * ((n + 1) * oddOverpartitionCount n) := by ring
  omega

end RestrictedClasses

/-! ### Section 1 Benchmark Examples -/

section Examples

/-- Example 1.2 (`\pi_1 = \overline{5} + \overline{4} + 4 + 2 + 1`): valid overpartition of `16`
with `omex \pi_1 = 3`. -/
theorem omex_pi1 :
    IsOverpartition (⟨↑[5, 4, 4, 2, 1], by simp, rfl⟩ : Nat.Partition 16) {5, 4} ∧
      omex ((⟨↑[5, 4, 4, 2, 1], by simp, rfl⟩ : Nat.Partition 16), ({5, 4} : Finset ℕ)) = 3 := by
  refine ⟨by simp, ?_⟩
  rw [omex_eq_iff]
  refine ⟨by decide, by simp, fun j hj1 hjm ↦ ?_⟩
  interval_cases j <;> simp

/-- Example 1.2 (`\pi_2 = \overline{10} + 8 + 5 + \overline{3} + 2 + \overline{1}`): valid
overpartition of `29` with `omex \pi_2 = 4`. -/
theorem omex_pi2 :
    IsOverpartition (⟨↑[10, 8, 5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 29) {10, 3, 1} ∧
      omex ((⟨↑[10, 8, 5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 29),
        ({10, 3, 1} : Finset ℕ)) = 4 := by
  refine ⟨by simp [Finset.insert_subset_iff], ?_⟩
  rw [omex_eq_iff]
  refine ⟨by decide, by simp, fun j hj1 hjm ↦ ?_⟩
  interval_cases j <;> simp

/-- Example 1.4 (`\pi_3 = \overline{7} + 7 + 3 + 1`): valid odd overpartition of `18` with
`omoex \pi_3 = 5`. -/
theorem omoex_pi3 :
    IsOddOverpartition (⟨↑[7, 7, 3, 1], by simp, rfl⟩ : Nat.Partition 18) {7} ∧
      omoex ((⟨↑[7, 7, 3, 1], by simp, rfl⟩ : Nat.Partition 18), ({7} : Finset ℕ)) = 5 := by
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · simp [odds, restricted, Nat.odd_iff]
  · rw [omoex_eq_iff]
    refine ⟨⟨2, rfl⟩, by simp, fun j hj hjm ↦ ?_⟩
    rw [Nat.odd_iff] at hj
    rcases (by omega : j = 1 ∨ j = 3) with rfl | rfl <;> simp

/-- Example 1.4 (`\pi_4 = \overline{7} + 7 + \overline{5} + 3 + 1`): valid odd overpartition of `23`
with `omoex \pi_4 = 9`. -/
theorem omoex_pi4 :
    IsOddOverpartition (⟨↑[7, 7, 5, 3, 1], by simp, rfl⟩ : Nat.Partition 23) {7, 5} ∧
      omoex ((⟨↑[7, 7, 5, 3, 1], by simp, rfl⟩ : Nat.Partition 23), ({7, 5} : Finset ℕ)) = 9 := by
  refine ⟨⟨?_, by simp [Finset.insert_subset_iff]⟩, ?_⟩
  · simp [odds, restricted, Nat.odd_iff]
  · rw [omoex_eq_iff]
    refine ⟨⟨4, rfl⟩, by simp, fun j hj hjm ↦ ?_⟩
    rw [Nat.odd_iff] at hj
    rcases (by omega : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7) with rfl | rfl | rfl | rfl <;> simp

/-- Example 1.6 (`\pi_5 = \overline{5} + \overline{3} + 2 + 1`): valid overpartition of `11` with
`\widetilde{\mathrm{omex}}(\pi_5) = \overline{1}`. -/
theorem tildeOmex_pi5 :
    IsOverpartition (⟨↑[5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 11) {5, 3} ∧
      tildeOmex ((⟨↑[5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 11),
        ({5, 3} : Finset ℕ)) = 1 := by
  refine ⟨by simp [Finset.insert_subset_iff], ?_⟩
  rw [tildeOmex_eq_iff]
  exact ⟨le_rfl, by decide, fun j hj1 hjm ↦ absurd hjm (by omega)⟩

/-- Example 1.6 (`\pi_6 = \overline{7} + 7 + \overline{5} + 3 + \overline{2} + \overline{1}`):
valid overpartition of `25` with `\widetilde{\mathrm{omex}}(\pi_6) = \overline{3}`. -/
theorem tildeOmex_pi6 :
    IsOverpartition (⟨↑[7, 7, 5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 25) {7, 5, 2, 1} ∧
      tildeOmex ((⟨↑[7, 7, 5, 3, 2, 1], by simp, rfl⟩ : Nat.Partition 25),
        ({7, 5, 2, 1} : Finset ℕ)) = 3 := by
  refine ⟨by simp [Finset.insert_subset_iff], ?_⟩
  rw [tildeOmex_eq_iff]
  refine ⟨by decide, by decide, fun j hj1 hjm ↦ ?_⟩
  interval_cases j <;> decide

/-- Example 1.8 (`\pi_7 = \overline{5} + \overline{3} + 3 + \overline{1}`): valid odd overpartition
of `12` with `\widetilde{\mathrm{omoex}}(\pi_7) = \overline{7}`. -/
theorem tildeOmoex_pi7 :
    IsOddOverpartition (⟨↑[5, 3, 3, 1], by simp, rfl⟩ : Nat.Partition 12) {5, 3, 1} ∧
      tildeOmoex ((⟨↑[5, 3, 3, 1], by simp, rfl⟩ : Nat.Partition 12),
        ({5, 3, 1} : Finset ℕ)) = 7 := by
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · simp [odds, restricted, Nat.odd_iff]
  · rw [tildeOmoex_eq_iff]
    refine ⟨⟨3, rfl⟩, by decide, fun j hj hjm ↦ ?_⟩
    rw [Nat.odd_iff] at hj
    rcases (by omega : j = 1 ∨ j = 3 ∨ j = 5) with rfl | rfl | rfl <;> decide

/-- Example 1.8 (`\pi_8 = 11 + \overline{7} + \overline{5} + \overline{3} + 3 + \overline{1}`):
valid odd overpartition of `30` with `\widetilde{\mathrm{omoex}}(\pi_8) = \overline{9}`. -/
theorem tildeOmoex_pi8 :
    IsOddOverpartition (⟨↑[11, 7, 5, 3, 3, 1], by simp, rfl⟩ : Nat.Partition 30) {7, 5, 3, 1} ∧
      tildeOmoex ((⟨↑[11, 7, 5, 3, 3, 1], by simp, rfl⟩ : Nat.Partition 30),
        ({7, 5, 3, 1} : Finset ℕ)) = 9 := by
  refine ⟨⟨?_, by simp⟩, ?_⟩
  · simp [odds, restricted, Nat.odd_iff]
  · rw [tildeOmoex_eq_iff]
    refine ⟨⟨4, rfl⟩, by decide, fun j hj hjm ↦ ?_⟩
    rw [Nat.odd_iff] at hj
    rcases (by omega : j = 1 ∨ j = 3 ∨ j = 5 ∨ j = 7) with rfl | rfl | rfl | rfl <;> decide

end Examples

end Papers.arxiv_2409_06121
