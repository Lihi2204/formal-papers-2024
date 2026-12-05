module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubh N. Singh, Ranjan K. Ram, "On Isolated
   Gaps of Numerical Semigroups of embedding dimension two", arXiv:2406.09848,
   https://arxiv.org/abs/2406.09848v1, DOI: https://doi.org/10.1080/00927872.2024.2439500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09848.SemigroupPreliminaries

/-!
# Minimal Isolated Gaps and Arithmetic Progressions of Residue Blocks

This module formalizes the Section 4 definitions of minimal isolated gaps and the arithmetic
progression structure of residue blocks of isolated gaps from
Shubh N. Singh and Ranjan K. Ram, *On Isolated Gaps of Numerical Semigroups of
embedding dimension two* (`arXiv:2406.09848v1`), under standard Lean axioms:

1. **Minimal isolated gaps**: `minIsolatedGap` (`h = min I(S)`),
   `minIsolatedGapMod` (`h_i = min I_{i,m}(S)`), and
   `minimalIsolatedGapsMod` (the set of minimal isolated gaps modulo `m`).
2. **Congruence-block element form**: the unconditional forward step
   `x ∈ I_{i,m}(S) → ∃ k, x = h_i + k * m`, the repaired equivalence under `x ∈ I(S)`,
   and both a general refutation and a concrete counterexample on `⟨9, 13⟩` for the
   unguarded converse.
3. **Progression step, first multiple in `bℕ`, and block enumeration**:
   for `x ∈ I_{i,a}(S)` either `x + a ∈ S` or `x + a ∈ I_{i,a}(S)`; for the least `n > 0`
   with `x + n * a ∈ ⟨a, b⟩` we have `x + n * a ∈ bℕ`; and if `n` is the least positive integer
   with `h_i + n * a ∈ bℕ`, then `I_{i,a}(⟨a, b⟩) = {h_i + k * a | k < n}`.

## Main declarations

* `minIsolatedGap`, `minIsolatedGap_def`,
  `isLeast_isolatedGaps_minIsolatedGap`, `minIsolatedGap_mem`,
  `minIsolatedGap_le`, `minIsolatedGap_pos`
* `minIsolatedGapMod`, `minIsolatedGapMod_def`,
  `isLeast_isolatedGapsMod_minIsolatedGapMod`, `minIsolatedGapMod_mem`,
  `minIsolatedGapMod_le`, `minIsolatedGapMod_modEq`,
  `minIsolatedGap_le_minIsolatedGapMod`
* `minimalIsolatedGapsMod`, `minimalIsolatedGapsMod_def`,
  `mem_minimalIsolatedGapsMod_iff`,
  `minimalIsolatedGapsMod_subset_isolatedGaps`,
  `AddSubmonoid.finite_minimalIsolatedGapsMod`,
  `minIsolatedGap_mem_minimalIsolatedGapsMod`
* `exists_eq_minIsolatedGapMod_add_mul_of_mem`,
  `mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps`,
  `not_forall_mem_isolatedGapsMod_iff_exists_add_mul`,
  `counterexample_isolatedGapsMod_iff_nine_thirteen`
* `add_mem_or_mem_isolatedGapsMod`,
  `add_mem_or_mem_isolatedGapsMod_closure_pair`
* `exists_mul_eq_of_isLeast_add_mul_mem`,
  `exists_isLeast_add_mul_mem_closure_pair`,
  `isolatedGapsMod_closure_pair_eq_of_isLeast`,
  `exists_isLeast_minIsolatedGapMod_add_mul_mem_range_mul`

## Source correspondence

Source file: `main.tex` (`arXiv:2406.09848v1`, Section 4).

* Section 4 (lines 353, 369): definitions of `h = min I(S)` and `h_i = min I_{i,a}(S)` —
  `minIsolatedGap`, `minIsolatedGapMod`,
  `minimalIsolatedGapsMod`.
* `\label{lem-Ii(S)-elements-form}` (lines 390–398):
  `exists_eq_minIsolatedGapMod_add_mul_of_mem` (forward direction),
  `mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps` (repaired `iff`),
  `not_forall_mem_isolatedGapsMod_iff_exists_add_mul`,
  `counterexample_isolatedGapsMod_iff_nine_thirteen`.
* `\label{le_either-in-S-or-IS}` (lines 403–408):
  `add_mem_or_mem_isolatedGapsMod`,
  `add_mem_or_mem_isolatedGapsMod_closure_pair`.
* `\label{le_smallest-n-x+na-in-bN}` (lines 413–422):
  `exists_mul_eq_of_isLeast_add_mul_mem`,
  `dvd_of_isLeast_add_mul_mem`,
  `exists_isLeast_add_mul_mem_closure_pair`.
* `\label{le_elements-of-each-cells}` (lines 427–438):
  `isolatedGapsMod_closure_pair_eq_of_isLeast`,
  `exists_isLeast_minIsolatedGapMod_add_mul_mem_range_mul`.

## Formalization Notes

* Section 4 (`\label{lem-Ii(S)-elements-form}`, lines 390–398 of `arXiv:2406.09848v1`) states for
  `I_{i,a}(S) ≠ ∅` that `x ∈ I_{i,a}(S)` if and only if `x = h_i + k a` for some `k ∈ ℕ`. While
  the forward implication holds unconditionally (and is the only direction used downstream in
  `\label{le_elements-of-each-cells}`), the unrestricted converse does not hold for arbitrary
  `k ∈ ℕ`: the proof checks only the congruence `h_i + k a ≡ i (mod a)` and omits checking
  `h_i + k a ∈ I(S)`, whereas `I_{i,a}(S)` is finite and `h_i + k a ∈ S` for all sufficiently
  large `k`. For example, in `S = ⟨9, 13⟩` with `i = 1`, we have `h_1 = 64` while
  `64 + 3 * 9 = 91 = 7 * 13 ∈ S` is not an isolated gap
  (`counterexample_isolatedGapsMod_iff_nine_thirteen`). Adding the hypothesis
  `x ∈ I(S)` restores the equivalence
  (`mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps`).
-/

public section

namespace Papers.arxiv_2406_09848

open AddSubmonoid

section MinimalIsolatedGaps

/-- The smallest isolated gap `h = min I(S)` of an additive submonoid `S : AddSubmonoid ℕ`
(taking the `sInf` value `0` when `isolatedGaps S` is empty). -/
noncomputable def minIsolatedGap (S : AddSubmonoid ℕ) : ℕ :=
  sInf (isolatedGaps S)

/-- Definitional unfolding of `minIsolatedGap`. -/
theorem minIsolatedGap_def (S : AddSubmonoid ℕ) :
    minIsolatedGap S = sInf (isolatedGaps S) := by rfl

/-- When `isolatedGaps S` is nonempty, `minIsolatedGap S` is its least element. -/
theorem isLeast_isolatedGaps_minIsolatedGap {S : AddSubmonoid ℕ} (h : (isolatedGaps S).Nonempty) :
    IsLeast (isolatedGaps S) (minIsolatedGap S) := by
  rw [minIsolatedGap_def]
  exact ⟨Nat.sInf_mem h, fun _ hx ↦ Nat.sInf_le hx⟩

/-- When `isolatedGaps S` is nonempty, `minIsolatedGap S` belongs to `isolatedGaps S`. -/
theorem minIsolatedGap_mem {S : AddSubmonoid ℕ} (h : (isolatedGaps S).Nonempty) :
    minIsolatedGap S ∈ isolatedGaps S :=
  (isLeast_isolatedGaps_minIsolatedGap h).1

/-- `minIsolatedGap S` is less than or equal to every isolated gap of `S`. -/
theorem minIsolatedGap_le {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ isolatedGaps S) :
    minIsolatedGap S ≤ x :=
  (isLeast_isolatedGaps_minIsolatedGap ⟨x, hx⟩).2 hx

/-- When `isolatedGaps S` is nonempty, `minIsolatedGap S` is strictly positive. -/
theorem minIsolatedGap_pos {S : AddSubmonoid ℕ} (h : (isolatedGaps S).Nonempty) :
    0 < minIsolatedGap S := by
  have hmem := minIsolatedGap_mem h
  by_contra hle
  have h0 : minIsolatedGap S = 0 := by omega
  rw [h0, mem_isolatedGaps_iff] at hmem
  exact hmem.1 S.zero_mem

/-- The smallest isolated gap `h_i = min I_{i,m}(S)` of `S` congruent to `i` modulo `m`
(taking the `sInf` value `0` when `isolatedGapsMod S i m` is empty). -/
noncomputable def minIsolatedGapMod (S : AddSubmonoid ℕ) (i m : ℕ) : ℕ :=
  sInf (isolatedGapsMod S i m)

/-- Definitional unfolding of `minIsolatedGapMod`. -/
theorem minIsolatedGapMod_def (S : AddSubmonoid ℕ) (i m : ℕ) :
    minIsolatedGapMod S i m = sInf (isolatedGapsMod S i m) := by rfl

/-- When `isolatedGapsMod S i m` is nonempty, `minIsolatedGapMod S i m` is its least element. -/
theorem isLeast_isolatedGapsMod_minIsolatedGapMod {S : AddSubmonoid ℕ} {i m : ℕ}
    (h : (isolatedGapsMod S i m).Nonempty) :
    IsLeast (isolatedGapsMod S i m) (minIsolatedGapMod S i m) := by
  rw [minIsolatedGapMod_def]
  exact ⟨Nat.sInf_mem h, fun _ hx ↦ Nat.sInf_le hx⟩

/-- When `isolatedGapsMod S i m` is nonempty, `minIsolatedGapMod S i m` belongs to it. -/
theorem minIsolatedGapMod_mem {S : AddSubmonoid ℕ} {i m : ℕ}
    (h : (isolatedGapsMod S i m).Nonempty) :
    minIsolatedGapMod S i m ∈ isolatedGapsMod S i m :=
  (isLeast_isolatedGapsMod_minIsolatedGapMod h).1

/-- `minIsolatedGapMod S i m` is less than or equal to every element of `isolatedGapsMod S i m`. -/
theorem minIsolatedGapMod_le {S : AddSubmonoid ℕ} {i m x : ℕ} (hx : x ∈ isolatedGapsMod S i m) :
    minIsolatedGapMod S i m ≤ x :=
  (isLeast_isolatedGapsMod_minIsolatedGapMod ⟨x, hx⟩).2 hx

/-- When `isolatedGapsMod S i m` is nonempty, `minIsolatedGapMod S i m ≡ i [MOD m]`. -/
theorem minIsolatedGapMod_modEq {S : AddSubmonoid ℕ} {i m : ℕ}
    (h : (isolatedGapsMod S i m).Nonempty) :
    minIsolatedGapMod S i m ≡ i [MOD m] :=
  (mem_isolatedGapsMod_iff.mp (minIsolatedGapMod_mem h)).2

/-- When `isolatedGapsMod S i m` is nonempty, `minIsolatedGap S ≤ minIsolatedGapMod S i m`. -/
theorem minIsolatedGap_le_minIsolatedGapMod {S : AddSubmonoid ℕ} {i m : ℕ}
    (h : (isolatedGapsMod S i m).Nonempty) :
    minIsolatedGap S ≤ minIsolatedGapMod S i m :=
  minIsolatedGap_le (isolatedGapsMod_subset_isolatedGaps S i m (minIsolatedGapMod_mem h))

/-- The set of minimal isolated gaps modulo `m` of `S`: the elements `h_i = min I_{i,m}(S)` for
all `i ∈ [1, m - 1]` with `I_{i,m}(S) ≠ ∅`. -/
def minimalIsolatedGapsMod (S : AddSubmonoid ℕ) (m : ℕ) : Set ℕ :=
  {x : ℕ | ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧ x = minIsolatedGapMod S i m}

/-- Definitional unfolding of `minimalIsolatedGapsMod`. -/
theorem minimalIsolatedGapsMod_def (S : AddSubmonoid ℕ) (m : ℕ) :
    minimalIsolatedGapsMod S m =
      {x : ℕ | ∃ i ∈ Set.Icc 1 (m - 1),
        isolatedGapsMod S i m ≠ ∅ ∧ x = minIsolatedGapMod S i m} := by
  rfl

/-- Membership characterization of `minimalIsolatedGapsMod`. -/
@[simp, grind =]
theorem mem_minimalIsolatedGapsMod_iff {S : AddSubmonoid ℕ} {m x : ℕ} :
    x ∈ minimalIsolatedGapsMod S m ↔
      ∃ i ∈ Set.Icc 1 (m - 1), isolatedGapsMod S i m ≠ ∅ ∧ x = minIsolatedGapMod S i m := by
  rfl

/-- Every minimal isolated gap modulo `m` of `S` is an isolated gap of `S`. -/
theorem minimalIsolatedGapsMod_subset_isolatedGaps (S : AddSubmonoid ℕ) (m : ℕ) :
    minimalIsolatedGapsMod S m ⊆ isolatedGaps S := by
  rintro x ⟨i, _, hne, rfl⟩
  exact isolatedGapsMod_subset_isolatedGaps S i m
    (minIsolatedGapMod_mem (Set.nonempty_iff_ne_empty.mpr hne))

/-- A numerical semigroup has finitely many minimal isolated gaps modulo `m`. -/
theorem finite_minimalIsolatedGapsMod {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (m : ℕ) :
    (minimalIsolatedGapsMod S m).Finite :=
  (finite_isolatedGaps hS).subset (minimalIsolatedGapsMod_subset_isolatedGaps S m)

/-- For an additive submonoid `S : AddSubmonoid ℕ` with nonempty `isolatedGaps S` and
`m ∈ S \ {0}`, the overall smallest isolated gap `minIsolatedGap S` is a minimal isolated gap
modulo `m`. -/
theorem minIsolatedGap_mem_minimalIsolatedGapsMod {S : AddSubmonoid ℕ}
    {m : ℕ} (hmS : m ∈ S) (hm0 : m ≠ 0) (hne : (isolatedGaps S).Nonempty) :
    minIsolatedGap S ∈ minimalIsolatedGapsMod S m := by
  have hmem : minIsolatedGap S ∈ isolatedGaps S := minIsolatedGap_mem hne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  set i : ℕ := minIsolatedGap S % m with hi_def
  have hi_lt : i < m := Nat.mod_lt (minIsolatedGap S) hm_pos
  have hmod : minIsolatedGap S ≡ i [MOD m] := by
    change minIsolatedGap S % m = (minIsolatedGap S % m) % m
    rw [Nat.mod_mod]
  have hi_ne0 : i ≠ 0 := by
    intro hi0
    have hdvd : m ∣ minIsolatedGap S := Nat.dvd_of_mod_eq_zero hi0
    obtain ⟨k, hk⟩ := hdvd
    have hkS : minIsolatedGap S ∈ S := by
      rw [hk, mul_comm]
      simpa [smul_eq_mul] using nsmul_mem hmS k
    exact (mem_isolatedGaps_iff.mp hmem).1 hkS
  have hmem_mod : minIsolatedGap S ∈ isolatedGapsMod S i m :=
    mem_isolatedGapsMod_iff.mpr ⟨hmem, hmod⟩
  have hmod_ne : isolatedGapsMod S i m ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨minIsolatedGap S, hmem_mod⟩
  have h_eq : minIsolatedGap S = minIsolatedGapMod S i m :=
    le_antisymm
      (minIsolatedGap_le_minIsolatedGapMod ⟨minIsolatedGap S, hmem_mod⟩)
      (minIsolatedGapMod_le hmem_mod)
  exact ⟨i, ⟨by omega, by omega⟩, hmod_ne, h_eq⟩

end MinimalIsolatedGaps

section ResidueBlockElementForm

/-- Every element `x ∈ isolatedGapsMod S i m` has the form `minIsolatedGapMod S i m + k * m`
for some `k : ℕ`. -/
theorem exists_eq_minIsolatedGapMod_add_mul_of_mem {S : AddSubmonoid ℕ} {i m x : ℕ}
    (hx : x ∈ isolatedGapsMod S i m) :
    ∃ k : ℕ, x = minIsolatedGapMod S i m + k * m := by
  have hle : minIsolatedGapMod S i m ≤ x := minIsolatedGapMod_le hx
  have hmod_h : minIsolatedGapMod S i m ≡ i [MOD m] := minIsolatedGapMod_modEq ⟨x, hx⟩
  have hmod_x : x ≡ i [MOD m] := (mem_isolatedGapsMod_iff.mp hx).2
  have hmod : minIsolatedGapMod S i m ≡ x [MOD m] := hmod_h.trans hmod_x.symm
  have hdvd : m ∣ x - minIsolatedGapMod S i m :=
    (Nat.modEq_iff_dvd' hle).mp hmod
  obtain ⟨k, hk⟩ := hdvd
  exact ⟨k, by rw [mul_comm] at hk; omega⟩

/-- Repaired characterization of elements in `isolatedGapsMod S i m`: when
`isolatedGapsMod S i m ≠ ∅`, an isolated gap `x ∈ isolatedGaps S` belongs to `isolatedGapsMod S i m`
if and only if `x = minIsolatedGapMod S i m + k * m` for some `k : ℕ`. -/
theorem mem_isolatedGapsMod_iff_exists_add_mul_of_mem_isolatedGaps {S : AddSubmonoid ℕ}
    {i m x : ℕ} (hne : isolatedGapsMod S i m ≠ ∅) (hx : x ∈ isolatedGaps S) :
    x ∈ isolatedGapsMod S i m ↔ ∃ k : ℕ, x = minIsolatedGapMod S i m + k * m := by
  constructor
  · exact exists_eq_minIsolatedGapMod_add_mul_of_mem
  · rintro ⟨k, rfl⟩
    refine mem_isolatedGapsMod_iff.mpr ⟨hx, ?_⟩
    have hmod_h : minIsolatedGapMod S i m ≡ i [MOD m] :=
      minIsolatedGapMod_modEq (Set.nonempty_iff_ne_empty.mpr hne)
    have hmod_add : minIsolatedGapMod S i m + k * m ≡ minIsolatedGapMod S i m [MOD m] := by
      simp [Nat.ModEq]
    exact hmod_add.trans hmod_h

/-- General refutation of the unguarded converse: for any numerical semigroup `S` and `m ≠ 0`,
there exist `k : ℕ` (for instance `k = S.numericalConductor`) such that
`minIsolatedGapMod S i m + k * m ∉ isolatedGapsMod S i m`. -/
theorem not_forall_mem_isolatedGapsMod_iff_exists_add_mul {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {i m : ℕ} (hm0 : m ≠ 0) :
    ¬ ∀ x : ℕ, (x ∈ isolatedGapsMod S i m ↔ ∃ k : ℕ, x = minIsolatedGapMod S i m + k * m) := by
  intro hall
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let y : ℕ := minIsolatedGapMod S i m + S.numericalConductor * m
  have hy_mem : y ∈ isolatedGapsMod S i m :=
    (hall y).mpr ⟨S.numericalConductor, rfl⟩
  have hy_notS : y ∉ S := (mem_isolatedGaps_iff.mp (mem_isolatedGapsMod_iff.mp hy_mem).1).1
  have hy_ge : S.numericalConductor ≤ y := by
    have hmul : S.numericalConductor ≤ S.numericalConductor * m :=
      Nat.le_mul_of_pos_right S.numericalConductor hm_pos
    omega
  exact hy_notS (mem_of_numericalConductor_le hS hy_ge)

private lemma notMem_closure_nine_thirteen_of_eq_64 :
    64 ∉ AddSubmonoid.closure ({9, 13} : Set ℕ) := by
  rw [mem_closure_pair]
  rintro ⟨x, y, hxy⟩
  simp only [smul_eq_mul] at hxy
  omega

private lemma mem_isolatedGapsMod_nine_thirteen_64 :
    64 ∈ isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 := by
  rw [mem_isolatedGapsMod_iff, mem_isolatedGaps_iff]
  refine ⟨⟨notMem_closure_nine_thirteen_of_eq_64, ?_, ?_⟩, by decide⟩
  · exact (mem_closure_pair _ _ _).mpr ⟨7, 0, by simp [smul_eq_mul]⟩
  · exact (mem_closure_pair _ _ _).mpr ⟨0, 5, by simp [smul_eq_mul]⟩

/-- Explicit evaluation of the minimal isolated gap in `I_{1, 9}(⟨9, 13⟩)`: `h_1 = 64`. -/
theorem minIsolatedGapMod_closure_nine_thirteen_one_nine :
    minIsolatedGapMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 = 64 := by
  apply le_antisymm
  · exact minIsolatedGapMod_le mem_isolatedGapsMod_nine_thirteen_64
  · have hmem : minIsolatedGapMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 ∈
        isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 :=
      minIsolatedGapMod_mem ⟨64, mem_isolatedGapsMod_nine_thirteen_64⟩
    have hle : minIsolatedGapMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 ≤ 64 :=
      minIsolatedGapMod_le mem_isolatedGapsMod_nine_thirteen_64
    obtain ⟨hgap, hmod⟩ := mem_isolatedGapsMod_iff.mp hmem
    obtain ⟨hnotS, hsubS, haddS⟩ := mem_isolatedGaps_iff.mp hgap
    set h := minIsolatedGapMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9
    have hmod_eq : h % 9 = 1 := hmod
    have hcases : h = 1 ∨ h = 10 ∨ h = 19 ∨ h = 28 ∨ h = 37 ∨ h = 46 ∨ h = 55 ∨ h = 64 := by
      omega
    rcases hcases with h1 | h10 | h19 | h28 | h37 | h46 | h55 | h64
    · exfalso
      rw [h1] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h10] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h19] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h28] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h37] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h46] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exfalso
      rw [h55] at haddS
      obtain ⟨x, y, hxy⟩ := (mem_closure_pair _ _ _).mp haddS
      simp only [smul_eq_mul] at hxy
      omega
    · exact le_of_eq h64.symm

/-- Explicit witness in `⟨9, 13⟩`: `64 + 3 * 9 = 91 = 7 * 13` belongs to `⟨9, 13⟩` and therefore
does not lie in `I_{1, 9}(⟨9, 13⟩)`. -/
theorem notMem_isolatedGapsMod_closure_nine_thirteen_91 :
    64 + 3 * 9 ∉ isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 := by
  intro hmem
  have hnotS := (mem_isolatedGaps_iff.mp (mem_isolatedGapsMod_iff.mp hmem).1).1
  have h91S : 64 + 3 * 9 ∈ AddSubmonoid.closure ({9, 13} : Set ℕ) :=
    (mem_closure_pair _ _ _).mpr ⟨0, 7, by simp [smul_eq_mul]⟩
  exact hnotS h91S

/-- Standing-assumption-compliant counterexample on `S = ⟨9, 13⟩` (`1 < 9 < 13`, `Nat.Coprime 9 13`,
`i = 1 ∈ [1, 8]`, `I_{1, 9}(S) ≠ ∅`) showing that the unrestricted equivalence
`x ∈ I_{1, 9}(S) ↔ ∃ k, x = h_1 + k * 9` does not hold for all `x : ℕ`. -/
theorem counterexample_isolatedGapsMod_iff_nine_thirteen :
    (1 : ℕ) < 9 ∧ 9 < 13 ∧ Nat.Coprime 9 13 ∧ 1 ∈ Set.Icc 1 (9 - 1) ∧
      isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 ≠ ∅ ∧
      ¬ ∀ x : ℕ, (x ∈ isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 ↔
        ∃ k : ℕ, x = minIsolatedGapMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 + k * 9) := by
  have hne : isolatedGapsMod (AddSubmonoid.closure ({9, 13} : Set ℕ)) 1 9 ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨64, mem_isolatedGapsMod_nine_thirteen_64⟩
  refine ⟨by omega, by omega, by decide, by simp, hne, fun hall ↦ ?_⟩
  have h91 := (hall (64 + 3 * 9)).mpr
    ⟨3, by rw [minIsolatedGapMod_closure_nine_thirteen_one_nine]⟩
  exact notMem_isolatedGapsMod_closure_nine_thirteen_91 h91

end ResidueBlockElementForm

section ArithmeticProgression

/-- Shifting an element `x ∈ isolatedGapsMod S i a` by `a ∈ S` lands either in `S` or again in
`isolatedGapsMod S i a`. -/
theorem add_mem_or_mem_isolatedGapsMod {S : AddSubmonoid ℕ} {a i x : ℕ} (haS : a ∈ S)
    (hx : x ∈ isolatedGapsMod S i a) :
    x + a ∈ S ∨ x + a ∈ isolatedGapsMod S i a := by
  by_cases hxa : x + a ∈ S
  · exact Or.inl hxa
  · right
    obtain ⟨hgap, hmod⟩ := mem_isolatedGapsMod_iff.mp hx
    obtain ⟨hxNot, hxSub, hxAdd⟩ := mem_isolatedGaps_iff.mp hgap
    have hxPos : 0 < x := by
      by_contra h0
      have hx0 : x = 0 := by omega
      exact hxNot (hx0 ▸ S.zero_mem)
    refine mem_isolatedGapsMod_iff.mpr ⟨mem_isolatedGaps_iff.mpr ⟨hxa, ?_, ?_⟩, ?_⟩
    · have hsub : x + a - 1 = (x - 1) + a := by omega
      rw [hsub]
      exact S.add_mem hxSub haS
    · have hadd : x + a + 1 = (x + 1) + a := by omega
      rw [hadd]
      exact S.add_mem hxAdd haS
    · have hshift : x + a ≡ x [MOD a] := by
        simp [Nat.ModEq]
      exact hshift.trans hmod

/-- Two-generator specialization of `add_mem_or_mem_isolatedGapsMod` for
`S = closure {a, b}`. -/
theorem add_mem_or_mem_isolatedGapsMod_closure_pair {a b i x : ℕ}
    (hx : x ∈ isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a) :
    x + a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ∨
      x + a ∈ isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a :=
  add_mem_or_mem_isolatedGapsMod (subset_closure (by simp : a ∈ ({a, b} : Set ℕ))) hx

/-- If `x` is an isolated gap of `closure {a, b}` and `n` is the smallest positive integer such
that `x + n * a ∈ closure {a, b}`, then `x + n * a` is a multiple of `b`
(`x + n * a ∈ Set.range (· * b)`). -/
theorem exists_mul_eq_of_isLeast_add_mul_mem {a b x n : ℕ}
    (hx : x ∈ isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)))
    (hn : IsLeast {m : ℕ | 0 < m ∧ x + m * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ)} n) :
    x + n * a ∈ Set.range (· * b) := by
  obtain ⟨hn_pos, hmem⟩ := hn.1
  obtain ⟨l, k, hlk⟩ := (mem_closure_pair _ _ _).mp hmem
  simp only [smul_eq_mul] at hlk
  have hl_lt : l < n := by
    by_contra hge
    push Not at hge
    have hx_eq : x = (l - n) * a + k * b := by
      have : n * a ≤ l * a := Nat.mul_le_mul_right a hge
      have hsub : (l - n) * a = l * a - n * a := Nat.sub_mul l n a
      omega
    have hxS : x ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
      (mem_closure_pair _ _ _).mpr ⟨l - n, k, by simp [smul_eq_mul, hx_eq]⟩
    exact (mem_isolatedGaps_iff.mp hx).1 hxS
  have hl0 : l = 0 := by
    by_contra hl_ne
    have hpos : 0 < n - l := by omega
    have hsum : x + (n - l) * a = k * b := by
      have hsub : (n - l) * a = n * a - l * a := Nat.sub_mul n l a
      have hle : l * a ≤ n * a := Nat.mul_le_mul_right a (le_of_lt hl_lt)
      omega
    have hmem' : x + (n - l) * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
      (mem_closure_pair _ _ _).mpr ⟨0, k, by simp [smul_eq_mul, hsum]⟩
    have hle_n : n ≤ n - l := hn.2 ⟨hpos, hmem'⟩
    omega
  refine ⟨k, ?_⟩
  rw [hl0, zero_mul, zero_add] at hlk
  exact hlk

/-- Divisibility form of `exists_mul_eq_of_isLeast_add_mul_mem`: under the same hypotheses,
`b ∣ x + n * a`. -/
theorem dvd_of_isLeast_add_mul_mem {a b x n : ℕ}
    (hx : x ∈ isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)))
    (hn : IsLeast {m : ℕ | 0 < m ∧ x + m * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ)} n) :
    b ∣ x + n * a := by
  obtain ⟨k, hk⟩ := exists_mul_eq_of_isLeast_add_mul_mem hx hn
  exact ⟨k, by rw [← hk, mul_comm]⟩

/-- Whenever `0 < a` and `a.Coprime b`, for any `x : ℕ` there exists a least positive integer `n`
such that `x + n * a ∈ closure {a, b}`. -/
theorem exists_isLeast_add_mul_mem_closure_pair {a b : ℕ} (ha : 0 < a) (hcop : a.Coprime b)
    (x : ℕ) :
    ∃ n : ℕ, IsLeast {m : ℕ | 0 < m ∧ x + m * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ)} n := by
  have hNum : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  set c := (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor
  have hne : {m : ℕ | 0 < m ∧ x + m * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ)}.Nonempty := by
    refine ⟨c + 1, Nat.succ_pos c, mem_of_numericalConductor_le hNum ?_⟩
    have hmul : c + 1 ≤ (c + 1) * a := Nat.le_mul_of_pos_right (c + 1) ha
    omega
  exact ⟨sInf {m : ℕ | 0 < m ∧ x + m * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ)},
    Nat.sInf_mem hne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Whenever `0 < a`, `a.Coprime b`, and `I_{i, a}(⟨a, b⟩) ≠ ∅`, there exists a least positive
integer `n` such that `h_i + n * a ∈ Set.range (· * b)`. -/
theorem exists_isLeast_minIsolatedGapMod_add_mul_mem_range_mul {a b i : ℕ}
    (ha : 0 < a) (hcop : a.Coprime b)
    (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅) :
    ∃ n : ℕ, IsLeast
      {m : ℕ | 0 < m ∧
        minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + m * a
            ∈ Set.range (· * b)} n := by
  obtain ⟨n₀, hn₀⟩ := exists_isLeast_add_mul_mem_closure_pair ha hcop
    (minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a)
  have hh_gap : minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ∈
      isolatedGaps (AddSubmonoid.closure ({a, b} : Set ℕ)) :=
    isolatedGapsMod_subset_isolatedGaps _ i a
      (minIsolatedGapMod_mem (Set.nonempty_iff_ne_empty.mpr hne))
  have hrange : minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + n₀ * a
      ∈ Set.range (· * b) :=
    exists_mul_eq_of_isLeast_add_mul_mem hh_gap hn₀
  have hset_ne : {m : ℕ | 0 < m ∧
      minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + m * a
          ∈ Set.range (· * b)}.Nonempty :=
    ⟨n₀, hn₀.1.1, hrange⟩
  exact ⟨sInf _, Nat.sInf_mem hset_ne, fun _ hm ↦ Nat.sInf_le hm⟩

/-- Exact arithmetic-progression description of a nonempty residue block `I_{i, a}(⟨a, b⟩)`:
if `n` is the smallest positive integer such that `h_i + n * a ∈ Set.range (· * b)`, then
`I_{i, a}(⟨a, b⟩) = {h_i + k * a | k < n}`. -/
theorem isolatedGapsMod_closure_pair_eq_of_isLeast {a b i n : ℕ}
    (hne : isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a ≠ ∅)
    (hn : IsLeast
      {m : ℕ | 0 < m ∧
        minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + m * a
            ∈ Set.range (· * b)} n) :
    isolatedGapsMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a =
      (fun k ↦ minIsolatedGapMod (AddSubmonoid.closure ({a, b} : Set ℕ)) i a + k * a) ''
          Set.Iio n := by
  set S := AddSubmonoid.closure ({a, b} : Set ℕ)
  set h := minIsolatedGapMod S i a
  have hh_mem : h ∈ isolatedGapsMod S i a :=
    minIsolatedGapMod_mem (Set.nonempty_iff_ne_empty.mpr hne)
  have hh_gap : h ∈ isolatedGaps S :=
    isolatedGapsMod_subset_isolatedGaps S i a hh_mem
  have hmem_n : h + n * a ∈ S := by
    obtain ⟨k, hk⟩ := hn.1.2
    exact (mem_closure_pair _ _ _).mpr ⟨0, k, by simp [smul_eq_mul, hk]⟩
  have hnotS_lt : ∀ m < n, h + m * a ∉ S := by
    intro m hm hmem_m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [zero_mul, add_zero] at hmem_m
      exact (mem_isolatedGaps_iff.mp hh_gap).1 hmem_m
    · have hset_ne : {t : ℕ | 0 < t ∧ h + t * a ∈ S}.Nonempty := ⟨m, hm_pos, hmem_m⟩
      set n₀ := sInf {t : ℕ | 0 < t ∧ h + t * a ∈ S}
      have hn₀ : IsLeast {t : ℕ | 0 < t ∧ h + t * a ∈ S} n₀ :=
        ⟨Nat.sInf_mem hset_ne, fun _ ht ↦ Nat.sInf_le ht⟩
      have hn₀_le_m : n₀ ≤ m := hn₀.2 ⟨hm_pos, hmem_m⟩
      have hn₀_range : h + n₀ * a ∈ Set.range (· * b) :=
        exists_mul_eq_of_isLeast_add_mul_mem hh_gap hn₀
      have hn_le_n₀ : n ≤ n₀ := hn.2 ⟨hn₀.1.1, hn₀_range⟩
      omega
  have hmem_lt : ∀ k < n, h + k * a ∈ isolatedGapsMod S i a := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hh_mem
    | succ k ih =>
      intro hk
      have hprev : h + k * a ∈ isolatedGapsMod S i a := ih (Nat.lt_of_succ_lt hk)
      have hstep := add_mem_or_mem_isolatedGapsMod_closure_pair hprev
      have hadd_eq : h + k * a + a = h + (k + 1) * a := by ring
      rw [hadd_eq] at hstep
      exact hstep.resolve_left (hnotS_lt (k + 1) hk)
  ext x
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := exists_eq_minIsolatedGapMod_add_mul_of_mem hx
    refine ⟨k, ?_, rfl⟩
    change k < n
    by_contra hge
    push Not at hge
    have hsplit : h + k * a = (h + n * a) + (k - n) * a := by
      have hsub : (k - n) * a = k * a - n * a := Nat.sub_mul k n a
      have hle : n * a ≤ k * a := Nat.mul_le_mul_right a hge
      omega
    have hk_sub_mem : (k - n) * a ∈ S :=
      (mem_closure_pair _ _ _).mpr ⟨k - n, 0, by simp [smul_eq_mul]⟩
    have hxS : h + k * a ∈ S := hsplit ▸ S.add_mem hmem_n hk_sub_mem
    exact (mem_isolatedGaps_iff.mp (mem_isolatedGapsMod_iff.mp hx).1).1 hxS
  · rintro ⟨k, hk, rfl⟩
    exact hmem_lt k hk

end ArithmeticProgression

end Papers.arxiv_2406_09848
