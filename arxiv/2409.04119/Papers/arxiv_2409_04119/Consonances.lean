module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "On Kepler's geometric
   approach to consonances", arXiv:2409.04119 (v1), https://arxiv.org/abs/2409.04119v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2409_04119.GaussWantzel
public import Papers.arxiv_2409_04119.KeplerMap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Euclidean and Gaussian Consonances

This module formalizes Euclidean and Gaussian consonant musical intervals via the second Kepler
sequence, proves their invariance along the first Kepler sequence and the strict inclusion of
Euclidean consonants in Gaussian consonants, establishes the complete classification of the seven
Euclidean consonants, and proves that every Fermat prime $F$ induces a Gaussian consonant
$[(F - 1) / F]$ together with the non-Euclidean Gaussian consonant examples $[16/17]$,
$[256/257]$, $[65536/65537]$, and $[12/17]$. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_04119.IsEuclideanConsonant`,
  `Papers.arxiv_2409_04119.euclideanConsonants`,
  `Papers.arxiv_2409_04119.IsGaussianConsonant`,
  `Papers.arxiv_2409_04119.gaussianConsonants`: Euclidean and Gaussian consonant intervals.
* `Papers.arxiv_2409_04119.IsEuclideanConsonant.isGaussianConsonant`,
  `Papers.arxiv_2409_04119.euclideanConsonants_ssubset_gaussianConsonants`,
  `Papers.arxiv_2409_04119.IsEuclideanConsonant.of_mem_firstKeplerSeq`,
  `Papers.arxiv_2409_04119.IsGaussianConsonant.of_mem_firstKeplerSeq`: strict inclusion and
  invariance along $\mathfrak{K}_1(\sigma)$.
* `Papers.arxiv_2409_04119.isEuclideanConsonant_iff`,
  `Papers.arxiv_2409_04119.euclideanConsonants_eq`,
  `Papers.arxiv_2409_04119.ncard_euclideanConsonants`: exact classification of the seven
  Euclidean consonants $\{[5/6], [4/5], [3/4], [2/3], [5/8], [3/5], [1/2]\}$.
* `Papers.arxiv_2409_04119.fermatPrimeInterval`,
  `Papers.arxiv_2409_04119.isGaussianConsonant_fermatPrimeInterval`,
  `Papers.arxiv_2409_04119.sixteenSeventeenths`, `Papers.arxiv_2409_04119.interval256Div257`,
  `Papers.arxiv_2409_04119.interval65536Div65537`,
  `Papers.arxiv_2409_04119.twelveSeventeenths`: Fermat-prime Gaussian consonants and
  non-Euclidean examples.

## Source correspondence

* Urs Frauenfelder, *On Kepler's geometric approach to consonances*, `arXiv:2409.04119v1`:
  * `main.tex` lines 263–274: definitions of Euclidean consonant and Gaussian consonant musical
    intervals, inclusion between the two classes, and invariance along $\mathfrak{K}_1(\sigma)$.
  * `main.tex` lines 277–319, equations `\label{ineq}`, `\label{nichtschoen}`: classification of
    the seven Euclidean consonants, exclusion of $[8/15]$ and $[15/16]$.
  * `main.tex` lines 322–349: Gaussian consonance of $[(F - 1) / F]$ for any Fermat prime $F$,
    and the non-Euclidean Gaussian consonants $[16/17]$, $[256/257]$, $[65536/65537]$, $[12/17]$.

## Formalization Notes

* In `main.tex` line 273 (`arXiv:2409.04119v1`), immediately after the definitions of Euclidean
  consonant and Gaussian consonant, the prose states *"Since $\mathfrak{E} \subset \mathfrak{G}$
  every Gaussian consonant is as well a Euclidean consonant"*. Because $\mathfrak{E} \subset
  \mathfrak{G}$, the implication goes in the opposite direction: every Euclidean consonant is a
  Gaussian consonant (`IsEuclideanConsonant.isGaussianConsonant`,
  `euclideanConsonants_subset_gaussianConsonants`), whereas $[16/17]$, $[256/257]$,
  $[65536/65537]$, and $[12/17]$ (constructed in `main.tex` lines 339–348) are Gaussian
  consonants that are not Euclidean consonants
  (`exists_isGaussianConsonant_and_not_isEuclideanConsonant`,
  `not_forall_isGaussianConsonant_imp_isEuclideanConsonant`,
  `euclideanConsonants_ssubset_gaussianConsonants`).
-/

public section

namespace Papers.arxiv_2409_04119

/-! ### 1. Euclidean and Gaussian Consonants -/

/-- A musical interval $\sigma \in \mathfrak{S}$ is Euclidean consonant if every entry of its
second Kepler sequence $\mathfrak{K}_2(\sigma)$ is a Euclidean Gauss–Wantzel number. -/
def IsEuclideanConsonant (σ : MusicalInterval) : Prop :=
  ∀ n ∈ secondKeplerSeq σ, n ∈ euclideanGaussWantzelNumbers

/-- Definitional unfolding of `IsEuclideanConsonant`. -/
theorem isEuclideanConsonant_def (σ : MusicalInterval) :
    IsEuclideanConsonant σ = (∀ n ∈ secondKeplerSeq σ, n ∈ euclideanGaussWantzelNumbers) := by
  rfl

/-- The set of all Euclidean consonant musical intervals in $\mathfrak{S}$. -/
def euclideanConsonants : Set MusicalInterval := { σ | IsEuclideanConsonant σ }

/-- Definitional unfolding of `euclideanConsonants`. -/
theorem euclideanConsonants_def :
    euclideanConsonants = { σ : MusicalInterval | IsEuclideanConsonant σ } := by rfl

/-- Membership in `euclideanConsonants` is equivalent to `IsEuclideanConsonant`. -/
@[simp] theorem mem_euclideanConsonants_iff {σ : MusicalInterval} :
    σ ∈ euclideanConsonants ↔ IsEuclideanConsonant σ := by rfl

/-- A musical interval $\sigma \in \mathfrak{S}$ is Gaussian consonant if every entry of its
second Kepler sequence $\mathfrak{K}_2(\sigma)$ is a Gauss–Wantzel number. -/
def IsGaussianConsonant (σ : MusicalInterval) : Prop :=
  ∀ n ∈ secondKeplerSeq σ, n ∈ gaussWantzelNumbers

/-- Definitional unfolding of `IsGaussianConsonant`. -/
theorem isGaussianConsonant_def (σ : MusicalInterval) :
    IsGaussianConsonant σ = (∀ n ∈ secondKeplerSeq σ, n ∈ gaussWantzelNumbers) := by rfl

/-- The set of all Gaussian consonant musical intervals in $\mathfrak{S}$. -/
def gaussianConsonants : Set MusicalInterval := { σ | IsGaussianConsonant σ }

/-- Definitional unfolding of `gaussianConsonants`. -/
theorem gaussianConsonants_def :
    gaussianConsonants = { σ : MusicalInterval | IsGaussianConsonant σ } := by rfl

/-- Membership in `gaussianConsonants` is equivalent to `IsGaussianConsonant`. -/
@[simp] theorem mem_gaussianConsonants_iff {σ : MusicalInterval} :
    σ ∈ gaussianConsonants ↔ IsGaussianConsonant σ := by rfl

/-- Tuple characterization of `IsEuclideanConsonant` matching $\mathfrak{K}_2(\sigma) \in
\mathfrak{E}^{\mathfrak{h}(\sigma) + 1}$. -/
theorem isEuclideanConsonant_iff_tuple (σ : MusicalInterval) :
    IsEuclideanConsonant σ ↔
      (secondKeplerSeq σ).length = height σ + 1 ∧
        ∀ i : Fin (secondKeplerSeq σ).length,
          (secondKeplerSeq σ)[i] ∈ euclideanGaussWantzelNumbers := by
  rw [isEuclideanConsonant_def]
  refine ⟨fun h ↦ ⟨secondKeplerSeq_length σ, fun i ↦ h _ (List.getElem_mem i.2)⟩, ?_⟩
  rintro ⟨-, h⟩ n hn; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn; exact h ⟨i, hi⟩

/-- Tuple characterization of `IsGaussianConsonant` matching $\mathfrak{K}_2(\sigma) \in
\mathfrak{G}^{\mathfrak{h}(\sigma) + 1}$. -/
theorem isGaussianConsonant_iff_tuple (σ : MusicalInterval) :
    IsGaussianConsonant σ ↔
      (secondKeplerSeq σ).length = height σ + 1 ∧
        ∀ i : Fin (secondKeplerSeq σ).length,
          (secondKeplerSeq σ)[i] ∈ gaussWantzelNumbers := by
  rw [isGaussianConsonant_def]
  refine ⟨fun h ↦ ⟨secondKeplerSeq_length σ, fun i ↦ h _ (List.getElem_mem i.2)⟩, ?_⟩
  rintro ⟨-, h⟩ n hn; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hn; exact h ⟨i, hi⟩

/-- Iterate characterization of `IsEuclideanConsonant`: every Kepler iterate up to `height σ` has
canonical denominator in $\mathfrak{E}$. -/
theorem isEuclideanConsonant_iff_iterate (σ : MusicalInterval) :
    IsEuclideanConsonant σ ↔
      ∀ i ≤ height σ, IsEuclideanGaussWantzelNumber (intervalDen (kepler^[i] σ)) := by
  rw [isEuclideanConsonant_def]
  refine ⟨fun h i hi ↦ mem_euclideanGaussWantzelNumbers_iff.mp
    (h _ (mem_secondKeplerSeq_iff.mpr ⟨i, hi, rfl⟩)), fun h n hn ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_secondKeplerSeq_iff.mp hn
  exact mem_euclideanGaussWantzelNumbers_iff.mpr (h i hi)

/-- Iterate characterization of `IsGaussianConsonant`: every Kepler iterate up to `height σ` has
canonical denominator in $\mathfrak{G}$. -/
theorem isGaussianConsonant_iff_iterate (σ : MusicalInterval) :
    IsGaussianConsonant σ ↔
      ∀ i ≤ height σ, IsGaussWantzelNumber (intervalDen (kepler^[i] σ)) := by
  rw [isGaussianConsonant_def]
  refine ⟨fun h i hi ↦ mem_gaussWantzelNumbers_iff.mp
    (h _ (mem_secondKeplerSeq_iff.mpr ⟨i, hi, rfl⟩)), fun h n hn ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_secondKeplerSeq_iff.mp hn
  exact mem_gaussWantzelNumbers_iff.mpr (h i hi)

private lemma isEuclideanGaussWantzelNumber_two : IsEuclideanGaussWantzelNumber 2 := by
  simpa using isEuclideanGaussWantzelNumber_two_pow Nat.one_pos

/-- The octave $\mathfrak{o} = [1/2]$ is Euclidean consonant. -/
@[simp] theorem isEuclideanConsonant_octave : IsEuclideanConsonant octave := by
  rw [isEuclideanConsonant_def, secondKeplerSeq_octave]
  exact fun n hn ↦ (List.mem_singleton.mp hn) ▸
    mem_euclideanGaussWantzelNumbers_iff.mpr isEuclideanGaussWantzelNumber_two

/-- The octave $\mathfrak{o} = [1/2]$ is Gaussian consonant. -/
@[simp] theorem isGaussianConsonant_octave : IsGaussianConsonant octave := by
  rw [isGaussianConsonant_def, secondKeplerSeq_octave]
  exact fun n hn ↦ (List.mem_singleton.mp hn) ▸
    mem_gaussWantzelNumbers_iff.mpr isGaussWantzelNumber_two

/-- Recursive characterization of `IsEuclideanConsonant` for $\sigma \ne \mathfrak{o}$. -/
theorem isEuclideanConsonant_iff_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    IsEuclideanConsonant σ ↔
      IsEuclideanGaussWantzelNumber (intervalDen σ) ∧ IsEuclideanConsonant (kepler σ) := by
  rw [isEuclideanConsonant_def, isEuclideanConsonant_def, secondKeplerSeq_of_ne_octave hσ,
    List.forall_mem_cons, mem_euclideanGaussWantzelNumbers_iff]

/-- Recursive characterization of `IsGaussianConsonant` for $\sigma \ne \mathfrak{o}$. -/
theorem isGaussianConsonant_iff_of_ne_octave {σ : MusicalInterval} (hσ : σ ≠ octave) :
    IsGaussianConsonant σ ↔
      IsGaussWantzelNumber (intervalDen σ) ∧ IsGaussianConsonant (kepler σ) := by
  rw [isGaussianConsonant_def, isGaussianConsonant_def, secondKeplerSeq_of_ne_octave hσ,
    List.forall_mem_cons, mem_gaussWantzelNumbers_iff]

/-! ### 2. Inclusion and Invariance Along the First Kepler Sequence -/

/-- Since $\mathfrak{E} \subseteq \mathfrak{G}$, every Euclidean consonant is also a Gaussian
consonant. -/
theorem IsEuclideanConsonant.isGaussianConsonant {σ : MusicalInterval}
    (h : IsEuclideanConsonant σ) : IsGaussianConsonant σ := by
  rw [isEuclideanConsonant_def] at h
  rw [isGaussianConsonant_def]
  exact fun n hn ↦ euclideanGaussWantzelNumbers_subset_gaussWantzelNumbers (h n hn)

/-- The set of Euclidean consonants is contained in the set of Gaussian consonants. -/
theorem euclideanConsonants_subset_gaussianConsonants :
    euclideanConsonants ⊆ gaussianConsonants :=
  fun _ h ↦ h.isGaussianConsonant

/-- Euclidean consonance is preserved by the Kepler map $K$. -/
theorem IsEuclideanConsonant.kepler {σ : MusicalInterval} (hσ : IsEuclideanConsonant σ) :
    IsEuclideanConsonant (Papers.arxiv_2409_04119.kepler σ) := by
  by_cases h : σ = octave
  · simp [h]
  · exact ((isEuclideanConsonant_iff_of_ne_octave h).mp hσ).2

/-- Gaussian consonance is preserved by the Kepler map $K$. -/
theorem IsGaussianConsonant.kepler {σ : MusicalInterval} (hσ : IsGaussianConsonant σ) :
    IsGaussianConsonant (Papers.arxiv_2409_04119.kepler σ) := by
  by_cases h : σ = octave
  · simp [h]
  · exact ((isGaussianConsonant_iff_of_ne_octave h).mp hσ).2

private lemma isEuclideanConsonant_iterate_kepler {σ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) (i : ℕ) : IsEuclideanConsonant (kepler^[i] σ) := by
  induction i with
  | zero => simpa using hσ
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.kepler

private lemma isGaussianConsonant_iterate_kepler {σ : MusicalInterval}
    (hσ : IsGaussianConsonant σ) (i : ℕ) : IsGaussianConsonant (kepler^[i] σ) := by
  induction i with
  | zero => simpa using hσ
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.kepler

/-- If $\sigma$ is Euclidean consonant, then every musical interval in its first Kepler sequence
$\mathfrak{K}_1(\sigma)$ is also Euclidean consonant. -/
theorem IsEuclideanConsonant.of_mem_firstKeplerSeq {σ τ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) (hτ : τ ∈ firstKeplerSeq σ) : IsEuclideanConsonant τ := by
  obtain ⟨i, -, rfl⟩ := mem_firstKeplerSeq_iff.mp hτ
  exact isEuclideanConsonant_iterate_kepler hσ i

/-- If $\sigma$ is Gaussian consonant, then every musical interval in its first Kepler sequence
$\mathfrak{K}_1(\sigma)$ is also Gaussian consonant. -/
theorem IsGaussianConsonant.of_mem_firstKeplerSeq {σ τ : MusicalInterval}
    (hσ : IsGaussianConsonant σ) (hτ : τ ∈ firstKeplerSeq σ) : IsGaussianConsonant τ := by
  obtain ⟨i, -, rfl⟩ := mem_firstKeplerSeq_iff.mp hτ
  exact isGaussianConsonant_iterate_kepler hσ i

/-! ### 3. Classification of the Seven Euclidean Consonants -/

private lemma isEuclideanConsonant_of_seq {σ : MusicalInterval} {l : List ℕ}
    (hseq : secondKeplerSeq σ = l)
    (hl : ∀ n ∈ l, n ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20} : Set ℕ)) :
    IsEuclideanConsonant σ := by
  rw [isEuclideanConsonant_def, hseq]
  intro n hn
  have h := hl n hn
  rw [← first_eleven_euclideanGaussWantzelNumbers] at h
  exact mem_euclideanGaussWantzelNumbers_iff.mpr h.2

/-- The minor third $[5/6]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_minorThird : IsEuclideanConsonant minorThird :=
  isEuclideanConsonant_of_seq secondKeplerSeq_minorThird (by simp)

/-- The major third $[4/5]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_majorThird : IsEuclideanConsonant majorThird :=
  isEuclideanConsonant_of_seq secondKeplerSeq_majorThird (by simp)

/-- The fourth $[3/4]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_fourth : IsEuclideanConsonant fourth :=
  isEuclideanConsonant_of_seq secondKeplerSeq_fourth (by simp)

/-- The fifth $[2/3]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_fifth : IsEuclideanConsonant fifth :=
  isEuclideanConsonant_of_seq secondKeplerSeq_fifth (by simp)

/-- The minor sixth $[5/8]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_minorSixth : IsEuclideanConsonant minorSixth :=
  isEuclideanConsonant_of_seq secondKeplerSeq_minorSixth (by simp)

/-- The major sixth $[3/5]$ is Euclidean consonant. -/
theorem isEuclideanConsonant_majorSixth : IsEuclideanConsonant majorSixth :=
  isEuclideanConsonant_of_seq secondKeplerSeq_majorSixth (by simp)

/-- Every Euclidean consonant $\sigma$ has canonical denominator $n_\sigma \in \mathfrak{E}$. -/
theorem IsEuclideanConsonant.intervalDen_mem {σ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) : intervalDen σ ∈ euclideanGaussWantzelNumbers := by
  rw [isEuclideanConsonant_def] at hσ
  exact hσ (intervalDen σ) (mem_secondKeplerSeq_iff.mpr ⟨0, Nat.zero_le _, rfl⟩)

/-- Every Gaussian consonant $\sigma$ has canonical denominator $n_\sigma \in \mathfrak{G}$. -/
theorem IsGaussianConsonant.intervalDen_mem {σ : MusicalInterval}
    (hσ : IsGaussianConsonant σ) : intervalDen σ ∈ gaussWantzelNumbers := by
  rw [isGaussianConsonant_def] at hσ
  exact hσ (intervalDen σ) (mem_secondKeplerSeq_iff.mpr ⟨0, Nat.zero_le _, rfl⟩)

/-- Every Euclidean consonant $\sigma \ne \mathfrak{o}$ has canonical numerator
$m_\sigma \in \mathfrak{E}$, since $m_\sigma = 2^\ell n_{K(\sigma)}$ with
$n_{K(\sigma)} \in \mathfrak{E}$. -/
theorem IsEuclideanConsonant.intervalNum_mem_of_ne_octave {σ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) (hne : σ ≠ octave) :
    intervalNum σ ∈ euclideanGaussWantzelNumbers := by
  obtain ⟨ℓ, hℓ⟩ := exists_two_pow_mul_intervalDen_kepler_eq_intervalNum hne
  have hk : IsEuclideanGaussWantzelNumber (intervalDen (Papers.arxiv_2409_04119.kepler σ)) :=
    mem_euclideanGaussWantzelNumbers_iff.mp hσ.kepler.intervalDen_mem
  rw [mem_euclideanGaussWantzelNumbers_iff, ← hℓ]
  exact hk.two_pow_mul ℓ

private lemma canonicalRep_of_posRat {σ : MusicalInterval} {q : PosRat} (m n : ℕ)
    (hσ : σ = mkInterval q) (hm : 0 < m := by decide) (hn : 0 < n := by decide)
    (hq : (q : ℚ) = (m : ℚ) / (n : ℚ) := by norm_num)
    (hlo : (1 / 2 : ℚ) ≤ (m : ℚ) / (n : ℚ) := by norm_num)
    (hhi : (m : ℚ) / (n : ℚ) < 1 := by norm_num)
    (hgcd : Nat.gcd n m = 1 := by decide) :
    intervalNum σ = m ∧ intervalDen σ = n := by
  rw [intervalNum_eq_and_intervalDen_eq_iff, isCanonicalRep_iff]
  exact ⟨hm, hn, hσ ▸ congrArg mkInterval (Subtype.ext hq), hlo, hhi, hgcd⟩

private lemma ne_octave_of_den_ne_two {σ : MusicalInterval} (h : intervalDen σ ≠ 2) :
    σ ≠ octave :=
  mt (eq_octave_iff_intervalDen_eq_two σ).mp h

private lemma kepler_eq_of_octaveRel {σ τ : MusicalInterval} (k : ℤ)
    (h : ((intervalDen σ : ℚ) - (intervalNum σ : ℚ)) / (intervalNum σ : ℚ) =
      (2 : ℚ) ^ k * ((intervalNum τ : ℚ) / (intervalDen τ : ℚ)) := by simp; norm_num) :
    kepler σ = τ := by
  rw [kepler_def, ← mkInterval_intervalNum_div_intervalDen τ,
    mkInterval_eq_mkInterval_iff, octaveRel_iff, keplerRatio_coe]
  exact ⟨k, h⟩

/-- The musical interval $[8/15] \in \mathfrak{S}$. -/
def eightFifteenths : MusicalInterval := mkInterval ⟨8 / 15, by norm_num⟩

/-- The musical interval $[7/8] \in \mathfrak{S}$. -/
def sevenEighths : MusicalInterval := mkInterval ⟨7 / 8, by norm_num⟩

/-- The musical interval $[4/7] \in \mathfrak{S}$. -/
def fourSevenths : MusicalInterval := mkInterval ⟨4 / 7, by norm_num⟩

/-- The musical interval $[15/16] \in \mathfrak{S}$. -/
def fifteenSixteenths : MusicalInterval := mkInterval ⟨15 / 16, by norm_num⟩

/-- Canonical numerator of $[8/15]$. -/
@[simp] theorem intervalNum_eightFifteenths : intervalNum eightFifteenths = 8 :=
  (canonicalRep_of_posRat 8 15 rfl).1

/-- Canonical denominator of $[8/15]$. -/
@[simp] theorem intervalDen_eightFifteenths : intervalDen eightFifteenths = 15 :=
  (canonicalRep_of_posRat 8 15 rfl).2

/-- Canonical numerator of $[7/8]$. -/
@[simp] theorem intervalNum_sevenEighths : intervalNum sevenEighths = 7 :=
  (canonicalRep_of_posRat 7 8 rfl).1

/-- Canonical denominator of $[7/8]$. -/
@[simp] theorem intervalDen_sevenEighths : intervalDen sevenEighths = 8 :=
  (canonicalRep_of_posRat 7 8 rfl).2

/-- Canonical numerator of $[4/7]$. -/
@[simp] theorem intervalNum_fourSevenths : intervalNum fourSevenths = 4 :=
  (canonicalRep_of_posRat 4 7 rfl).1

/-- Canonical denominator of $[4/7]$. -/
@[simp] theorem intervalDen_fourSevenths : intervalDen fourSevenths = 7 :=
  (canonicalRep_of_posRat 4 7 rfl).2

/-- Canonical numerator of $[15/16]$. -/
@[simp] theorem intervalNum_fifteenSixteenths : intervalNum fifteenSixteenths = 15 :=
  (canonicalRep_of_posRat 15 16 rfl).1

/-- Canonical denominator of $[15/16]$. -/
@[simp] theorem intervalDen_fifteenSixteenths : intervalDen fifteenSixteenths = 16 :=
  (canonicalRep_of_posRat 15 16 rfl).2

/-- The Kepler map sends $[8/15]$ to $[7/8]$. -/
@[simp] theorem kepler_eightFifteenths : kepler eightFifteenths = sevenEighths :=
  kepler_eq_of_octaveRel 0

/-- The Kepler map sends $[7/8]$ to $[4/7]$. -/
@[simp] theorem kepler_sevenEighths : kepler sevenEighths = fourSevenths :=
  kepler_eq_of_octaveRel (-2)

/-- Two iterations of the Kepler map send $[8/15]$ to $[4/7]$. -/
theorem kepler_sq_eightFifteenths : kepler^[2] eightFifteenths = fourSevenths := by
  simp [Function.iterate_succ_apply']

/-- The canonical denominator of $K^2([8/15])$ is $7$. -/
theorem intervalDen_kepler_sq_eightFifteenths :
    intervalDen (kepler^[2] eightFifteenths) = 7 := by
  rw [kepler_sq_eightFifteenths, intervalDen_fourSevenths]

/-- The musical interval $[8/15]$ is not Gaussian consonant, since $\mathcal{N}(K^2([8/15])) = 7
\notin \mathfrak{G}$. -/
theorem not_isGaussianConsonant_eightFifteenths : ¬ IsGaussianConsonant eightFifteenths := by
  intro h
  have h7 := (isGaussianConsonant_iterate_kepler h 2).intervalDen_mem
  rw [intervalDen_kepler_sq_eightFifteenths, mem_gaussWantzelNumbers_iff] at h7
  exact not_isGaussWantzelNumber_seven h7

/-- The musical interval $[8/15]$ is not Euclidean consonant, since $\mathcal{N}(K^2([8/15])) = 7
\notin \mathfrak{E}$. -/
theorem not_isEuclideanConsonant_eightFifteenths : ¬ IsEuclideanConsonant eightFifteenths := by
  intro h
  have h7 := (isEuclideanConsonant_iterate_kepler h 2).intervalDen_mem
  rw [intervalDen_kepler_sq_eightFifteenths, mem_euclideanGaussWantzelNumbers_iff] at h7
  exact not_isEuclideanGaussWantzelNumber_seven h7

/-- The Kepler map sends $[15/16]$ to $[8/15]$. -/
@[simp] theorem kepler_fifteenSixteenths : kepler fifteenSixteenths = eightFifteenths :=
  kepler_eq_of_octaveRel (-3)

/-- The musical interval $[15/16]$ is not Gaussian consonant. -/
theorem not_isGaussianConsonant_fifteenSixteenths : ¬ IsGaussianConsonant fifteenSixteenths :=
  fun h ↦ not_isGaussianConsonant_eightFifteenths (kepler_fifteenSixteenths ▸ h.kepler)

/-- The musical interval $[15/16]$ is not Euclidean consonant, since $K([15/16]) = [8/15]$ is not
Euclidean consonant. -/
theorem not_isEuclideanConsonant_fifteenSixteenths : ¬ IsEuclideanConsonant fifteenSixteenths :=
  fun h ↦ not_isEuclideanConsonant_eightFifteenths (kepler_fifteenSixteenths ▸ h.kepler)

private lemma eq_of_num_den {σ τ : MusicalInterval} (m n : ℕ)
    (hσm : intervalNum σ = m) (hσn : intervalDen σ = n)
    (hτm : intervalNum τ = m) (hτn : intervalDen τ = n) : σ = τ :=
  intervalNum_and_intervalDen_injective (hσm.trans hτm.symm) (hσn.trans hτn.symm)

private lemma isEuclideanConsonant_odd_den {σ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) (hodd : Odd (intervalDen σ)) :
    σ ∈ ({majorThird, fifth, majorSixth} : Set MusicalInterval) := by
  have hne : σ ≠ octave := by
    rintro rfl; rw [intervalDen_octave] at hodd; exact absurd hodd (by decide)
  have hnE := mem_euclideanGaussWantzelNumbers_iff.mp hσ.intervalDen_mem
  have hmE := mem_euclideanGaussWantzelNumbers_iff.mp (hσ.intervalNum_mem_of_ne_octave hne)
  have hn_mem := odd_isEuclideanGaussWantzelNumber_iff.mp ⟨hnE, hodd⟩
  have hlo := intervalDen_lt_two_mul_intervalNum_of_ne_octave hne
  have hhi := intervalNum_lt_intervalDen σ
  have hgcd := gcd_intervalDen_intervalNum σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn_mem ⊢
  rcases hn_mem with hn3 | hn5 | hn15
  · exact Or.inr (Or.inl (eq_of_num_den 2 3 (by omega) hn3 intervalNum_fifth intervalDen_fifth))
  · rcases (by omega : intervalNum σ = 3 ∨ intervalNum σ = 4) with hm3 | hm4
    · exact Or.inr (Or.inr
        (eq_of_num_den 3 5 hm3 hn5 intervalNum_majorSixth intervalDen_majorSixth))
    · exact Or.inl (eq_of_num_den 4 5 hm4 hn5 intervalNum_majorThird intervalDen_majorThird)
  · have hm11 : intervalNum σ ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 15, 16, 20} : Set ℕ) := by
      rw [← first_eleven_euclideanGaussWantzelNumbers]
      exact ⟨by omega, hmE⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm11
    rcases (by omega : intervalNum σ = 8 ∨ intervalNum σ = 10 ∨ intervalNum σ = 12) with
      hm8 | hm10 | hm12
    · have heq := eq_of_num_den 8 15 hm8 hn15
        intervalNum_eightFifteenths intervalDen_eightFifteenths
      exact False.elim (not_isEuclideanConsonant_eightFifteenths (heq ▸ hσ))
    · rw [hn15, hm10] at hgcd; exact absurd hgcd (by decide)
    · rw [hn15, hm12] at hgcd; exact absurd hgcd (by decide)

private lemma isEuclideanConsonant_even_den {σ : MusicalInterval}
    (hσ : IsEuclideanConsonant σ) (heven : Even (intervalDen σ)) :
    σ ∈ ({minorThird, fourth, minorSixth, octave} : Set MusicalInterval) := by
  by_cases hne : σ = octave
  · simp [hne]
  · have hnE := mem_euclideanGaussWantzelNumbers_iff.mp hσ.intervalDen_mem
    have hmE := mem_euclideanGaussWantzelNumbers_iff.mp (hσ.intervalNum_mem_of_ne_octave hne)
    have hcop := coprime_intervalDen_intervalNum σ
    have hm_odd : Odd (intervalNum σ) :=
      (Nat.even_or_odd (intervalNum σ)).resolve_left fun hm_even ↦
        Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (even_iff_two_dvd.mp heven) (even_iff_two_dvd.mp hm_even) hcop
    have hm_mem := odd_isEuclideanGaussWantzelNumber_iff.mp ⟨hmE, hm_odd⟩
    have hlo := intervalDen_lt_two_mul_intervalNum_of_ne_octave hne
    have hhi := intervalNum_lt_intervalDen σ
    obtain ⟨t, ht⟩ := heven
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm_mem ⊢
    rcases hm_mem with hm3 | hm5 | hm15
    · exact Or.inr (Or.inl (eq_of_num_den 3 4 hm3 (by omega)
        intervalNum_fourth intervalDen_fourth))
    · rcases (by omega : intervalDen σ = 6 ∨ intervalDen σ = 8) with hn6 | hn8
      · exact Or.inl (eq_of_num_den 5 6 hm5 hn6 intervalNum_minorThird intervalDen_minorThird)
      · exact Or.inr (Or.inr (Or.inl
          (eq_of_num_den 5 8 hm5 hn8 intervalNum_minorSixth intervalDen_minorSixth)))
    · exfalso
      rw [hm15] at hcop
      obtain ⟨k, -, hk⟩ := isEuclideanGaussWantzelNumber_of_coprime_three_five hnE
        (hcop.coprime_dvd_right (by decide : 3 ∣ 15))
        (hcop.coprime_dvd_right (by decide : 5 ∣ 15))
      have hk_lt5 : k < 5 := by
        by_contra hk5
        have h32 : 32 ≤ 2 ^ k := by
          calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hn16 : intervalDen σ = 16 := by interval_cases k <;> omega
      have heq := eq_of_num_den 15 16 hm15 hn16
        intervalNum_fifteenSixteenths intervalDen_fifteenSixteenths
      exact not_isEuclideanConsonant_fifteenSixteenths (heq ▸ hσ)

/-- Classification of Euclidean consonants: a musical interval $\sigma \in \mathfrak{S}$ is
Euclidean consonant if and only if $\sigma$ is one of the minor third $[5/6]$, major third
$[4/5]$, fourth $[3/4]$, fifth $[2/3]$, minor sixth $[5/8]$, major sixth $[3/5]$, or octave
$[1/2]$. -/
theorem isEuclideanConsonant_iff (σ : MusicalInterval) :
    IsEuclideanConsonant σ ↔
      σ ∈ ({minorThird, majorThird, fourth, fifth, minorSixth, majorSixth, octave} :
        Set MusicalInterval) := by
  constructor
  · intro hσ
    rcases Nat.even_or_odd (intervalDen σ) with heven | hodd
    · have h := isEuclideanConsonant_even_den hσ heven
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp
    · have h := isEuclideanConsonant_odd_den hσ hodd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp
  · intro hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [isEuclideanConsonant_minorThird, isEuclideanConsonant_majorThird,
      isEuclideanConsonant_fourth, isEuclideanConsonant_fifth,
      isEuclideanConsonant_minorSixth, isEuclideanConsonant_majorSixth,
      isEuclideanConsonant_octave]

/-- The set of Euclidean consonants consists precisely of the seven intervals: minor third,
major third, fourth, fifth, minor sixth, major sixth, and octave. -/
theorem euclideanConsonants_eq :
    euclideanConsonants =
      {minorThird, majorThird, fourth, fifth, minorSixth, majorSixth, octave} :=
  Set.ext isEuclideanConsonant_iff

private lemma notMem_of_forall_num_den_ne {x : MusicalInterval} {s : Set MusicalInterval}
    (h : ∀ y ∈ s, (intervalNum x, intervalDen x) ≠ (intervalNum y, intervalDen y)) : x ∉ s :=
  fun hx ↦ h x hx rfl

/-- There are precisely seven Euclidean consonants. -/
theorem ncard_euclideanConsonants : euclideanConsonants.ncard = 7 := by
  rw [euclideanConsonants_eq]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne
    (by rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp))]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne
    (by rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp))]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne
    (by rintro _ (rfl | rfl | rfl | rfl) <;> simp))]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne
    (by rintro _ (rfl | rfl | rfl) <;> simp))]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne (by rintro _ (rfl | rfl) <;> simp))]
  rw [Set.ncard_insert_of_notMem (notMem_of_forall_num_den_ne (by rintro _ rfl; simp))]
  simp

/-! ### 4. Fermat-Prime Gaussian Consonants and Non-Euclidean Examples -/

/-- For every Fermat prime $F$, the rational ratio $(F - 1) / F$ is strictly positive. -/
theorem fermatPrime_ratio_pos {F : ℕ} (hF : Nat.IsFermatPrime F) :
    0 < ((F : ℚ) - 1) / (F : ℚ) := by
  have h1 : (1 : ℚ) < (F : ℚ) := Nat.one_lt_cast.mpr hF.prime.one_lt
  exact div_pos (sub_pos.mpr h1) (by linarith)

/-- The musical interval $[(F - 1) / F] \in \mathfrak{S}$ associated with a Fermat prime $F$. -/
def fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) : MusicalInterval :=
  mkInterval ⟨((F : ℚ) - 1) / (F : ℚ), fermatPrime_ratio_pos hF⟩

/-- Definitional unfolding of `fermatPrimeInterval`. -/
theorem fermatPrimeInterval_def (F : ℕ) (hF : Nat.IsFermatPrime F) :
    fermatPrimeInterval F hF =
      mkInterval ⟨((F : ℚ) - 1) / (F : ℚ), fermatPrime_ratio_pos hF⟩ := by rfl

private lemma three_le_of_isFermatPrime {F : ℕ} (hF : Nat.IsFermatPrime F) : 3 ≤ F := by
  obtain ⟨-, n, rfl⟩ := (isFermatPrime_iff_exists_fermatNumber F).mp hF
  rw [← Nat.fermatNumber_zero]; exact Nat.fermatNumber_mono (Nat.zero_le n)

private lemma isCanonicalRep_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    IsCanonicalRep (fermatPrimeInterval F hF) (F - 1) F := by
  have h3 : 3 ≤ F := three_le_of_isFermatPrime hF
  have hsub : ((F - 1 : ℕ) : ℚ) = (F : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ F), Nat.cast_one]
  have hF_pos : (0 : ℚ) < (F : ℚ) := Nat.cast_pos.mpr (by omega)
  have hF_ge3 : (3 : ℚ) ≤ (F : ℚ) := by exact_mod_cast h3
  rw [isCanonicalRep_iff]
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [fermatPrimeInterval_def]
    exact congrArg mkInterval (Subtype.ext (by change _ = ((F - 1 : ℕ) : ℚ) / (F : ℚ); rw [hsub]))
  · rw [hsub, le_div_iff₀ hF_pos]; linarith
  · rw [hsub, div_lt_one hF_pos]; linarith
  · conv_lhs => rw [show F = (F - 1) + 1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (F - 1))

/-- The canonical numerator of $[(F - 1) / F]$ is $F - 1$. -/
@[simp] theorem intervalNum_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    intervalNum (fermatPrimeInterval F hF) = F - 1 :=
  (intervalNum_eq_and_intervalDen_eq_iff.mpr (isCanonicalRep_fermatPrimeInterval F hF)).1

/-- The canonical denominator of $[(F - 1) / F]$ is $F$. -/
@[simp] theorem intervalDen_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    intervalDen (fermatPrimeInterval F hF) = F :=
  (intervalNum_eq_and_intervalDen_eq_iff.mpr (isCanonicalRep_fermatPrimeInterval F hF)).2

/-- For every Fermat prime $F = 2^{2^n} + 1$, the Kepler map sends $[(F - 1) / F]$ to the octave
$[1/2]$. -/
@[simp] theorem kepler_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    kepler (fermatPrimeInterval F hF) = octave := by
  obtain ⟨-, n, hFn⟩ := (isFermatPrime_iff_exists_fermatNumber F).mp hF
  have hF_eq : F = 2 ^ (2 ^ n) + 1 := hFn
  have hsub : F - 1 = 2 ^ (2 ^ n) := by rw [hF_eq, Nat.add_sub_cancel]
  rw [kepler_def, octave_eq_mkInterval_one, mkInterval_eq_mkInterval_iff, octaveRel_iff]
  refine ⟨-((2 ^ n : ℕ) : ℤ), ?_⟩
  rw [keplerRatio_coe, intervalDen_fermatPrimeInterval, intervalNum_fermatPrimeInterval,
    hsub, hF_eq, zpow_neg, zpow_natCast]
  push_cast
  have hpow_ne : (2 : ℚ) ^ (2 ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  change ((2 : ℚ) ^ (2 ^ n) + 1 - (2 : ℚ) ^ (2 ^ n)) / (2 : ℚ) ^ (2 ^ n) =
    ((2 : ℚ) ^ (2 ^ n))⁻¹ * 1
  field_simp; ring

/-- The first Kepler sequence of $[(F - 1) / F]$ is `([(F - 1) / F], [1/2])`. -/
theorem firstKeplerSeq_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    firstKeplerSeq (fermatPrimeInterval F hF) = [fermatPrimeInterval F hF, octave] := by
  have h3 := three_le_of_isFermatPrime hF
  have hne : fermatPrimeInterval F hF ≠ octave :=
    ne_octave_of_den_ne_two (by rw [intervalDen_fermatPrimeInterval]; omega)
  rw [firstKeplerSeq_of_ne_octave hne, kepler_fermatPrimeInterval, firstKeplerSeq_octave]

/-- The second Kepler sequence of $[(F - 1) / F]$ is `(F, 2)`. -/
theorem secondKeplerSeq_fermatPrimeInterval (F : ℕ) (hF : Nat.IsFermatPrime F) :
    secondKeplerSeq (fermatPrimeInterval F hF) = [F, 2] := by
  rw [secondKeplerSeq_eq_map, firstKeplerSeq_fermatPrimeInterval]; simp

/-- If $F$ is a Fermat prime, then the musical interval $[(F - 1) / F]$ is a Gaussian
consonant. -/
theorem isGaussianConsonant_fermatPrimeInterval {F : ℕ} (hF : Nat.IsFermatPrime F) :
    IsGaussianConsonant (fermatPrimeInterval F hF) := by
  rw [isGaussianConsonant_def, secondKeplerSeq_fermatPrimeInterval]
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl
  · exact mem_gaussWantzelNumbers_iff.mpr (isGaussWantzelNumber_of_isFermatPrime hF)
  · exact mem_gaussWantzelNumbers_iff.mpr isGaussWantzelNumber_two

/-- Direct `mkInterval` form: if $F$ is a Fermat prime, then $[(F - 1) / F]$ is a Gaussian
consonant. -/
theorem isGaussianConsonant_mkInterval_fermatPrime {F : ℕ} (hF : Nat.IsFermatPrime F)
    (hpos : 0 < ((F : ℚ) - 1) / (F : ℚ)) :
    IsGaussianConsonant (mkInterval ⟨((F : ℚ) - 1) / (F : ℚ), hpos⟩) :=
  isGaussianConsonant_fermatPrimeInterval hF

/-- For $F_0 = 3$, the Fermat-prime interval $[(F_0 - 1) / F_0]$ is the fifth $[2/3]$. -/
theorem fermatPrimeInterval_fermatNumber_zero :
    fermatPrimeInterval (Nat.fermatNumber 0) (known_five_fermatPrimes 0 (by decide)) = fifth :=
  intervalNum_and_intervalDen_injective
    (by simp [Nat.fermatNumber_zero]) (by simp [Nat.fermatNumber_zero])

/-- For $F_1 = 5$, the Fermat-prime interval $[(F_1 - 1) / F_1]$ is the major third $[4/5]$. -/
theorem fermatPrimeInterval_fermatNumber_one :
    fermatPrimeInterval (Nat.fermatNumber 1) (known_five_fermatPrimes 1 (by decide)) =
      majorThird :=
  intervalNum_and_intervalDen_injective
    (by simp [Nat.fermatNumber_one]) (by simp [Nat.fermatNumber_one])

/-- The musical interval $[16/17] = [(F_2 - 1) / F_2] \in \mathfrak{S}$. -/
def sixteenSeventeenths : MusicalInterval := mkInterval ⟨16 / 17, by norm_num⟩

/-- The musical interval $[256/257] = [(F_3 - 1) / F_3] \in \mathfrak{S}$. -/
def interval256Div257 : MusicalInterval := mkInterval ⟨256 / 257, by norm_num⟩

/-- The musical interval $[65536/65537] = [(F_4 - 1) / F_4] \in \mathfrak{S}$. -/
def interval65536Div65537 : MusicalInterval := mkInterval ⟨65536 / 65537, by norm_num⟩

/-- Canonical numerator of $[16/17]$. -/
@[simp] theorem intervalNum_sixteenSeventeenths : intervalNum sixteenSeventeenths = 16 :=
  (canonicalRep_of_posRat 16 17 rfl).1

/-- Canonical denominator of $[16/17]$. -/
@[simp] theorem intervalDen_sixteenSeventeenths : intervalDen sixteenSeventeenths = 17 :=
  (canonicalRep_of_posRat 16 17 rfl).2

/-- Canonical numerator of $[256/257]$. -/
@[simp] theorem intervalNum_interval256Div257 : intervalNum interval256Div257 = 256 :=
  (canonicalRep_of_posRat 256 257 rfl).1

/-- Canonical denominator of $[256/257]$. -/
@[simp] theorem intervalDen_interval256Div257 : intervalDen interval256Div257 = 257 :=
  (canonicalRep_of_posRat 256 257 rfl).2

/-- Canonical numerator of $[65536/65537]$. -/
@[simp] theorem intervalNum_interval65536Div65537 : intervalNum interval65536Div65537 = 65536 :=
  (canonicalRep_of_posRat 65536 65537 rfl).1

/-- Canonical denominator of $[65536/65537]$. -/
@[simp] theorem intervalDen_interval65536Div65537 : intervalDen interval65536Div65537 = 65537 :=
  (canonicalRep_of_posRat 65536 65537 rfl).2

/-- For $F_2 = 17$, the Fermat-prime interval $[(F_2 - 1) / F_2]$ equals $[16/17]$. -/
theorem fermatPrimeInterval_fermatNumber_two :
    fermatPrimeInterval (Nat.fermatNumber 2) (known_five_fermatPrimes 2 (by decide)) =
      sixteenSeventeenths :=
  intervalNum_and_intervalDen_injective
    (by simp [Nat.fermatNumber_two]) (by simp [Nat.fermatNumber_two])

/-- For $F_3 = 257$, the Fermat-prime interval $[(F_3 - 1) / F_3]$ equals $[256/257]$. -/
theorem fermatPrimeInterval_fermatNumber_three :
    fermatPrimeInterval (Nat.fermatNumber 3) (known_five_fermatPrimes 3 (by decide)) =
      interval256Div257 :=
  intervalNum_and_intervalDen_injective
    (by simp [fermatNumber_three]) (by simp [fermatNumber_three])

/-- For $F_4 = 65537$, the Fermat-prime interval $[(F_4 - 1) / F_4]$ equals $[65536/65537]$. -/
theorem fermatPrimeInterval_fermatNumber_four :
    fermatPrimeInterval (Nat.fermatNumber 4) (known_five_fermatPrimes 4 (by decide)) =
      interval65536Div65537 :=
  intervalNum_and_intervalDen_injective
    (by simp [fermatNumber_four]) (by simp [fermatNumber_four])

private lemma not_isEuclideanConsonant_of_den {σ : MusicalInterval}
    (h : ¬ IsEuclideanGaussWantzelNumber (intervalDen σ)) : ¬ IsEuclideanConsonant σ :=
  fun hσ ↦ h (mem_euclideanGaussWantzelNumbers_iff.mp hσ.intervalDen_mem)

/-- The musical interval $[16/17]$ is a Gaussian consonant. -/
theorem isGaussianConsonant_sixteenSeventeenths : IsGaussianConsonant sixteenSeventeenths :=
  fermatPrimeInterval_fermatNumber_two ▸
    isGaussianConsonant_fermatPrimeInterval (known_five_fermatPrimes 2 (by decide))

/-- The musical interval $[16/17]$ is not a Euclidean consonant. -/
theorem not_isEuclideanConsonant_sixteenSeventeenths :
    ¬ IsEuclideanConsonant sixteenSeventeenths :=
  not_isEuclideanConsonant_of_den
    (by rw [intervalDen_sixteenSeventeenths]; exact not_isEuclideanGaussWantzelNumber_seventeen)

/-- The musical interval $[256/257]$ is a Gaussian consonant. -/
theorem isGaussianConsonant_interval256Div257 : IsGaussianConsonant interval256Div257 :=
  fermatPrimeInterval_fermatNumber_three ▸
    isGaussianConsonant_fermatPrimeInterval (known_five_fermatPrimes 3 (by decide))

/-- The musical interval $[256/257]$ is not a Euclidean consonant. -/
theorem not_isEuclideanConsonant_interval256Div257 : ¬ IsEuclideanConsonant interval256Div257 :=
  not_isEuclideanConsonant_of_den
    (by rw [intervalDen_interval256Div257]; exact not_isEuclideanGaussWantzelNumber_257)

/-- The musical interval $[65536/65537]$ is a Gaussian consonant. -/
theorem isGaussianConsonant_interval65536Div65537 : IsGaussianConsonant interval65536Div65537 :=
  fermatPrimeInterval_fermatNumber_four ▸
    isGaussianConsonant_fermatPrimeInterval (known_five_fermatPrimes 4 (by decide))

/-- The musical interval $[65536/65537]$ is not a Euclidean consonant. -/
theorem not_isEuclideanConsonant_interval65536Div65537 :
    ¬ IsEuclideanConsonant interval65536Div65537 :=
  not_isEuclideanConsonant_of_den
    (by rw [intervalDen_interval65536Div65537]; exact not_isEuclideanGaussWantzelNumber_65537)

/-- There exists a Gaussian consonant musical interval that is not Euclidean consonant. -/
theorem exists_isGaussianConsonant_and_not_isEuclideanConsonant :
    ∃ σ : MusicalInterval, IsGaussianConsonant σ ∧ ¬ IsEuclideanConsonant σ :=
  ⟨sixteenSeventeenths, isGaussianConsonant_sixteenSeventeenths,
    not_isEuclideanConsonant_sixteenSeventeenths⟩

/-- Not every Gaussian consonant musical interval is Euclidean consonant. -/
theorem not_forall_isGaussianConsonant_imp_isEuclideanConsonant :
    ¬ (∀ σ : MusicalInterval, IsGaussianConsonant σ → IsEuclideanConsonant σ) :=
  fun h ↦ not_isEuclideanConsonant_sixteenSeventeenths
    (h sixteenSeventeenths isGaussianConsonant_sixteenSeventeenths)

/-- The set of Euclidean consonants is a strict subset of the set of Gaussian consonants. -/
theorem euclideanConsonants_ssubset_gaussianConsonants :
    euclideanConsonants ⊂ gaussianConsonants :=
  ⟨euclideanConsonants_subset_gaussianConsonants, fun h ↦
    not_isEuclideanConsonant_sixteenSeventeenths
      (h isGaussianConsonant_sixteenSeventeenths)⟩

/-- The musical interval $[12/17] \in \mathfrak{S}$. -/
def twelveSeventeenths : MusicalInterval := mkInterval ⟨12 / 17, by norm_num⟩

/-- Canonical numerator of $[12/17]$. -/
@[simp] theorem intervalNum_twelveSeventeenths : intervalNum twelveSeventeenths = 12 :=
  (canonicalRep_of_posRat 12 17 rfl).1

/-- Canonical denominator of $[12/17]$. -/
@[simp] theorem intervalDen_twelveSeventeenths : intervalDen twelveSeventeenths = 17 :=
  (canonicalRep_of_posRat 12 17 rfl).2

/-- The Kepler map sends $[12/17]$ to the minor third $[5/6]$. -/
@[simp] theorem kepler_twelveSeventeenths : kepler twelveSeventeenths = minorThird :=
  kepler_eq_of_octaveRel (-1)

/-- The musical interval $[12/17]$ is a Gaussian consonant, since $K([12/17]) = [5/6]$ is
Euclidean (hence Gaussian) consonant and $\mathcal{N}([12/17]) = 17 \in \mathfrak{G}$. -/
theorem isGaussianConsonant_twelveSeventeenths : IsGaussianConsonant twelveSeventeenths := by
  have hne : twelveSeventeenths ≠ octave := ne_octave_of_den_ne_two (by simp)
  rw [isGaussianConsonant_iff_of_ne_octave hne, intervalDen_twelveSeventeenths,
    kepler_twelveSeventeenths]
  exact ⟨isGaussWantzelNumber_seventeen, isEuclideanConsonant_minorThird.isGaussianConsonant⟩

/-- The musical interval $[12/17]$ is not a Euclidean consonant. -/
theorem not_isEuclideanConsonant_twelveSeventeenths :
    ¬ IsEuclideanConsonant twelveSeventeenths :=
  not_isEuclideanConsonant_of_den
    (by rw [intervalDen_twelveSeventeenths]; exact not_isEuclideanGaussWantzelNumber_seventeen)

end Papers.arxiv_2409_04119
