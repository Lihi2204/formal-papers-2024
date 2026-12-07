module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Runs
public import Papers.arxiv_2410_16968.Defs
public import Papers.arxiv_2410_16968.GeneralCase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Major Runs and Repeated $k$-Mers in the Short-Window Regime ($w \le k$)

Bridges `WordLen` words with `List.IsMajorRun` (`PaperLib.Combinatorics.Words.Runs`) and
formalizes the repeated-$k$-mer characterization for $w \le k$ from Section 3 of Shay Golan and
Arseny M. Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v2`, `CC BY 4.0`),
under standard Lean axioms.

## Main declarations

- **Major-run bridge & `repSet`**: `WordLen.hasMajorRun`, `WordLen.majorRun_unique`,
  `hasRepeatedKMer`, `repSet`, `mem_repSet_iff_distinctKMers_lt`,
  `notMem_repSet_iff_distinctKMers_eq`, `probGamechanger_eq_two_div_succ_of_notMem_repSet`.
- **Repeated $k$-mer characterization & converse**: `exists_isMajorRun_of_mem_repSet`,
  `mem_majorRun_of_kmerAt_eq`, `distinctKMers_eq_of_isMajorRun`, `repeated_kmers_spec`,
  `mem_repSet_of_hasBoundedPeriod_slice`, `exists_isMajorRun_extending_isPPeriodic`,
  `mem_repSet_iff_exists_isMajorRun`.
- **Canonical major-run extractor & decomposition**: `majorRunParams`, `majorRunParams_spec`,
  `majorRunParams_eq_of_isMajorRun`, `suffixRepeated_iff_majorRunRight_eq`, `isRun_append_iff`,
  `isMajorRun_append_iff`, `majorRun_slice_decomp`, `majorRun_v2_unique`, `majorRun_k_core_unique`,
  `majorRun_left_mismatch`, `majorRun_right_mismatch`, `majorRunParams_decomp`, and `Fin 2`
  witnesses (`majorRuns_fin2_witness_suffixRep`, `majorRuns_fin2_witness_interior`,
  `majorRuns_fin2_witness_extraOverlap`).

## Source correspondence

Corresponds to the opening of Section 3 (`\label{s:smallw}`, lines 246–291) of
`arxiv.tex` (`arXiv:2410.16968v2`):
- `\label{l:major}`: `WordLen.majorRun_unique` (specializing `List.majorRun_unique`).
- `\label{l:repeated_kmers}`:
  `exists_isMajorRun_of_mem_repSet`, `mem_majorRun_of_kmerAt_eq`,
  `distinctKMers_eq_of_isMajorRun`, `repeated_kmers_spec`.

## Formalization Notes

None for these statements.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section MajorRunWordLenBridge

/-- Expressing `List.slice` in terms of `sliceAt`. -/
theorem slice_eq_sliceAt {α : Type*} (u : List α) (l r : ℕ) : u.slice l r = sliceAt u l (r - l) :=
  by rw [List.slice_def, sliceAt_def]

/-- Expressing `sliceAt` in terms of `List.slice`. -/
theorem sliceAt_eq_slice {α : Type*} (u : List α) (i m : ℕ) : sliceAt u i m = u.slice i (i + m) :=
  by rw [sliceAt_def, List.slice_def, Nat.add_sub_cancel_left]

/-- Predicate asserting that `v : WordLen σ m` admits a major run. -/
def WordLen.hasMajorRun {σ m : ℕ} (v : WordLen σ m) : Prop := ∃ l r p, List.IsMajorRun v.1 l r p

/-- Definitional unfolding of `WordLen.hasMajorRun`. -/
theorem WordLen.hasMajorRun_def {σ m : ℕ} (v : WordLen σ m) :
    v.hasMajorRun = ∃ l r p, List.IsMajorRun v.1 l r p := rfl

/-- Specialization of `List.isMajorRun_iff` to fixed-length words `v : WordLen σ m`. -/
theorem WordLen.isMajorRun_iff {σ m : ℕ} (v : WordLen σ m) (l r p : ℕ) :
    List.IsMajorRun v.1 l r p ↔ List.IsRun v.1 l r p ∧ m + 2 * p ≤ 2 * (r - l) := by
  rw [List.isMajorRun_iff, v.2]

/-- Specialization of `List.majorRun_unique` to `WordLen σ m`. -/
theorem WordLen.majorRun_unique {σ m : ℕ} {v : WordLen σ m} {l₁ r₁ p₁ l₂ r₂ p₂ : ℕ}
    (h₁ : List.IsMajorRun v.1 l₁ r₁ p₁) (h₂ : List.IsMajorRun v.1 l₂ r₂ p₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ p₁ = p₂ := List.majorRun_unique h₁ h₂

/-- When `w ≤ k`, any positional run `List.IsRun v.1 l r p` of length `r - l ≥ p + k` in
`v : WordLen σ (w + k)` is a major run. -/
theorem isMajorRun_of_isRun_add_le {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsRun v.1 l r p) (hlen : p + k ≤ r - l) :
    List.IsMajorRun v.1 l r p := (WordLen.isMajorRun_iff v l r p).mpr ⟨hrun, by omega⟩

end MajorRunWordLenBridge

section RepeatedKMersAndRepSet

/-- Predicate asserting that `v : WordLen σ (w + k)` contains a repeated $k$-mer at two distinct
positions `i < j` in `Fin (w + 1)`. -/
def hasRepeatedKMer (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) : Prop :=
  ∃ i j : Fin (w + 1), i < j ∧
    kmerAt k v i.1 (by have := i.isLt; omega) = kmerAt k v j.1 (by have := j.isLt; omega)

/-- Definitional unfolding of `hasRepeatedKMer`. -/
theorem hasRepeatedKMer_def (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    hasRepeatedKMer k w v =
      (∃ i j : Fin (w + 1), i < j ∧
        kmerAt k v i.1 (by have := i.isLt; omega) =
          kmerAt k v j.1 (by have := j.isLt; omega)) := rfl

instance instDecidableHasRepeatedKMer (k w : ℕ) {σ : ℕ} (v : WordLen σ (w + k)) :
    Decidable (hasRepeatedKMer k w v) :=
  inferInstanceAs (Decidable (∃ i j : Fin (w + 1), i < j ∧
    kmerAt k v i.1 (by have := i.isLt; omega) = kmerAt k v j.1 (by have := j.isLt; omega)))

/-- The finset $\mathrm{Rep}_{\sigma, k, w}$ of all $\sigma$-ary $(w + k)$-words containing a
repeated $k$-mer. -/
def repSet (σ k w : ℕ) : Finset (WordLen σ (w + k)) :=
  Finset.univ.filter (fun v ↦ hasRepeatedKMer k w v)

/-- Definitional unfolding of `repSet`. -/
theorem repSet_def (σ k w : ℕ) :
    repSet σ k w = Finset.univ.filter (fun v ↦ hasRepeatedKMer k w v) := rfl

/-- Membership characterization for `repSet σ k w`. -/
@[simp, grind =]
theorem mem_repSet_iff {σ k w : ℕ} (v : WordLen σ (w + k)) :
    v ∈ repSet σ k w ↔ hasRepeatedKMer k w v := by simp [repSet]

/-- Equivalence between `v ∈ repSet σ k w` and `distinctKMers k v < w + 1`. -/
theorem mem_repSet_iff_distinctKMers_lt {σ k w : ℕ} (v : WordLen σ (w + k)) :
    v ∈ repSet σ k w ↔ distinctKMers k v < w + 1 := by
  have hle : distinctKMers k v ≤ w + 1 := distinctKMers_le_succ v
  have hinj := distinctKMers_eq_succ_iff_injective v
  rw [mem_repSet_iff, hasRepeatedKMer_def]
  refine ⟨fun ⟨i, j, hij, heq⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have : ¬ distinctKMers k v = w + 1 := fun h ↦ hij.ne (hinj.mp h heq)
    omega
  · have hnot_inj : ¬ Function.Injective
        (fun j : Fin (w + 1) ↦ kmerAt k v j.1 (by have := j.isLt; omega)) :=
      fun h ↦ by have := hinj.mpr h; omega
    simp only [Function.Injective] at hnot_inj; push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, heq, hne⟩
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨i, j, hij, heq⟩
    · exact ⟨j, i, hji, heq.symm⟩

/-- A word `v : WordLen σ (w + k)` lies outside `repSet σ k w` iff all `w + 1` of its $k$-mers
are distinct. -/
theorem notMem_repSet_iff_distinctKMers_eq {σ k w : ℕ} (v : WordLen σ (w + k)) :
    v ∉ repSet σ k w ↔ distinctKMers k v = w + 1 := by
  rw [mem_repSet_iff_distinctKMers_lt]; have := distinctKMers_le_succ v; omega

/-- Any word outside `repSet σ k w` has a unique $k$-suffix. -/
theorem hasUniqueSuffixKMer_of_notMem_repSet {σ k w : ℕ} {v : WordLen σ (w + k)}
    (hv : v ∉ repSet σ k w) : hasUniqueSuffixKMer k w v :=
  hasUniqueSuffixKMer_of_distinctKMers_eq_succ v ((notMem_repSet_iff_distinctKMers_eq v).mp hv)

/-- Every word `v ∉ repSet σ k w` (when `1 ≤ w`) has gamechanger probability `2 / (w + 1)`. -/
theorem probGamechanger_eq_two_div_succ_of_notMem_repSet {σ k w : ℕ} (hw : 1 ≤ w)
    {v : WordLen σ (w + k)} (hv : v ∉ repSet σ k w) :
    probGamechanger σ k w v = 2 / ((w : ℚ) + 1) :=
  probGamechanger_eq_two_div_succ_of_distinct hw ((notMem_repSet_iff_distinctKMers_eq v).mp hv)

/-- Membership `v ∈ repSet σ k w` implies `1 ≤ w`. -/
theorem one_le_w_of_mem_repSet {σ k w : ℕ} {v : WordLen σ (w + k)}
    (hv : v ∈ repSet σ k w) : 1 ≤ w := by
  rcases (mem_repSet_iff v).mp hv with ⟨_, j, hij, _⟩; have := j.isLt; omega

/-- Membership `v ∈ repSet σ k w` with `w ≤ k` implies `1 ≤ k`. -/
theorem one_le_k_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    (hv : v ∈ repSet σ k w) : 1 ≤ k := (one_le_w_of_mem_repSet hv).trans hwk

end RepeatedKMersAndRepSet

section LemmaRepeatedKMers

private lemma getElem_kmerAt {σ k m : ℕ} (u : WordLen σ m) {j : ℕ} (hj : j + k ≤ m)
    {t : ℕ} (ht : t < k) :
    (kmerAt k u j hj).1[t]'(by rw [(kmerAt k u j hj).2]; exact ht) =
      u.1[j + t]'(by rw [u.2]; omega) := by
  rw [kmerAt_def]; exact getElem_sliceWord u j k hj ht

private lemma hasBoundedPeriod_slice_of_kmerAt_eq {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} {i j : ℕ} (hij : i < j) (hjk : j + k ≤ w + k)
    (heq : kmerAt k v i (by omega) = kmerAt k v j (by omega)) :
    List.HasBoundedPeriod (v.1.slice i (j + k)) (j - i) ∧ 2 * (j - i) ≤ (j + k) - i := by
  have hrv : j + k ≤ v.1.length := by rw [v.2]; exact hjk
  have hlen : (v.1.slice i (j + k)).length = (j + k) - i := List.length_slice_of_le hrv
  refine ⟨List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by omega, fun t ht ↦ ?_⟩, by omega⟩
  rw [hlen] at ht; have htk : t < k := by omega
  rw [List.getElem_slice, List.getElem_slice]
  have h1 := getElem_kmerAt v (j := i) (by omega) htk
  have h2 := getElem_kmerAt v (j := j) (by omega) htk
  have hget := congrArg (fun x : WordLen σ k ↦ x.1[t]'(by rw [x.2]; exact htk)) heq
  rw [h1, h2] at hget
  simpa only [show i + (t + (j - i)) = j + t by omega] using hget

private lemma exists_isMajorRun_of_kmerAt_eq {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} {i j : ℕ} (hij : i < j) (hjk : j + k ≤ w + k)
    (heq : kmerAt k v i (by omega) = kmerAt k v j (by omega)) :
    ∃ l r p, l ≤ i ∧ j + k ≤ r ∧ p ∣ (j - i) ∧ p ≤ j - i ∧
      List.IsMajorRun v.1 l r p ∧ p + k ≤ r - l := by
  obtain ⟨hper, h2q⟩ := hasBoundedPeriod_slice_of_kmerAt_eq hwk hij hjk heq
  obtain ⟨l, r, p, hl, hr, hdvd, hpq, hrun⟩ :=
    List.exists_isRun_dvd_of_hasBoundedPeriod (by omega) (by rw [v.2]; exact hjk) hper h2q
  exact ⟨l, r, p, hl, hr, hdvd, hpq, isMajorRun_of_isRun_add_le hwk hrun (by omega), by omega⟩

/-- **Lemma `l:repeated_kmers` (i)**: if `w ≤ k` and `v ∈ repSet σ k w`, then `v` has a major run
`List.IsMajorRun v.1 l r p` satisfying `p + k ≤ r - l`, `1 ≤ p ≤ w`, and `r ≤ w + k`. -/
theorem exists_isMajorRun_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) :
    ∃ l r p, List.IsMajorRun v.1 l r p ∧ p + k ≤ r - l ∧ 1 ≤ p ∧ p ≤ w ∧ r ≤ w + k := by
  rcases (mem_repSet_iff v).mp hv with ⟨i, j, hij, heq⟩
  obtain ⟨l, r, p, _, _, _, hpq, hmaj, hpk⟩ :=
    exists_isMajorRun_of_kmerAt_eq hwk hij (by have := j.isLt; omega) heq
  exact ⟨l, r, p, hmaj, hpk, hmaj.isRun.pos, by have := j.isLt; omega,
    by rw [← v.2]; exact hmaj.isRun.le_length⟩

/-- Any `v ∈ repSet σ k w` with `w ≤ k` satisfies `v.hasMajorRun`. -/
theorem hasMajorRun_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) : v.hasMajorRun := by
  obtain ⟨l, r, p, hmaj, _⟩ := exists_isMajorRun_of_mem_repSet hwk hv
  exact ⟨l, r, p, hmaj⟩

/-- **Lemma `l:repeated_kmers` (ii)**: when `w ≤ k`, every repeated $k$-mer occurrence `(i, j)` in
`v` lies inside the major run `[l, r)` of `v`. -/
theorem mem_majorRun_of_kmerAt_eq {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) {i j : ℕ} (hij : i < j) (hjk : j + k ≤ w + k)
    (heq : kmerAt k v i (by omega) = kmerAt k v j (by omega)) : l ≤ i ∧ j + k ≤ r := by
  obtain ⟨l', r', p', hl', hr', _, _, hmaj', _⟩ := exists_isMajorRun_of_kmerAt_eq hwk hij hjk heq
  obtain ⟨rfl, rfl, rfl⟩ := List.majorRun_unique hrun hmaj'
  exact ⟨hl', hr'⟩

/-- Bounded `Fin (w + 1)` variant of `mem_majorRun_of_kmerAt_eq`. -/
theorem mem_majorRun_of_kmerAt_eq_fin {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) {i j : Fin (w + 1)} (hij : i < j)
    (heq : kmerAt k v i.1 (by have := i.isLt; omega) =
      kmerAt k v j.1 (by have := j.isLt; omega)) : l ≤ i.1 ∧ j.1 + k ≤ r :=
  mem_majorRun_of_kmerAt_eq hwk hrun hij (by have := j.isLt; omega) heq

/-- Automatic parameter bounds for any major run `(l, r, p)` of `v ∈ repSet σ k w` when `w ≤ k`.
-/
theorem isMajorRun_bounds_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) {l r p : ℕ}
    (hrun : List.IsMajorRun v.1 l r p) : p + k ≤ r - l ∧ 1 ≤ p ∧ p ≤ w ∧ r ≤ w + k := by
  obtain ⟨_, _, _, hmaj', hpk, hp1, hpw, hrw⟩ := exists_isMajorRun_of_mem_repSet hwk hv
  obtain ⟨rfl, rfl, rfl⟩ := List.majorRun_unique hrun hmaj'
  exact ⟨hpk, hp1, hpw, hrw⟩

private lemma kmerAt_mod_eq_of_isRun {σ k w : ℕ} {v : WordLen σ (w + k)} {l r p : ℕ}
    (hrun : List.IsRun v.1 l r p) (hlen : p + k ≤ r - l) {j : ℕ} (hlj : l ≤ j)
    (hjr : j + k ≤ r) :
    kmerAt k v j (by have := hrun.le_length; rw [v.2] at this; omega) =
      kmerAt k v (l + (j - l) % p) (by
        have := hrun.le_length; rw [v.2] at this
        have := Nat.mod_lt (j - l) hrun.pos; omega) := by
  have hlen_s : (v.1.slice l r).length = r - l := List.length_slice_of_le hrun.le_length
  apply WordLen.ext_getElem; intro t ht
  rw [getElem_kmerAt v _ ht, getElem_kmerAt v _ ht]
  have hmod_lt : (j - l) % p + t < (v.1.slice l r).length := by
    rw [hlen_s]; have := Nat.mod_lt (j - l) hrun.pos; omega
  have hmod_eq : (j - l + t) % p = ((j - l) % p + t) % p := by
    rw [Nat.add_mod (j - l) t p, Nat.add_mod ((j - l) % p) t p, Nat.mod_mod]
  have hslice := hrun.hasBoundedPeriod.getElem_eq_of_mod_eq (by rw [hlen_s]; omega) hmod_lt hmod_eq
  rw [List.getElem_slice, List.getElem_slice] at hslice
  simpa only [show l + (j - l + t) = j + t by omega,
    show l + ((j - l) % p + t) = l + (j - l) % p + t by omega] using hslice

private lemma kmerAt_injOn_majorRunPrefix {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) (hlen : p + k ≤ r - l) {a b : ℕ}
    (ha : a < p) (hb : b < p)
    (heq : kmerAt k v (l + a) (by have := hrun.isRun.le_length; rw [v.2] at this; omega) =
      kmerAt k v (l + b) (by have := hrun.isRun.le_length; rw [v.2] at this; omega)) :
    a = b := by
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this hb ha heq.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hab) (Ne.symm hne))
  have hr_le : r ≤ v.1.length := hrun.isRun.le_length
  have hpk : p ≤ k := by rw [v.2] at hr_le; omega
  have hlen_s : (v.1.slice l r).length = r - l := List.length_slice_of_le hr_le
  set s := v.1.slice l r; set d := b - a
  have hper_d : List.HasBoundedPeriod s d := by
    refine List.hasBoundedPeriod_iff_getElem.mpr ⟨by omega, by rw [hlen_s]; omega, fun m hm ↦ ?_⟩
    rw [hlen_s] at hm; set t := (m + p - a) % p
    have ht_lt : t < p := Nat.mod_lt _ hrun.isRun.pos
    have htk : t < k := ht_lt.trans_le hpk
    have hat_lt : a + t < s.length := by rw [hlen_s]; omega
    have hbt_lt : b + t < s.length := by rw [hlen_s]; omega
    have hmod_a : m % p = (a + t) % p := by
      dsimp only [t]
      rw [Nat.add_mod a _ p, Nat.mod_mod, ← Nat.add_mod, show a + (m + p - a) = m + p by omega,
        Nat.add_mod_right]
    have hmod_b : (b + t) % p = (m + d) % p := by
      calc (b + t) % p = (d + (a + t)) % p := by congr 1; omega
        _ = (d % p + (a + t) % p) % p := Nat.add_mod d (a + t) p
        _ = (d % p + m % p) % p := by rw [← hmod_a]
        _ = (m + d) % p := by rw [← Nat.add_mod, Nat.add_comm]
    have h1 :=
      hrun.isRun.hasBoundedPeriod.getElem_eq_of_mod_eq (by rw [hlen_s]; omega) hat_lt hmod_a
    have h2 : s[a + t]'hat_lt = s[b + t]'hbt_lt := by
      rw [List.getElem_slice, List.getElem_slice]
      have hg1 := getElem_kmerAt v (j := l + a) (by rw [v.2] at hr_le; omega) htk
      have hg2 := getElem_kmerAt v (j := l + b) (by rw [v.2] at hr_le; omega) htk
      have hget := congrArg (fun x : WordLen σ k ↦ x.1[t]'(by rw [x.2]; exact htk)) heq
      rw [hg1, hg2] at hget
      simpa only [show l + (a + t) = l + a + t by omega, show l + (b + t) = l + b + t by omega]
        using hget
    exact h1.trans (h2.trans (hrun.isRun.hasBoundedPeriod.getElem_eq_of_mod_eq
      hbt_lt (by rw [hlen_s]; exact hm) hmod_b))
  have hle_d : p ≤ d := hrun.isRun.isPPeriodic.1 ▸ List.minimalPeriod_le hper_d
  omega

private lemma card_filter_fin_Ico (w l m : ℕ) (hlm : l + m ≤ w + 1) :
    (Finset.univ.filter (fun j : Fin (w + 1) ↦ l ≤ j.1 ∧ j.1 < l + m)).card = m := by
  refine Finset.card_bij
    (fun j hj ↦ (⟨j.1 - l, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_fin m)
  · intro j₁ hj₁ j₂ hj₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro a _
    refine ⟨⟨l + a.1, by have := a.isLt; omega⟩, ?_, Fin.ext (Nat.add_sub_cancel_left l a.1)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Nat.le_add_right _ _, by have := a.isLt; omega⟩

/-- **Lemma `l:repeated_kmers` (iii)**: for `w ≤ k` and a major run `(l, r, p)` with
`p + k ≤ r - l`, `distinctKMers k v = w - (r - l - (p + k))`. -/
theorem distinctKMers_eq_of_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) (hlen : p + k ≤ r - l) :
    distinctKMers k v = w - (r - l - (p + k)) := by
  have hr_le : r ≤ w + k := by rw [← v.2]; exact hrun.isRun.le_length
  have hp_pos : 1 ≤ p := hrun.isRun.pos
  have h1k : 1 ≤ k := by omega
  let f : Fin (w + 1) → WordLen σ k := fun j ↦ kmerAt k v j.1 (by have := j.isLt; omega)
  let sIn : Finset (Fin (w + 1)) := Finset.univ.filter (fun j ↦ l ≤ j.1 ∧ j.1 + k ≤ r)
  let sOut : Finset (Fin (w + 1)) := Finset.univ.filter (fun j ↦ ¬ (l ≤ j.1 ∧ j.1 + k ≤ r))
  let sRep : Finset (Fin (w + 1)) := Finset.univ.filter (fun j ↦ l ≤ j.1 ∧ j.1 < l + p)
  have huniv : (Finset.univ : Finset (Fin (w + 1))) = sOut ∪ sIn := by
    ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, sOut, sIn]
    tauto
  have hdisj_idx : Disjoint sOut sIn := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hnot_out : ∀ {j₁ j₂ : Fin (w + 1)}, j₁ ∈ sOut → j₁ ≠ j₂ → f j₁ ≠ f j₂ := by
    intro j₁ j₂ hj₁ hne heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sOut] at hj₁
    change kmerAt k v j₁.1 _ = kmerAt k v j₂.1 _ at heq
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have h := mem_majorRun_of_kmerAt_eq_fin hwk hrun h12 heq; exact hj₁ ⟨h.1, by omega⟩
    · have h := mem_majorRun_of_kmerAt_eq_fin hwk hrun h21 heq.symm; exact hj₁ ⟨by omega, h.2⟩
  have hdisj_img : Disjoint (sOut.image f) (sIn.image f) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sOut, sIn] at hj₁ hj₂
    exact hnot_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩)
      (fun h : j₁ = j₂ ↦ hj₁ (h ▸ hj₂)) heq.symm
  have hinj_out : Set.InjOn f sOut := fun j₁ hj₁ j₂ _ heq ↦ by
    by_contra hne; exact hnot_out hj₁ hne heq
  have himg_in : sIn.image f = sRep.image f := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sIn, sRep]
    refine ⟨?_, fun ⟨j, ⟨hlj, hjp⟩, heq⟩ ↦ ⟨j, ⟨hlj, by omega⟩, heq⟩⟩
    rintro ⟨j, ⟨hlj, hjr⟩, rfl⟩
    have hmod_lt : (j.1 - l) % p < p := Nat.mod_lt _ hp_pos
    exact ⟨⟨l + (j.1 - l) % p, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩,
      (kmerAt_mod_eq_of_isRun hrun.isRun hlen hlj hjr).symm⟩
  have hinj_rep : Set.InjOn f sRep := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, sRep] at hj₁ hj₂
    have heq' : kmerAt k v (l + (j₁.1 - l)) (by have := j₁.isLt; omega) =
        kmerAt k v (l + (j₂.1 - l)) (by have := j₂.isLt; omega) := by
      simpa only [show l + (j₁.1 - l) = j₁.1 by omega,
        show l + (j₂.1 - l) = j₂.1 by omega] using heq
    exact Fin.ext (by
      have := kmerAt_injOn_majorRunPrefix hwk hrun hlen (by omega) (by omega) heq'; omega)
  have hcard_in : sIn.card = r - l - k + 1 := by
    have hs : sIn = Finset.univ.filter (fun j : Fin (w + 1) ↦
        l ≤ j.1 ∧ j.1 < l + (r - l - k + 1)) := by
      ext j; simp only [sIn, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    exact hs ▸ card_filter_fin_Ico w l (r - l - k + 1) (by omega)
  have hcard_out : sOut.card = w - (r - l - k) := by
    have := Finset.card_union_of_disjoint hdisj_idx
    rw [← huniv, Finset.card_univ, Fintype.card_fin] at this; omega
  rw [distinctKMers_def, kmerFinset_add_eq_image]
  change (Finset.univ.image f).card = w - (r - l - (p + k))
  rw [huniv, Finset.image_union, Finset.card_union_of_disjoint hdisj_img,
    Finset.card_image_of_injOn hinj_out, himg_in, Finset.card_image_of_injOn hinj_rep,
    hcard_out, card_filter_fin_Ico w l p (by omega)]
  omega

/-- Additive conservation form of `l:repeated_kmers` (iii):
`distinctKMers k v + (r - l) = w + p + k`. -/
theorem distinctKMers_add_length_of_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) (hlen : p + k ≤ r - l) :
    distinctKMers k v + (r - l) = w + p + k := by
  have hr_le : r ≤ w + k := by rw [← v.2]; exact hrun.isRun.le_length
  rw [distinctKMers_eq_of_isMajorRun hwk hrun hlen]; omega

/-- Range bounds `p ≤ distinctKMers k v ≤ w` for a word with a major run of length `≥ p + k`. -/
theorem period_le_distinctKMers_le_of_isMajorRun {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p)
    (hlen : p + k ≤ r - l) : p ≤ distinctKMers k v ∧ distinctKMers k v ≤ w := by
  have hr_le : r ≤ w + k := by rw [← v.2]; exact hrun.isRun.le_length
  rw [distinctKMers_eq_of_isMajorRun hwk hrun hlen]; omega

/-- **Lemma `l:repeated_kmers` (iii)** for `v ∈ repSet σ k w`:
`distinctKMers k v = w - (r - l - (p + k))`. -/
theorem distinctKMers_eq_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    (hv : v ∈ repSet σ k w) {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) :
    distinctKMers k v = w - (r - l - (p + k)) :=
  distinctKMers_eq_of_isMajorRun hwk hrun (isMajorRun_bounds_of_mem_repSet hwk hv hrun).1

/-- Bundled statement of **Lemma `l:repeated_kmers`** (`(i)`–`(iii)`) for `w ≤ k` and
`v ∈ repSet σ k w`. -/
theorem repeated_kmers_spec {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    (hv : v ∈ repSet σ k w) :
    (∃ l r p, List.IsMajorRun v.1 l r p ∧ p + k ≤ r - l ∧ 1 ≤ p ∧ p ≤ w ∧ r ≤ w + k) ∧
    (∀ l r p, List.IsMajorRun v.1 l r p →
      ∀ i j : Fin (w + 1), i < j →
        kmerAt k v i.1 (by have := i.isLt; omega) =
          kmerAt k v j.1 (by have := j.isLt; omega) → l ≤ i.1 ∧ j.1 + k ≤ r) ∧
    (∀ l r p, List.IsMajorRun v.1 l r p →
      distinctKMers k v = w - (r - l - (p + k)) ∧
        distinctKMers k v + (r - l) = w + p + k ∧
        p ≤ distinctKMers k v ∧ distinctKMers k v ≤ w) := by
  refine ⟨exists_isMajorRun_of_mem_repSet hwk hv, fun l r p hrun i j hij heq ↦
    mem_majorRun_of_kmerAt_eq_fin hwk hrun hij heq, fun l r p hrun ↦ ?_⟩
  have hlen := (isMajorRun_bounds_of_mem_repSet hwk hv hrun).1
  exact ⟨distinctKMers_eq_of_isMajorRun hwk hrun hlen,
    distinctKMers_add_length_of_isMajorRun hwk hrun hlen,
    period_le_distinctKMers_le_of_isMajorRun hwk hrun hlen⟩

/-- **Converse criterion**: any `p`-periodic slice `v.1.slice l r` with `1 ≤ p`, `r ≤ w + k`, and
`p + k ≤ r - l` forces a repeated $k$-mer (`v ∈ repSet σ k w`). -/
theorem mem_repSet_of_hasBoundedPeriod_slice {σ k w : ℕ} {v : WordLen σ (w + k)} {l r p : ℕ}
    (hr : r ≤ w + k) (hp : 1 ≤ p) (hlen : p + k ≤ r - l)
    (hper : List.HasBoundedPeriod (v.1.slice l r) p) : v ∈ repSet σ k w := by
  rw [mem_repSet_iff, hasRepeatedKMer_def]
  have hlen_s : (v.1.slice l r).length = r - l := List.length_slice_of_le (by rw [v.2]; exact hr)
  refine ⟨⟨l, by omega⟩, ⟨l + p, by omega⟩, by simp [Fin.lt_def]; omega, ?_⟩
  apply WordLen.ext_getElem; intro t ht
  rw [getElem_kmerAt v _ ht, getElem_kmerAt v _ ht]
  have hstep := hper.getElem_eq_add (i := t) (by rw [hlen_s]; omega)
  rw [List.getElem_slice, List.getElem_slice] at hstep
  simpa only [show l + p + t = l + (t + p) by omega] using hstep

/-- When `w ≤ k`, any `p`-periodic slice `v.1.slice l r` of length `r - l ≥ p + k` (`1 ≤ p`,
`r ≤ w + k`) yields `v ∈ repSet σ k w` and extends to a major run of period `p`. -/
theorem exists_isMajorRun_extending_isPPeriodic {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} {l r p : ℕ} (hr : r ≤ w + k) (hp : 1 ≤ p) (hlen : p + k ≤ r - l)
    (hper : List.IsPPeriodic (v.1.slice l r) p) :
    v ∈ repSet σ k w ∧
      ∃ l' r', l' ≤ l ∧ r ≤ r' ∧ List.IsMajorRun v.1 l' r' p ∧ p + k ≤ r' - l' := by
  have hr_len : r ≤ v.1.length := by rw [v.2]; exact hr
  have hne : v.1.slice l r ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_slice_of_le hr_len]; omega)
  obtain ⟨l', r', hl', hr', hrun⟩ := List.exists_isRun_of_isPPeriodic (by omega) hr_len hp hper
  exact ⟨mem_repSet_of_hasBoundedPeriod_slice hr hp hlen (hper.hasBoundedPeriod hne),
    l', r', hl', hr', isMajorRun_of_isRun_add_le hwk hrun (by omega), by omega⟩

/-- Equivalence between `v ∈ repSet σ k w` and existence of a `p`-periodic slice of length at
least `p + k` when `w ≤ k`. -/
theorem mem_repSet_iff_exists_isPPeriodic_slice {σ k w : ℕ} (hwk : w ≤ k)
    (v : WordLen σ (w + k)) :
    v ∈ repSet σ k w ↔
      ∃ l r p, r ≤ w + k ∧ 1 ≤ p ∧ p + k ≤ r - l ∧ List.IsPPeriodic (v.1.slice l r) p := by
  refine ⟨fun hv ↦ ?_, fun ⟨l, r, p, hr, hp, hlen, hper⟩ ↦
    (exists_isMajorRun_extending_isPPeriodic hwk hr hp hlen hper).1⟩
  obtain ⟨l, r, p, hmaj, hpk, hp1, _, hrw⟩ := exists_isMajorRun_of_mem_repSet hwk hv
  exact ⟨l, r, p, hrw, hp1, hpk, hmaj.isRun.isPPeriodic⟩

/-- Equivalence between `v ∈ repSet σ k w` and existence of a major run of length at least `p + k`
when `w ≤ k`. -/
theorem mem_repSet_iff_exists_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k)) :
    v ∈ repSet σ k w ↔ ∃ l r p, List.IsMajorRun v.1 l r p ∧ p + k ≤ r - l := by
  refine ⟨fun hv ↦ ?_, fun ⟨l, r, p, hmaj, hlen⟩ ↦
    mem_repSet_of_hasBoundedPeriod_slice (by rw [← v.2]; exact hmaj.isRun.le_length)
      hmaj.isRun.pos hlen hmaj.isRun.hasBoundedPeriod⟩
  obtain ⟨l, r, p, hmaj, hpk, _⟩ := exists_isMajorRun_of_mem_repSet hwk hv
  exact ⟨l, r, p, hmaj, hpk⟩

/-- Any run `List.IsRun v.1 l r p` with `p + k ≤ r - l` when `w ≤ k` witnesses `v ∈ repSet σ k w`
and is automatically a major run. -/
theorem isMajorRun_of_isRun_ge {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    {l r p : ℕ} (hrun : List.IsRun v.1 l r p) (hlen : p + k ≤ r - l) :
    v ∈ repSet σ k w ∧ List.IsMajorRun v.1 l r p :=
  ⟨mem_repSet_of_hasBoundedPeriod_slice (by rw [← v.2]; exact hrun.le_length) hrun.pos hlen
      hrun.hasBoundedPeriod,
    isMajorRun_of_isRun_add_le hwk hrun hlen⟩

end LemmaRepeatedKMers

section MajorRunExtractorAndSuffix

/-- Canonical triple `(l, r, p)` of the unique major run of `v ∈ repSet σ k w` when `w ≤ k`. -/
noncomputable def majorRunParams {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) : ℕ × ℕ × ℕ :=
  let h := exists_isMajorRun_of_mem_repSet hwk hv
  (Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)))

/-- Full specification of `majorRunParams hwk v hv`. -/
theorem majorRunParams_spec {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    let m := majorRunParams hwk v hv
    List.IsMajorRun v.1 m.1 m.2.1 m.2.2 ∧
      m.2.2 + k ≤ m.2.1 - m.1 ∧ 1 ≤ m.2.2 ∧ m.2.2 ≤ w ∧ m.2.1 ≤ w + k :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_isMajorRun_of_mem_repSet hwk hv)))

/-- The triple `majorRunParams hwk v hv` is a major run of `v.1`. -/
theorem majorRunParams_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    let m := majorRunParams hwk v hv; List.IsMajorRun v.1 m.1 m.2.1 m.2.2 :=
  (majorRunParams_spec hwk v hv).1

/-- Length lower bound `p + k ≤ r - l` for `majorRunParams hwk v hv`. -/
theorem majorRunParams_add_le_sub {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    (majorRunParams hwk v hv).2.2 + k ≤
      (majorRunParams hwk v hv).2.1 - (majorRunParams hwk v hv).1 :=
  (majorRunParams_spec hwk v hv).2.1

/-- Upper bound `r ≤ w + k` on the canonical major-run right endpoint. -/
theorem majorRunParams_right_le {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) : (majorRunParams hwk v hv).2.1 ≤ w + k :=
  (majorRunParams_spec hwk v hv).2.2.2.2

/-- Distinct $k$-mer formula in terms of `majorRunParams hwk v hv`. -/
theorem majorRunParams_distinctKMers {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    let m := majorRunParams hwk v hv
    distinctKMers k v = w - (m.2.1 - m.1 - (m.2.2 + k)) :=
  distinctKMers_eq_of_isMajorRun hwk (majorRunParams_isMajorRun hwk v hv)
    (majorRunParams_add_le_sub hwk v hv)

/-- Uniqueness of `majorRunParams`: any major run `(l, r, p)` of `v.1` equals
`majorRunParams hwk v hv`. -/
theorem majorRunParams_eq_of_isMajorRun {σ k w : ℕ} (hwk : w ≤ k) {v : WordLen σ (w + k)}
    (hv : v ∈ repSet σ k w) {l r p : ℕ} (hrun : List.IsMajorRun v.1 l r p) :
    majorRunParams hwk v hv = (l, r, p) := by
  obtain ⟨hl, hr, hp⟩ := List.majorRun_unique (majorRunParams_isMajorRun hwk v hv) hrun
  exact Prod.ext hl (Prod.ext hr hp)

/-- Characterization of $k$-suffix repetition for `v ∈ repSet σ k w` (`w ≤ k`): the $k$-suffix of
`v` repeats earlier in `v` iff the major run is a suffix of `v` (`r = w + k`). -/
theorem suffixRepeated_iff_majorRunRight_eq {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) :
    suffixRepeated k w v ↔ (majorRunParams hwk v hv).2.1 = w + k := by
  obtain ⟨hrun, hlen, hp1, hpw, hrw⟩ := majorRunParams_spec hwk v hv
  set m := majorRunParams hwk v hv
  constructor
  · rintro ⟨j, hj⟩
    have hmem := mem_majorRun_of_kmerAt_eq hwk hrun j.isLt (by omega) hj; omega
  · intro hr_eq
    refine ⟨⟨w - m.2.2, by omega⟩, ?_⟩
    apply WordLen.ext_getElem; intro t ht
    rw [getElem_kmerAt v _ ht, getElem_kmerAt v _ ht]
    have hlen_s : (v.1.slice m.1 m.2.1).length = m.2.1 - m.1 :=
      List.length_slice_of_le hrun.isRun.le_length
    have hstep := hrun.isRun.hasBoundedPeriod.getElem_eq_add
      (i := w - m.2.2 - m.1 + t) (by rw [hlen_s]; omega)
    rw [List.getElem_slice, List.getElem_slice] at hstep
    simpa only [show m.1 + (w - m.2.2 - m.1 + t) = w - m.2.2 + t by omega,
      show m.1 + (w - m.2.2 - m.1 + t + m.2.2) = w + t by omega] using hstep

/-- Complement of `suffixRepeated_iff_majorRunRight_eq`: `hasUniqueSuffixKMer k w v ↔ r < w + k`. -/
theorem hasUniqueSuffixKMer_iff_majorRunRight_lt {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) :
    hasUniqueSuffixKMer k w v ↔ (majorRunParams hwk v hv).2.1 < w + k := by
  have hrw := majorRunParams_right_le hwk v hv
  rw [hasUniqueSuffixKMer_def, suffixRepeated_iff_majorRunRight_eq hwk hv]; omega

/-- Exact gamechanger probability $P_{\sigma, k}(v)$ for `v ∈ repSet σ k w` (`w ≤ k`) in terms of
whether the major run reaches the right boundary `w + k`. -/
theorem probGamechanger_eq_of_mem_repSet {σ k w : ℕ} (hwk : w ≤ k)
    {v : WordLen σ (w + k)} (hv : v ∈ repSet σ k w) :
    probGamechanger σ k w v =
      (if (majorRunParams hwk v hv).2.1 < w + k then (2 : ℚ) else 1) / (distinctKMers k v : ℚ) := by
  rw [probGamechanger_eq_ite_div (one_le_w_of_mem_repSet hv) v]
  have hiff := hasUniqueSuffixKMer_iff_majorRunRight_lt hwk hv
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

end MajorRunExtractorAndSuffix

section CanonicalDecompositionAndBoundaries

/-- Boundary-mismatch characterization of a positional run inside `u₁ ++ x ++ u₂` where `x` is
`p`-periodic (`0 < p`). -/
theorem isRun_append_iff {α : Type*} {u₁ x u₂ : List α} {p : ℕ} (hp : 0 < p)
    (hx : List.IsPPeriodic x p) :
    List.IsRun (u₁ ++ x ++ u₂) u₁.length (u₁.length + x.length) p ↔
      (∀ h₁ : 0 < u₁.length, u₁[u₁.length - 1] ≠ x[p - 1]'(by have := hx.le_half_length; omega)) ∧
      (∀ h₂ : 0 < u₂.length, x[x.length - p]'(by have := hx.le_half_length; omega) ≠ u₂[0]) := by
  have h2p := hx.le_half_length
  have hslice : (u₁ ++ x ++ u₂).slice u₁.length (u₁.length + x.length) = x := by
    rw [List.slice_def, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]
  have hlen : (u₁ ++ x ++ u₂).length = u₁.length + x.length + u₂.length := by
    simp [List.length_append, Nat.add_assoc]
  have hget : (∀ h₁ : 0 < u₁.length,
        (u₁ ++ x ++ u₂)[u₁.length - 1]'(by rw [hlen]; omega) = u₁[u₁.length - 1] ∧
        ∀ hi : u₁.length - 1 + p < (u₁ ++ x ++ u₂).length,
          (u₁ ++ x ++ u₂)[u₁.length - 1 + p]'hi = x[p - 1]'(by omega)) ∧
      ∀ hr : u₁.length + x.length < (u₁ ++ x ++ u₂).length,
        (u₁ ++ x ++ u₂)[u₁.length + x.length - p]'(by rw [hlen]; omega) =
            x[x.length - p]'(by omega) ∧
          (u₁ ++ x ++ u₂)[u₁.length + x.length]'hr = u₂[0]'(by rw [hlen] at hr; omega) := by
    refine ⟨fun h₁ ↦ ⟨by rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by omega)], fun _ ↦ ?_⟩, fun hr ↦ ⟨?_, ?_⟩⟩
    · simp only [show u₁.length - 1 + p = u₁.length + (p - 1) by omega]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]; simp
    · simp only [show u₁.length + x.length - p = u₁.length + (x.length - p) by omega]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]; simp
    · rw [List.getElem_append_right (by simp)]; simp [List.length_append]
  rw [List.isRun_iff_boundary_mismatch, hslice]
  refine ⟨fun ⟨_, _, _, _, hL, hR⟩ ↦ ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩,
    fun ⟨hL, hR⟩ ↦ ⟨Nat.le_add_right _ _, by rw [hlen]; omega, hp, hx,
      fun hl hi ↦ by rw [(hget.1 hl).1, (hget.1 hl).2 hi]; exact hL hl,
      fun hr ↦ by rw [(hget.2 hr).1, (hget.2 hr).2]; exact hR (by rw [hlen] at hr; omega)⟩⟩
  · have := hL h₁ (by rw [hlen]; omega); rwa [(hget.1 h₁).1, (hget.1 h₁).2 _] at this
  · have hr : u₁.length + x.length < (u₁ ++ x ++ u₂).length := by rw [hlen]; omega
    have := hR hr; rwa [(hget.2 hr).1, (hget.2 hr).2] at this

/-- Major-run characterization inside `u₁ ++ x ++ u₂` when `x` is `p`-periodic (`0 < p`). -/
theorem isMajorRun_append_iff {α : Type*} {u₁ x u₂ : List α} {p : ℕ} (hp : 0 < p)
    (hx : List.IsPPeriodic x p) :
    List.IsMajorRun (u₁ ++ x ++ u₂) u₁.length (u₁.length + x.length) p ↔
      (∀ h₁ : 0 < u₁.length, u₁[u₁.length - 1] ≠ x[p - 1]'(by have := hx.le_half_length; omega)) ∧
      (∀ h₂ : 0 < u₂.length, x[x.length - p]'(by have := hx.le_half_length; omega) ≠ u₂[0]) ∧
      u₁.length + u₂.length + 2 * p ≤ x.length := by
  rw [List.isMajorRun_iff, isRun_append_iff hp hx]
  have hlen : (u₁ ++ x ++ u₂).length = u₁.length + x.length + u₂.length := by
    simp [List.length_append, Nat.add_assoc]
  rw [hlen, Nat.add_sub_cancel_left]
  exact ⟨fun ⟨⟨hL, hR⟩, hi⟩ ↦ ⟨hL, hR, by omega⟩, fun ⟨hL, hR, hi⟩ ↦ ⟨⟨hL, hR⟩, by omega⟩⟩

/-- Four-part decomposition `v.1 = v₁ ++ v₂ ++ v₃ ++ v₄` around any major run `(l, r, p)` with
`p + k ≤ r - l`, together with piece lengths, primitivity of `v₃`, and `p`-periodicity of
`v₂ ++ v₃`. -/
theorem majorRun_slice_decomp {σ k w : ℕ} {v : WordLen σ (w + k)} {l r p : ℕ}
    (hrun : List.IsMajorRun v.1 l r p) (hlen : p + k ≤ r - l) :
    let v₁ := v.1.slice 0 l
    let v₂ := v.1.slice l (r - p)
    let v₃ := v.1.slice (r - p) r
    let v₄ := v.1.slice r (w + k)
    v₁ ++ v₂ ++ v₃ ++ v₄ = v.1 ∧ v₁.length = l ∧ v₂.length = r - l - p ∧
      v₃.length = p ∧ v₄.length = w + k - r ∧ k ≤ v₂.length ∧
      v₂ ++ v₃ = v.1.slice l r ∧ v₃.IsPrimitive ∧ List.IsPPeriodic (v₂ ++ v₃) p := by
  have hr_len := hrun.isRun.le_length; have h2p := hrun.isRun.two_mul_le; have hlr := hrun.isRun.le
  have hrw : r ≤ w + k := v.2 ▸ hr_len
  have hmid : v.1.slice l (r - p) ++ v.1.slice (r - p) r = v.1.slice l r :=
    (List.slice_eq_append v.1 (by omega) (Nat.sub_le r p)).symm
  have hfull : v.1.slice 0 l ++ v.1.slice l r ++ v.1.slice r (w + k) = v.1 := by
    rw [← List.slice_eq_append v.1 (Nat.zero_le l) hlr,
      ← List.slice_eq_append v.1 (Nat.zero_le r) hrw]; simp [v.2]
  refine ⟨by simpa [List.append_assoc, hmid] using hfull,
    List.length_slice_of_le (by rw [v.2]; omega),
    by rw [List.length_slice_of_le (Nat.sub_le r p |>.trans hr_len)]; omega,
    by rw [List.length_slice_of_le hr_len]; omega, List.length_slice_of_le (by rw [v.2]),
    by rw [List.length_slice_of_le (Nat.sub_le r p |>.trans hr_len)]; omega,
    hmid, hrun.isRun.isPrimitive_slice_suffix, by rw [hmid]; exact hrun.isRun.isPPeriodic⟩

private lemma majorRun_prefix_unique_from {α : Type*} {v : List α} {l r p a : ℕ}
    (hrun : List.IsRun v l r p) (hla : l ≤ a) (hap : p ≤ r - a) {u : List α}
    (hu_len : u.length = r - a - p) (hu_per : List.HasBoundedPeriod (u ++ v.slice (r - p) r) p) :
    u = v.slice a (r - p) := by
  have hr_len := hrun.le_length; have hp := hrun.pos
  have hmid : v.slice a (r - p) ++ v.slice (r - p) r = v.slice a r :=
    (List.slice_eq_append v (by omega) (Nat.sub_le r p)).symm
  have hv_per := hrun.hasBoundedPeriod.infix (List.slice_infix_slice v hla le_rfl)
    (by rw [List.length_slice_of_le hr_len]; omega)
  have hv3_len : (v.slice (r - p) r).length = p := by
    rw [List.length_slice_of_le hr_len]; have := hrun.two_mul_le; omega
  have hva_len : (v.slice a (r - p)).length = r - a - p := by
    rw [List.length_slice_of_le (Nat.sub_le r p |>.trans hr_len)]; omega
  have hlen_eq : (u ++ v.slice (r - p) r).length = (v.slice a r).length := by
    rw [List.length_append, hu_len, hv3_len, List.length_slice_of_le hr_len]; omega
  have hdrop_eq : (u ++ v.slice (r - p) r).drop ((u ++ v.slice (r - p) r).length - p) =
      (v.slice a r).drop ((v.slice a r).length - p) := by
    rw [List.length_append, hu_len, hv3_len, show r - a - p + p - p = u.length by omega,
      List.drop_left, ← hmid, List.length_append, hva_len, hv3_len,
      show r - a - p + p - p = (v.slice a (r - p)).length by omega, List.drop_left]
  have happ_eq := hu_per.eq_of_drop_sub_eq hv_per hlen_eq hdrop_eq
  rw [← hmid] at happ_eq; exact List.append_cancel_right happ_eq

/-- Unique determination of `v₂ = v.slice l (r - p)` from `v₃ = v.slice (r - p) r`, length
`r - l - p`, and bounded period `p`. -/
theorem majorRun_v2_unique {α : Type*} {v : List α} {l r p : ℕ} (hrun : List.IsRun v l r p)
    {u : List α} (hu_len : u.length = r - l - p)
    (hu_per : List.HasBoundedPeriod (u ++ v.slice (r - p) r) p) : u = v.slice l (r - p) :=
  majorRun_prefix_unique_from hrun le_rfl (by have := hrun.two_mul_le; omega) hu_len hu_per

/-- Unique determination of the `k`-length slice `v.slice (r - p - k) (r - p)` preceding
`v₃ = v.slice (r - p) r` inside the major run. -/
theorem majorRun_k_core_unique {α : Type*} {v : List α} {l r p k : ℕ}
    (hrun : List.IsRun v l r p) (hlen : p + k ≤ r - l) {u : List α} (hu_len : u.length = k)
    (hu_per : List.HasBoundedPeriod (u ++ v.slice (r - p) r) p) :
    u = v.slice (r - p - k) (r - p) := by
  have hlr := hrun.le
  exact majorRun_prefix_unique_from hrun (by omega) (by omega) (by omega) hu_per

/-- Left boundary mismatch of a run `List.IsRun v l r p` with `0 < l` expressed via
`v₁ = v.slice 0 l` and `x = v.slice l r`. -/
theorem majorRun_left_mismatch {α : Type*} {v : List α} {l r p : ℕ}
    (hrun : List.IsRun v l r p) (hl : 0 < l) :
    (v.slice 0 l)[l - 1]'(by rw [List.length_slice_of_le (hrun.le.trans hrun.le_length)]; omega) ≠
      (v.slice l r)[p - 1]'(by
        rw [List.length_slice_of_le hrun.le_length]; have := hrun.two_mul_le; have := hrun.pos
        omega) := by
  have hp := hrun.pos; have hneq := hrun.left_mismatch hl
  rw [List.getElem_slice, List.getElem_slice]
  simpa only [Nat.zero_add, show l + (p - 1) = l - 1 + p by omega] using hneq

/-- Right boundary mismatch of a run `List.IsRun v l r p` with `r < v.length` expressed via
`v₃ = v.slice (r - p) r` and `v₄ = v.slice r v.length`. -/
theorem majorRun_right_mismatch {α : Type*} {v : List α} {l r p : ℕ}
    (hrun : List.IsRun v l r p) (hr : r < v.length) :
    (v.slice (r - p) r)[0]'(by
      rw [List.length_slice_of_le hrun.le_length]; have := hrun.two_mul_le; have := hrun.pos
      omega) ≠ (v.slice r v.length)[0]'(by rw [List.length_slice_of_le le_rfl]; omega) := by
  have hneq := hrun.right_mismatch hr; have h2p := hrun.two_mul_le; have hlr := hrun.le
  rw [List.getElem_slice, List.getElem_slice]
  simpa only [Nat.add_zero, show r - p + 0 = r - p by omega] using hneq

/-- Canonical four-part decomposition and boundary-mismatch package for `majorRunParams hwk v hv`.
-/
theorem majorRunParams_decomp {σ k w : ℕ} (hwk : w ≤ k) (v : WordLen σ (w + k))
    (hv : v ∈ repSet σ k w) :
    let m := majorRunParams hwk v hv
    let v₁ := v.1.slice 0 m.1
    let v₂ := v.1.slice m.1 (m.2.1 - m.2.2)
    let v₃ := v.1.slice (m.2.1 - m.2.2) m.2.1
    let v₄ := v.1.slice m.2.1 (w + k)
    v₁ ++ v₂ ++ v₃ ++ v₄ = v.1 ∧ v₁.length = m.1 ∧ v₂.length = m.2.1 - m.1 - m.2.2 ∧
      v₃.length = m.2.2 ∧ v₄.length = w + k - m.2.1 ∧ k ≤ v₂.length ∧
      v₃.IsPrimitive ∧ List.IsPPeriodic (v₂ ++ v₃) m.2.2 ∧
      (0 < m.1 → ∀ (h1 : m.1 - 1 < v₁.length) (h2 : m.2.2 - 1 < (v₂ ++ v₃).length),
        v₁[m.1 - 1]'h1 ≠ (v₂ ++ v₃)[m.2.2 - 1]'h2) ∧
      (m.2.1 < w + k → ∀ (h3 : 0 < v₃.length) (h4 : 0 < v₄.length),
        v₃[0]'h3 ≠ v₄[0]'h4) := by
  obtain ⟨hmaj, hlen, _, _, _⟩ := majorRunParams_spec hwk v hv
  obtain ⟨hcat, hl1, hl2, hl3, hl4, hk2, hmid, hprim, hper⟩ := majorRun_slice_decomp hmaj hlen
  refine ⟨hcat, hl1, hl2, hl3, hl4, hk2, hprim, hper,
    fun hl _ _ ↦ by simpa only [hmid] using majorRun_left_mismatch hmaj.isRun hl,
    fun hr _ _ ↦ by
      simpa only [v.2] using majorRun_right_mismatch hmaj.isRun (by rw [v.2]; exact hr)⟩

end CanonicalDecompositionAndBoundaries

section Witnesses

/-- Concrete binary witness (`σ = 2, k = 3, w = 2`) where the major run `[0, 1, 0, 1, 0]` spans
the full word (`r = w + k`), verifying `l:repeated_kmers` and `suffixRepeated_iff_majorRunRight_eq`.
-/
theorem majorRuns_fin2_witness_suffixRep :
    let v : WordLen 2 (2 + 3) := ⟨[0, 1, 0, 1, 0], rfl⟩
    ∃ hv : v ∈ repSet 2 3 2, majorRunParams (by omega) v hv = (0, 5, 2) ∧
      distinctKMers 3 v = 2 ∧ suffixRepeated 3 2 v ∧
      (majorRunParams (by omega) v hv).2.1 = 2 + 3 ∧ probGamechanger 2 3 2 v = 1 / 2 := by
  let v : WordLen 2 (2 + 3) := ⟨[0, 1, 0, 1, 0], rfl⟩
  have hv : v ∈ repSet 2 3 2 :=
    (mem_repSet_iff v).mpr ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by ext1; decide⟩
  have hpar : majorRunParams (by omega) v hv = (0, 5, 2) :=
    majorRunParams_eq_of_isMajorRun (by omega) hv (by decide)
  have hd : distinctKMers 3 v = 2 := by
    rw [majorRunParams_distinctKMers (by omega) v hv, hpar]; decide
  have hs : suffixRepeated 3 2 v := by rw [suffixRepeated_iff_majorRunRight_eq (by omega) hv, hpar]
  exact ⟨hv, hpar, hd, hs, by rw [hpar],
    by rw [probGamechanger_eq_of_suffixRepeated hs, hd]; norm_num⟩

/-- Concrete binary witness (`σ = 2, k = 3, w = 3`) with strictly interior major run `[1, 1, 1, 1]`
(`l = 1 > 0`, `r = 5 < 6`), verifying boundary mismatches and `hasUniqueSuffixKMer`. -/
theorem majorRuns_fin2_witness_interior :
    let v : WordLen 2 (3 + 3) := ⟨[0, 1, 1, 1, 1, 0], rfl⟩
    ∃ hv : v ∈ repSet 2 3 3, majorRunParams (by omega) v hv = (1, 5, 1) ∧
      distinctKMers 3 v = 3 ∧ hasUniqueSuffixKMer 3 3 v ∧
      (majorRunParams (by omega) v hv).2.1 < 3 + 3 ∧ probGamechanger 2 3 3 v = 2 / 3 := by
  let v : WordLen 2 (3 + 3) := ⟨[0, 1, 1, 1, 1, 0], rfl⟩
  have hv : v ∈ repSet 2 3 3 :=
    (mem_repSet_iff v).mpr ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by ext1; decide⟩
  have hpar : majorRunParams (by omega) v hv = (1, 5, 1) :=
    majorRunParams_eq_of_isMajorRun (by omega) hv (by decide)
  have hd : distinctKMers 3 v = 3 := by
    rw [majorRunParams_distinctKMers (by omega) v hv, hpar]; decide
  have hu : hasUniqueSuffixKMer 3 3 v := by
    rw [hasUniqueSuffixKMer_iff_majorRunRight_lt (by omega) hv, hpar]; decide
  exact ⟨hv, hpar, hd, hu, by rw [hpar]; decide,
    by rw [probGamechanger_eq_of_hasUniqueSuffixKMer (by omega) hu, hd]; norm_num⟩

/-- Concrete binary witness (`σ = 2, k = 3, w = 3`) with excess run length `r - l = 6 > 2 + 3`,
verifying `distinctKMers 3 v = 3 - (6 - 0 - (2 + 3)) = 2`. -/
theorem majorRuns_fin2_witness_extraOverlap :
    let v : WordLen 2 (3 + 3) := ⟨[0, 1, 0, 1, 0, 1], rfl⟩
    ∃ hv : v ∈ repSet 2 3 3, majorRunParams (by omega) v hv = (0, 6, 2) ∧
      distinctKMers 3 v = 2 ∧ suffixRepeated 3 3 v := by
  let v : WordLen 2 (3 + 3) := ⟨[0, 1, 0, 1, 0, 1], rfl⟩
  have hv : v ∈ repSet 2 3 3 :=
    (mem_repSet_iff v).mpr ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by ext1; decide⟩
  have hpar : majorRunParams (by omega) v hv = (0, 6, 2) :=
    majorRunParams_eq_of_isMajorRun (by omega) hv (by decide)
  exact ⟨hv, hpar, by rw [majorRunParams_distinctKMers (by omega) v hv, hpar]; decide,
    by rw [suffixRepeated_iff_majorRunRight_eq (by omega) hv, hpar]⟩

end Witnesses

end Papers.arxiv_2410_16968
