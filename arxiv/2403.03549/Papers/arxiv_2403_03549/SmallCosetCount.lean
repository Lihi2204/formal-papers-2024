module

public import PaperLib.Combinatorics.Additive.RestrictedSumset.Basic
public import Mathlib.Order.Interval.Finset.Fin

import PaperLib.Combinatorics.Additive.RestrictedSumset.PrimeField
import Mathlib.Tactic.Linarith

/-!
# Small Coset Count Regime (`m ≤ k`) for Restricted Sumsets

This module formalizes the unconditional combinatorial, coset-partition, and quadratic-inequality
machinery for the small-coset-count regime `m ≤ k` in the proof of the restricted sumset lower
bound in finite abelian groups (`main.tex`, Section 2,
lines 264–471):

1. **Water-filling multiplicity decomposition
   (`Papers.arxiv_2403_03549.exists_water_filling_multiplicities`)**:
   given `1 ≤ m ≤ k` and a nonincreasing sequence `s : Fin m → ℕ` of positive fiber sizes with
   `k + 1 ≤ ∑ i, s i`, constructs multiplicities `n : Fin m → ℕ` and interval endpoints
   `r ≤ t` in `Fin m` summing to `k + 1` and equalizing the slacks `s i - n i` up to a unit step
   across `r`.
2. **Perturbed multiplicities (`Papers.arxiv_2403_03549.perturbedMult`)**:
   adjusts `n` along any subset `I ⊆ Finset.Iic t` of cardinality `t.val - r.val + 1`, preserving
   positivity, upper bounds `s i`, total sum `k + 1`, and shifting the weighted coset combination
   by `- ∑ i ∈ Finset.Icc r t, a i + ∑ i ∈ I, a i`
   (`Papers.arxiv_2403_03549.perturbedMult_update_sum_nsmul`,
   `Papers.arxiv_2403_03549.nonempty_sum_subsumSet_perturbedMult`).
3. **Unconditional fiber-sum and coset-partition bounds
   (`Papers.arxiv_2403_03549.card_fiber_subsumSet_sum_ge_min_minFac`,
   `Papers.arxiv_2403_03549.fiber_quadratic_sum_eq`,
   `Papers.arxiv_2403_03549.minFac_le_or_sum_fiber_add_le_card_subsumSet`)**:
   bounds each fiber sumset `U j` inside `H` via the iterated Cauchy–Davenport inequality and
   establishes that `#(A.val.subsumSet k)` is bounded below either by `(Fintype.card G).minFac` or
   by `(∑ j, #(U j)) + (t.val - r.val + 1) * r.val` using the Dias da Silva–Hamidoune theorem in
   the prime-order quotient `G ⧸ H`.
4. **Quadratic water-filling inequality (`Papers.arxiv_2403_03549.water_filling_quadratic_le`)**:
   proves the `ℤ`-valued quadratic lower bound matching `k * cardA - k ^ 2 + 1` via pairwise
   Lagrange identities and the water-filling slack relations.

## Main declarations

- `Papers.arxiv_2403_03549.exists_water_filling_multiplicities`: water-filling multiplicity tuple
  `n : Fin m → ℕ` and threshold indices `r ≤ t : Fin m` for `m ≤ k`.
- `Papers.arxiv_2403_03549.perturbedMult`, `Papers.arxiv_2403_03549.perturbedMult_def`,
  `Papers.arxiv_2403_03549.perturbedMult_Icc`,
  `Papers.arxiv_2403_03549.one_le_perturbedMult`, `Papers.arxiv_2403_03549.perturbedMult_le`,
  `Papers.arxiv_2403_03549.sum_perturbedMult_eq`:
  perturbed multiplicity tuple `n_{i, I}` associated with `I : Finset (Fin m)` and its basic bounds
  and sum invariance.
- `Papers.arxiv_2403_03549.perturbedMult_update_sum_nsmul`: sum, fiber-capacity bound, and
  group-combination identity for
  `Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1)`.
- `Papers.arxiv_2403_03549.nonempty_sum_subsumSet_perturbedMult`: nonemptiness of the perturbed
  fiber sumset in `H`.
- `Papers.arxiv_2403_03549.card_fiber_subsumSet_sum_ge_min_minFac`: iterated Cauchy–Davenport
  lower bound on the fiber sumset `U j` in `H`.
- `Papers.arxiv_2403_03549.fiber_quadratic_sum_eq`: algebraic simplification of the summed fiber
  lower bound at `j`.
- `Papers.arxiv_2403_03549.minFac_le_or_sum_fiber_add_le_card_subsumSet`: unconditional
  coset-partition dichotomy bounding `#(A.val.subsumSet k)` in the `m ≤ k` regime.
- `Papers.arxiv_2403_03549.water_filling_quadratic_le`: `ℤ`-valued quadratic inequality for
  water-filling multiplicities.

## Source correspondence

- `main.tex` (`arXiv:2403.03549v1`, Section 2, lines 264–471):
  - `\label{HleqAt-2}`, `\label{AiniAjnj}`:
    `Papers.arxiv_2403_03549.exists_water_filling_multiplicities`.
  - `\label{bjInj}`: `Papers.arxiv_2403_03549.perturbedMult`,
    `Papers.arxiv_2403_03549.perturbedMult_update_sum_nsmul`.
  - `\label{SnI}`: `Papers.arxiv_2403_03549.nonempty_sum_subsumSet_perturbedMult`.
  - `\label{Uj}`: `Papers.arxiv_2403_03549.card_fiber_subsumSet_sum_ge_min_minFac`,
    `Papers.arxiv_2403_03549.fiber_quadratic_sum_eq`.
  - `\label{kAUj}` and lines 467–470:
    `Papers.arxiv_2403_03549.minFac_le_or_sum_fiber_add_le_card_subsumSet`.
  - `\label{mniAi}`, `\label{ninjAiAj}`: `Papers.arxiv_2403_03549.water_filling_quadratic_le`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2403_03549

open Finset

/-! ### Water-filling multiplicity decomposition -/

/-- **Water-filling multiplicity decomposition**: given `1 ≤ m ≤ k` and a nonincreasing tuple
`s : Fin m → ℕ` of positive integers satisfying `k + 1 ≤ ∑ i, s i`, there exist multiplicities
`n : Fin m → ℕ` and indices `r, t : Fin m` with `r ≤ t` such that `∑ i, n i = k + 1`, `n i = 1` for
`t < i`, `2 ≤ n i` for `r ≤ i ≤ t`, `n i ≤ s i` for `r ≤ i`, `n i + 1 ≤ s i` for `i < r`, the
slacks `s i - n i` are constant on `i < r` and on `r ≤ i ≤ t` with unit step across `r`, and
`s j - n j ≤ s i - n i` whenever `i ≤ t < j`. -/
theorem exists_water_filling_multiplicities {m k : ℕ} (hm_pos : 1 ≤ m) (hmk : m ≤ k)
    {s : Fin m → ℕ} (hs_pos : ∀ i, 1 ≤ s i) (hs_anti : ∀ i j, i ≤ j → s j ≤ s i)
    (hsum_s : k + 1 ≤ ∑ i : Fin m, s i) :
    ∃ (n : Fin m → ℕ) (r t : Fin m),
      r ≤ t ∧
      ∑ i : Fin m, n i = k + 1 ∧
      (∀ i, 1 ≤ n i) ∧
      (∀ i, t < i → n i = 1) ∧
      (∀ i, r ≤ i → i ≤ t → 2 ≤ n i) ∧
      (∀ i, r ≤ i → n i ≤ s i) ∧
      (∀ i, i < r → n i + 1 ≤ s i) ∧
      (∀ i j, i < r → r ≤ j → j ≤ t → s i - n i = s j - n j + 1) ∧
      (∀ i j, i < r → j < r → s i - n i = s j - n j) ∧
      (∀ i j, r ≤ i → i ≤ t → r ≤ j → j ≤ t → s i - n i = s j - n j) ∧
      (∀ i j, i ≤ t → t < j → s j - n j ≤ s i - n i) := by
  classical
  let g : ℕ → ℕ := fun c ↦ ∑ i : Fin m, max 1 (s i - c)
  have hg0 : k + 1 ≤ g 0 := by
    have h0 : g 0 = ∑ i : Fin m, s i :=
      sum_congr rfl fun i _ ↦ by have := hs_pos i; omega
    omega
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have htop : g (s i₀) ≤ k := by
    have h1 : g (s i₀) = m := by
      calc
        g (s i₀) = ∑ _i : Fin m, 1 := by
          refine sum_congr rfl fun i _ ↦ ?_
          have hle : s i ≤ s i₀ := hs_anti i₀ i (Fin.le_def.mpr (Nat.zero_le i.val))
          omega
        _ = m := by simp
    omega
  have hex : ∃ c, g c ≤ k := ⟨s i₀, htop⟩
  let c : ℕ := Nat.find hex
  have hgc_le : g c ≤ k := Nat.find_spec hex
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0] at hgc_le
    omega
  have hgc_prev : k + 1 ≤ g (c - 1) := by
    have hnot : ¬ g (c - 1) ≤ k := Nat.find_min hex (by omega)
    omega
  let S : Finset (Fin m) := univ.filter (fun i ↦ c < s i)
  have hstep_pt : ∀ i : Fin m,
      max 1 (s i - (c - 1)) = max 1 (s i - c) + if c < s i then 1 else 0 := by
    intro i
    split_ifs <;> omega
  have hg_diff : g (c - 1) = g c + #S := by
    calc
      g (c - 1) = ∑ i : Fin m, (max 1 (s i - c) + if c < s i then 1 else 0) :=
        sum_congr rfl fun i _ ↦ hstep_pt i
      _ = g c + ∑ i : Fin m, (if c < s i then 1 else 0) := sum_add_distrib
      _ = g c + #S := by
        congr 1
        simp [S]
  have hS_ne : S.Nonempty := card_pos.mp (by omega)
  let t : Fin m := S.max' hS_ne
  have hct : c < s t := (mem_filter.mp (max'_mem S hS_ne)).2
  have hS_eq : S = Iic t := by
    ext i
    simp only [S, mem_filter, mem_univ, true_and, mem_Iic]
    refine ⟨fun hi ↦ le_max' S i (mem_filter.mpr ⟨mem_univ i, hi⟩), fun hit ↦ ?_⟩
    exact lt_of_lt_of_le hct (hs_anti i t hit)
  have hcard_S : #S = t.val + 1 := by rw [hS_eq, Fin.card_Iic]
  let q : ℕ := k + 1 - g c
  have hq_pos : 1 ≤ q := by omega
  have hq_le : q ≤ t.val + 1 := by omega
  let r : Fin m := ⟨t.val + 1 - q, by omega⟩
  have hrt : r ≤ t := Fin.le_def.mpr (by change t.val + 1 - q ≤ t.val; omega)
  let n : Fin m → ℕ := fun i ↦ max 1 (s i - c) + if r ≤ i ∧ i ≤ t then 1 else 0
  have hc_iff : ∀ i : Fin m, c < s i ↔ i ≤ t := by
    intro i
    have h := Finset.ext_iff.mp hS_eq i
    simpa [S] using h
  have hn_lt_r : ∀ i : Fin m, i < r → n i = s i - c ∧ c < s i := by
    intro i hir
    have hcs : c < s i := (hc_iff i).mpr (hir.le.trans hrt)
    have hnot : ¬ (r ≤ i ∧ i ≤ t) := fun h ↦ not_lt_of_ge h.1 hir
    refine ⟨?_, hcs⟩
    dsimp only [n]
    rw [ite_eq_right hnot]
    omega
  have hn_mid : ∀ i : Fin m, r ≤ i → i ≤ t → n i = s i - c + 1 ∧ c < s i := by
    intro i hri hit
    have hcs : c < s i := (hc_iff i).mpr hit
    refine ⟨?_, hcs⟩
    dsimp only [n]
    rw [ite_eq_left ⟨hri, hit⟩]
    omega
  have hn_gt_t : ∀ i : Fin m, t < i → n i = 1 ∧ s i ≤ c := by
    intro i hti
    have hle_c : s i ≤ c := not_lt.mp (mt (hc_iff i).mp (not_le_of_gt hti))
    have hnot : ¬ (r ≤ i ∧ i ≤ t) := fun h ↦ not_lt_of_ge h.2 hti
    refine ⟨?_, hle_c⟩
    dsimp only [n]
    rw [ite_eq_right hnot]
    omega
  have hn_sum : ∑ i : Fin m, n i = k + 1 := by
    have hsum_ite : ∑ i : Fin m, (if r ≤ i ∧ i ≤ t then 1 else 0) = #(Icc r t) := by
      have hfilt : univ.filter (fun i : Fin m ↦ r ≤ i ∧ i ≤ t) = Icc r t := by
        ext i
        simp
      rw [← hfilt]
      simp
    have hcard_Icc : #(Icc r t) = q := by
      rw [Fin.card_Icc]
      have hr_val : r.val = t.val + 1 - q := rfl
      omega
    calc
      ∑ i : Fin m, n i = g c + ∑ i : Fin m, (if r ≤ i ∧ i ≤ t then 1 else 0) := sum_add_distrib
      _ = g c + q := by rw [hsum_ite, hcard_Icc]
      _ = k + 1 := by omega
  refine ⟨n, r, t, hrt, hn_sum, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [n]
    omega
  · exact fun i hti ↦ (hn_gt_t i hti).1
  · intro i hri hit
    obtain ⟨hni, hcs⟩ := hn_mid i hri hit
    omega
  · intro i hri
    rcases le_or_gt i t with hit | hti
    · obtain ⟨hni, hcs⟩ := hn_mid i hri hit
      omega
    · rw [(hn_gt_t i hti).1]
      exact hs_pos i
  · intro i hir
    obtain ⟨hni, hcs⟩ := hn_lt_r i hir
    omega
  · intro i j hir hrj hjt
    obtain ⟨hni, hcsi⟩ := hn_lt_r i hir
    obtain ⟨hnj, hcsj⟩ := hn_mid j hrj hjt
    omega
  · intro i j hir hjr
    obtain ⟨hni, hcsi⟩ := hn_lt_r i hir
    obtain ⟨hnj, hcsj⟩ := hn_lt_r j hjr
    omega
  · intro i j hri hit hrj hjt
    obtain ⟨hni, hcsi⟩ := hn_mid i hri hit
    obtain ⟨hnj, hcsj⟩ := hn_mid j hrj hjt
    omega
  · intro i j hit htj
    obtain ⟨hnj, hcsj⟩ := hn_gt_t j htj
    have hsj_pos : 1 ≤ s j := hs_pos j
    rcases lt_or_ge i r with hir | hri
    · obtain ⟨hni, hcsi⟩ := hn_lt_r i hir
      omega
    · obtain ⟨hni, hcsi⟩ := hn_mid i hri hit
      omega

/-! ### Perturbed multiplicities -/

/-- Given interval endpoints `r, t : Fin m`, baseline multiplicities `n : Fin m → ℕ`, and a subset
`I : Finset (Fin m)`, the perturbed multiplicity decreases `n i` by `1` on `[r, t] \ I`, increases
`n i` by `1` on `I \ [r, t]`, and leaves `n i` unchanged elsewhere. -/
def perturbedMult {m : ℕ} (r t : Fin m) (n : Fin m → ℕ) (I : Finset (Fin m)) (i : Fin m) : ℕ :=
  if r ≤ i ∧ i ≤ t ∧ i ∉ I then n i - 1
  else if i ∈ I ∧ ¬ (r ≤ i ∧ i ≤ t) then n i + 1
  else n i

/-- Unfolding identity for `Papers.arxiv_2403_03549.perturbedMult`. -/
lemma perturbedMult_def {m : ℕ} (r t : Fin m) (n : Fin m → ℕ) (I : Finset (Fin m)) (i : Fin m) :
    perturbedMult r t n I i =
      if r ≤ i ∧ i ≤ t ∧ i ∉ I then n i - 1
      else if i ∈ I ∧ ¬ (r ≤ i ∧ i ≤ t) then n i + 1
      else n i := by
  dsimp only [perturbedMult]

/-- Perturbing `n` along the baseline interval `Finset.Icc r t` leaves `n` unchanged. -/
@[simp, grind =]
lemma perturbedMult_Icc {m : ℕ} (r t : Fin m) (n : Fin m → ℕ) (i : Fin m) :
    perturbedMult r t n (Icc r t) i = n i := by
  by_cases hmid : r ≤ i ∧ i ≤ t <;> simp [perturbedMult, mem_Icc, hmid]

private lemma cast_perturbedMult {m : ℕ} {r t : Fin m} {n : Fin m → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) (I : Finset (Fin m)) (i : Fin m) :
    (perturbedMult r t n I i : ℤ) =
      (n i : ℤ) - (if i ∈ Icc r t then 1 else 0) + (if i ∈ I then 1 else 0) := by
  have hni : 1 ≤ n i := hn_pos i
  dsimp only [perturbedMult]
  by_cases hmid : r ≤ i ∧ i ≤ t <;> by_cases hiI : i ∈ I <;>
    simp only [mem_Icc, hmid, hiI, and_self, and_true, and_false, not_true_eq_false,
      not_false_eq_true, ↓reduceIte] <;> omega

/-- If `1 ≤ n i` for all `i` and `2 ≤ n i` on `r ≤ i ≤ t`, then every perturbed multiplicity
`perturbedMult r t n I i` is at least `1`. -/
lemma one_le_perturbedMult {m : ℕ} {r t : Fin m} {n : Fin m → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) (hn_two : ∀ i, r ≤ i → i ≤ t → 2 ≤ n i)
    (I : Finset (Fin m)) (i : Fin m) :
    1 ≤ perturbedMult r t n I i := by
  dsimp only [perturbedMult]
  split_ifs with h1 h2
  · have h2le := hn_two i h1.1 h1.2.1
    omega
  · omega
  · exact hn_pos i

/-- If `n i ≤ s i` for `r ≤ i`, `n i + 1 ≤ s i` for `i < r`, and `I ⊆ Finset.Iic t`, then
`perturbedMult r t n I i ≤ s i` for every `i : Fin m`. -/
lemma perturbedMult_le {m : ℕ} {r t : Fin m} {s n : Fin m → ℕ}
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ s i) (hn_lt : ∀ i, i < r → n i + 1 ≤ s i)
    {I : Finset (Fin m)} (hI_sub : ∀ i ∈ I, i ≤ t) (i : Fin m) :
    perturbedMult r t n I i ≤ s i := by
  dsimp only [perturbedMult]
  split_ifs with h1 h2
  · have hle := hn_le_ge i h1.1
    omega
  · have hit : i ≤ t := hI_sub i h2.1
    have hir : i < r := lt_of_not_ge fun hri ↦ h2.2 ⟨hri, hit⟩
    exact hn_lt i hir
  · rcases lt_or_ge i r with hir | hri
    · exact Nat.le_of_succ_le (hn_lt i hir)
    · exact hn_le_ge i hri

/-- When `r ≤ t`, `1 ≤ n i` for all `i`, and `#I = t.val - r.val + 1`, the sum of the perturbed
multiplicities `perturbedMult r t n I` equals `∑ i, n i`. -/
lemma sum_perturbedMult_eq {m : ℕ} {r t : Fin m} (hrt : r ≤ t) {n : Fin m → ℕ}
    (hn_pos : ∀ i, 1 ≤ n i) {I : Finset (Fin m)} (hI_card : #I = t.val - r.val + 1) :
    ∑ i : Fin m, perturbedMult r t n I i = ∑ i : Fin m, n i := by
  have hcast : (∑ i : Fin m, (perturbedMult r t n I i : ℤ)) = ∑ i : Fin m, (n i : ℤ) := by
    calc
      ∑ i : Fin m, (perturbedMult r t n I i : ℤ)
          = ∑ i : Fin m, ((n i : ℤ) - (if i ∈ Icc r t then 1 else 0) +
              (if i ∈ I then 1 else 0)) :=
        sum_congr rfl fun i _ ↦ cast_perturbedMult hn_pos I i
      _ = (∑ i : Fin m, (n i : ℤ)) - (#(Icc r t) : ℤ) + (#I : ℤ) := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter]
      _ = ∑ i : Fin m, (n i : ℤ) := by
        rw [Fin.card_Icc, hI_card]
        have hle : r.val ≤ t.val := Fin.le_def.mp hrt
        omega
  exact_mod_cast hcast

private lemma sum_update_sub_one_eq {m : ℕ} {p : Fin m → ℕ} {j : Fin m} (hpj : 1 ≤ p j) :
    ∑ i : Fin m, Function.update p j (p j - 1) i = (∑ i : Fin m, p i) - 1 := by
  have hsum : (∑ i : Fin m, Function.update p j (p j - 1) i) + 1 = ∑ i : Fin m, p i := by
    rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ p (mem_univ j)]
    simp only [Function.update_self]
    have herase : ∑ i ∈ univ.erase j, Function.update p j (p j - 1) i =
        ∑ i ∈ univ.erase j, p i :=
      sum_congr rfl fun i hi ↦ Function.update_of_ne (ne_of_mem_erase hi) _ p
    rw [herase]
    omega
  omega

private lemma sum_update_sub_one_nsmul {G : Type*} [AddCommGroup G] {m : ℕ}
    {p : Fin m → ℕ} {j : Fin m} (hpj : 1 ≤ p j) (a : Fin m → G) :
    ∑ i : Fin m, Function.update p j (p j - 1) i • a i =
      (∑ i : Fin m, p i • a i) - a j := by
  refine eq_sub_of_add_eq ?_
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun i ↦ p i • a i) (mem_univ j)]
  simp only [Function.update_self]
  have herase : ∑ i ∈ univ.erase j, Function.update p j (p j - 1) i • a i =
      ∑ i ∈ univ.erase j, p i • a i :=
    sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [herase]
  have hsub : p j - 1 + 1 = p j := by omega
  calc
    ((p j - 1) • a j + ∑ i ∈ univ.erase j, p i • a i) + a j
        = ((p j - 1) • a j + 1 • a j) + ∑ i ∈ univ.erase j, p i • a i := by abel
    _ = p j • a j + ∑ i ∈ univ.erase j, p i • a i := by rw [← add_nsmul, hsub]

/-- **Perturbed multiplicity combination lemma**: for any subset `I ⊆ Finset.Iic t` of cardinality
`t.val - r.val + 1` and index `j : Fin m`, decrementing `perturbedMult r t n I` by `1` at `j` yields
multiplicities bounded by `s`, summing to `k`, whose weighted sum against `a : Fin m → G` equals
`((∑ i, n i • a i) - a j - ∑ i ∈ Finset.Icc r t, a i) + ∑ i ∈ I, a i`. -/
theorem perturbedMult_update_sum_nsmul {G : Type*} [AddCommGroup G] {m k : ℕ}
    {r t : Fin m} (hrt : r ≤ t) {s n : Fin m → ℕ}
    (hn_sum : ∑ i : Fin m, n i = k + 1)
    (hn_pos : ∀ i, 1 ≤ n i)
    (hn_two : ∀ i, r ≤ i → i ≤ t → 2 ≤ n i)
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ s i)
    (hn_lt : ∀ i, i < r → n i + 1 ≤ s i)
    {I : Finset (Fin m)} (hI_sub : ∀ i ∈ I, i ≤ t) (hI_card : #I = t.val - r.val + 1)
    (a : Fin m → G) (j : Fin m) :
    let l := Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1)
    (∑ i : Fin m, l i = k) ∧
      (∀ i, l i ≤ s i) ∧
      (∑ i : Fin m, l i • a i =
        ((∑ i : Fin m, n i • a i) - a j - ∑ i ∈ Icc r t, a i) + ∑ i ∈ I, a i) := by
  dsimp only
  set p := perturbedMult r t n I
  have hpj : 1 ≤ p j := one_le_perturbedMult hn_pos hn_two I j
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_update_sub_one_eq hpj, sum_perturbedMult_eq hrt hn_pos hI_card, hn_sum]
    omega
  · intro i
    have hple : p i ≤ s i := perturbedMult_le hn_le_ge hn_lt hI_sub i
    rcases eq_or_ne i j with rfl | hij
    · simp only [Function.update_self]
      omega
    · simpa [Function.update_of_ne hij] using hple
  · rw [sum_update_sub_one_nsmul hpj a]
    have hpt : ∀ i : Fin m,
        p i • a i = n i • a i - (if i ∈ Icc r t then a i else 0) +
          (if i ∈ I then a i else 0) := by
      intro i
      rw [← natCast_zsmul (a i), cast_perturbedMult hn_pos I i, add_zsmul, sub_zsmul,
        natCast_zsmul]
      by_cases h1 : i ∈ Icc r t <;> by_cases h2 : i ∈ I <;>
        simp only [h1, h2, ↓reduceIte, one_zsmul, zero_zsmul] <;> abel
    have hsum_p : ∑ i : Fin m, p i • a i =
        (∑ i : Fin m, n i • a i) - (∑ i ∈ Icc r t, a i) + ∑ i ∈ I, a i := by
      calc
        ∑ i : Fin m, p i • a i
            = ∑ i : Fin m, (n i • a i - (if i ∈ Icc r t then a i else 0) +
                (if i ∈ I then a i else 0)) :=
          sum_congr rfl fun i _ ↦ hpt i
        _ = (∑ i : Fin m, n i • a i) - (∑ i ∈ Icc r t, a i) + ∑ i ∈ I, a i := by
          simp only [sum_add_distrib, sum_sub_distrib, sum_ite_mem, univ_inter]
    rw [hsum_p]
    abel

/-- For any subset `I ⊆ Finset.Iic t` and index `j : Fin m`, the fiber sumset of `A_sub` with
perturbed multiplicities `Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1)`
is nonempty. -/
lemma nonempty_sum_subsumSet_perturbedMult {H : Type*} [AddCommMonoid H] [DecidableEq H]
    {m : ℕ} {r t : Fin m} {A_sub : Fin m → Finset H} {n : Fin m → ℕ}
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ #(A_sub i))
    (hn_lt : ∀ i, i < r → n i + 1 ≤ #(A_sub i))
    {I : Finset (Fin m)} (hI_sub : ∀ i ∈ I, i ≤ t) (j : Fin m) :
    (∑ i : Fin m, (A_sub i).val.subsumSet
      (Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i)).Nonempty := by
  let l := Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1)
  have hl_le : ∀ i, l i ≤ #(A_sub i) := by
    intro i
    have hple : perturbedMult r t n I i ≤ #(A_sub i) := perturbedMult_le hn_le_ge hn_lt hI_sub i
    rcases eq_or_ne i j with rfl | hij
    · simp only [l, Function.update_self]
      omega
    · simpa [l, Function.update_of_ne hij] using hple
  suffices ∀ S : Finset (Fin m),
      (∑ i ∈ S, (A_sub i).val.subsumSet (l i)).Nonempty from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (Multiset.subsumSet_nonempty_iff.mpr (hl_le i)).add ih

/-! ### Unconditional fiber-sum and coset-partition bounds -/

/-- **Fiber sumset lower bound**: in a finite additive commutative group `G` of composite
cardinality `|G| > 1` with subgroup `H` of index `(Fintype.card G).minFac`, each fiber sumset
`U j = ∑ i, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)` in `H` satisfies the iterated
Cauchy–Davenport bound whenever `n i ≤ #(A_sub i)` for all `i`. -/
theorem card_fiber_subsumSet_sum_ge_min_minFac
    {G : Type*} [AddCommGroup G] [Fintype G] (hG : 1 < Fintype.card G)
    (hnp : ¬ (Fintype.card G).Prime) {H : AddSubgroup G} [Fintype H] [DecidableEq H]
    (hH : H.index = (Fintype.card G).minFac) {m : ℕ} {A_sub : Fin m → Finset H}
    {n : Fin m → ℕ} (hn_le : ∀ i, n i ≤ #(A_sub i)) (j : Fin m) :
    min (Fintype.card H).minFac
      ((∑ i : Fin m, #((A_sub i).val.subsumSet (if i = j then n j - 1 else n i))) + 1 - m) ≤
      #(∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)) := by
  have hH_gt1 : 1 < Fintype.card H := AddCommGroup.one_lt_card_of_index_eq_minFac hG hnp hH
  have hf_ne : ∀ i ∈ (univ : Finset (Fin m)),
      ((A_sub i).val.subsumSet (if i = j then n j - 1 else n i)).Nonempty := by
    intro i _
    refine Multiset.subsumSet_nonempty_iff.mpr ?_
    change (if i = j then n j - 1 else n i) ≤ #(A_sub i)
    have hi := hn_le i
    have hj := hn_le j
    split_ifs with hij
    · subst hij; omega
    · exact hi
  simpa using card_sum_finset_ge_min_minFac hH_gt1 univ
    (fun i : Fin m ↦ (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)) hf_ne

/-- Algebraic simplification of the summed quadratic fiber expressions at index `j : Fin m` when
`1 ≤ n j`. -/
lemma fiber_quadratic_sum_eq {m : ℕ} {s n : Fin m → ℕ} {j : Fin m} (hnj : 1 ≤ n j) :
    (∑ i : Fin m,
      (((if i = j then n j - 1 else n i : ℕ) : ℤ) * (s i : ℤ) -
        ((if i = j then n j - 1 else n i : ℕ) : ℤ) ^ 2 + 1)) + 1 - (m : ℤ) =
      (∑ i : Fin m, (n i : ℤ) * (s i : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
        2 * (n j : ℤ) - (s j : ℤ) := by
  have hterm : ∀ i : Fin m,
      (((if i = j then n j - 1 else n i : ℕ) : ℤ) * (s i : ℤ) -
        ((if i = j then n j - 1 else n i : ℕ) : ℤ) ^ 2 + 1) =
      ((n i : ℤ) * (s i : ℤ) - (n i : ℤ) ^ 2 + 1) +
        if i = j then 2 * (n j : ℤ) - (s j : ℤ) - 1 else 0 := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]
      have hcast : ((n i - 1 : ℕ) : ℤ) = (n i : ℤ) - 1 := by omega
      rw [hcast]
      ring
    · simp [hij]
  calc
    (∑ i : Fin m,
        (((if i = j then n j - 1 else n i : ℕ) : ℤ) * (s i : ℤ) -
          ((if i = j then n j - 1 else n i : ℕ) : ℤ) ^ 2 + 1)) + 1 - (m : ℤ)
        = (∑ i : Fin m,
            (((n i : ℤ) * (s i : ℤ) - (n i : ℤ) ^ 2 + 1) +
              if i = j then 2 * (n j : ℤ) - (s j : ℤ) - 1 else 0)) + 1 - (m : ℤ) := by
          rw [sum_congr rfl fun i _ ↦ hterm i]
    _ = (∑ i : Fin m, (n i : ℤ) * (s i : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
          (m : ℤ) + (2 * (n j : ℤ) - (s j : ℤ) - 1) + 1 - (m : ℤ) := by
          simp [sum_add_distrib, sum_sub_distrib]
    _ = (∑ i : Fin m, (n i : ℤ) * (s i : ℤ)) - (∑ i : Fin m, (n i : ℤ) ^ 2) +
          2 * (n j : ℤ) - (s j : ℤ) := by ring

private lemma card_fiber_le_card_filter_subsumSet
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} [DecidableEq (G ⧸ H)] {A : Finset G} {m k : ℕ}
    {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    {n : Fin m → ℕ} {r : Fin m}
    (hn_sum : ∑ i : Fin m, n i = k + 1)
    (hn_pos : ∀ i, 1 ≤ n i)
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ #(A_sub i))
    (hn_lt : ∀ i, i < r → n i + 1 ≤ #(A_sub i)) (j : Fin m) :
    #(∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)) ≤
      #((A.val.subsumSet k).filter (fun x ↦
        QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H ((∑ i : Fin m, n i • a i) - a j))) := by
  set π := QuotientAddGroup.mk' H
  let l : Fin m → ℕ := fun i ↦ if i = j then n j - 1 else n i
  have hl_eq : l = Function.update n j (n j - 1) := by
    ext i
    simp [l, Function.update_apply]
  have hl_le : ∀ i, l i ≤ #(A_sub i) := by
    intro i
    have hn_all : ∀ x, n x ≤ #(A_sub x) := fun x ↦
      if hx : x < r then Nat.le_of_succ_le (hn_lt x hx) else hn_le_ge x (not_lt.mp hx)
    have hi := hn_all i
    have hj := hn_all j
    dsimp only [l]
    split_ifs with hij
    · subst hij; omega
    · exact hi
  have hl_sum : ∑ i : Fin m, l i = k := by
    rw [hl_eq, sum_update_sub_one_eq (hn_pos j), hn_sum]
    omega
  obtain ⟨hc_sub, hc_proj, hc_card, -⟩ := coset_subsumSet_subset hinj hsub hl_le hl_sum
  have hcomb_eq : ∑ i : Fin m, l i • a i = (∑ i : Fin m, n i • a i) - a j := by
    rw [hl_eq, sum_update_sub_one_nsmul (hn_pos j) a]
  have hproj_b : ∑ i : Fin m, l i • π (a i) = π ((∑ i : Fin m, n i • a i) - a j) := by
    rw [← hcomb_eq]
    simp [map_sum, map_nsmul]
  have hsub_filt : (∑ i : Fin m, l i • a i) +ᵥ
        (∑ i : Fin m, (A_sub i).val.subsumSet (l i)).map (Function.Embedding.subtype _) ⊆
      (A.val.subsumSet k).filter
        (fun x ↦ π x = π ((∑ i : Fin m, n i • a i) - a j)) := by
    intro x hx
    exact mem_filter.mpr ⟨hc_sub hx, (hc_proj x hx).trans hproj_b⟩
  calc
    #(∑ i : Fin m, (A_sub i).val.subsumSet (l i))
        = #((∑ i : Fin m, l i • a i) +ᵥ
            (∑ i : Fin m, (A_sub i).val.subsumSet (l i)).map (Function.Embedding.subtype _)) :=
      hc_card.symm
    _ ≤ #((A.val.subsumSet k).filter (fun x ↦ π x = π ((∑ i : Fin m, n i • a i) - a j))) :=
      card_le_card hsub_filt

/-- **Global coset-partition bound for `m ≤ k`**: for a nontrivial finite additive commutative group
`G`, subgroup `H` of index `(Fintype.card G).minFac`, coset slices `(a, A_sub)` of `A : Finset G` in
`m ≥ 1` distinct `H`-cosets, and water-filling multiplicities `n : Fin m → ℕ` with `r ≤ t : Fin m`,
either `(Fintype.card G).minFac ≤ #(A.val.subsumSet k)` or `#(A.val.subsumSet k)` is at least
`(∑ j, #(U j)) + (t.val - r.val + 1) * r.val`, where
`U j = ∑ i, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)`. -/
theorem minFac_le_or_sum_fiber_add_le_card_subsumSet
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) {H : AddSubgroup G}
    (hH : H.index = (Fintype.card G).minFac) {A : Finset G} {m k : ℕ} (hm_pos : 1 ≤ m)
    {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    {n : Fin m → ℕ} {r t : Fin m} (hrt : r ≤ t)
    (hn_sum : ∑ i : Fin m, n i = k + 1)
    (hn_pos : ∀ i, 1 ≤ n i)
    (hn_two : ∀ i, r ≤ i → i ≤ t → 2 ≤ n i)
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ #(A_sub i))
    (hn_lt : ∀ i, i < r → n i + 1 ≤ #(A_sub i)) :
    (Fintype.card G).minFac ≤ #(A.val.subsumSet k) ∨
      (∑ j : Fin m,
        #(∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i))) +
        (t.val - r.val + 1) * r.val ≤ #(A.val.subsumSet k) := by
  classical
  set π := QuotientAddGroup.mk' H
  set p := (Fintype.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hG.ne'
  have hQ_card : Fintype.card (G ⧸ H) = p := by
    rw [← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card, hH]
  have hpQ : (Fintype.card (G ⧸ H)).Prime := hQ_card ▸ hp
  set S_a : G := ∑ i : Fin m, n i • a i
  let b : Fin m → G := fun j ↦ S_a - a j
  let d : Fin m → G := fun j ↦ b j - ∑ i ∈ Icc r t, a i
  let U : Fin m → Finset H :=
    fun j ↦ ∑ i : Fin m, (A_sub i).val.subsumSet (if i = j then n j - 1 else n i)
  have hb_inj : Function.Injective (fun j ↦ π (b j)) := by
    have hshift : Function.Injective (fun j ↦ π S_a - π (a j)) := sub_right_injective.comp hinj
    simpa [b, map_sub] using hshift
  have hd_inj : Function.Injective (fun j ↦ π (d j)) := by
    have hshift :
        Function.Injective (fun x ↦ (π S_a - π (∑ i ∈ Icc r t, a i)) - π (a x)) :=
      sub_right_injective.comp hinj
    intro j₁ j₂ hj
    apply hshift
    have h1 : π (d j₁) = (π S_a - π (∑ i ∈ Icc r t, a i)) - π (a j₁) := by
      simp only [d, b, map_sub]; abel
    have h2 : π (d j₂) = (π S_a - π (∑ i ∈ Icc r t, a i)) - π (a j₂) := by
      simp only [d, b, map_sub]; abel
    exact h1.symm.trans (hj.trans h2)
  set D : Finset (G ⧸ H) := univ.image (fun j : Fin m ↦ π (d j))
  have hD_card : #D = m := by simp [D, card_image_of_injective _ hd_inj]
  have hD_ne : D.Nonempty := card_pos.mp (by omega)
  set A_bar_t : Finset (G ⧸ H) := (Iic t).image (fun i ↦ π (a i))
  have hAt_card : #A_bar_t = t.val + 1 := by rw [card_image_of_injective _ hinj, Fin.card_Iic]
  have hAt_ne : A_bar_t.Nonempty := card_pos.mp (by omega)
  set u : ℕ := t.val - r.val + 1
  have hrt_val : r.val ≤ t.val := Fin.le_def.mp hrt
  have hu_le : u ≤ #A_bar_t := by omega
  set T_sub : Finset (G ⧸ H) := A_bar_t.val.subsumSet u with hT_def
  have hT_ne : T_sub.Nonempty := Multiset.subsumSet_nonempty_iff.mpr hu_le
  have hT_pos : 1 ≤ #T_sub := hT_ne.card_pos
  have hT_card : min p (u * r.val + 1) ≤ #T_sub := by
    have hddsh := AddCommGroup.card_subsumSet_ge_of_prime_card hpQ hAt_ne u
    rw [hQ_card, hAt_card] at hddsh
    have hring : (u : ℤ) * ((t.val + 1 : ℕ) : ℤ) - (u : ℤ) ^ 2 + 1 =
        ((u * r.val + 1 : ℕ) : ℤ) := by
      have ht_split : t.val + 1 = u + r.val := by omega
      rw [ht_split]; push_cast; ring
    rw [hring, ← Nat.cast_min] at hddsh
    exact Int.ofNat_le.mp hddsh
  set R : Finset (G ⧸ H) := D + T_sub
  have hR_card : min p (m + u * r.val) ≤ #R := by
    have hcd := card_add_ge_min_minFac hpQ.one_lt hD_ne hT_ne
    rw [hQ_card, hp.minFac_eq, hD_card] at hcd
    change min p (m + #T_sub - 1) ≤ #R at hcd
    omega
  set K : Finset G := A.val.subsumSet k
  have hR_mem : ∀ q ∈ R, 1 ≤ #(K.filter (fun x ↦ π x = q)) := by
    intro q hq
    obtain ⟨d_bar, hd_bar, t_bar, ht_bar, rfl⟩ := mem_add.mp hq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hd_bar
    rw [hT_def, subsumSet_val_eq_powersetCard_image, mem_image] at ht_bar
    obtain ⟨J, hJ_mem, hJ_sum⟩ := ht_bar
    obtain ⟨hJA, hJ_card⟩ := mem_powersetCard.mp hJ_mem
    let I : Finset (Fin m) := (Iic t).filter (fun i ↦ π (a i) ∈ J)
    have hI_sub : ∀ i ∈ I, i ≤ t := fun i hi ↦ mem_Iic.mp (mem_filter.mp hi).1
    have hIJ : I.image (fun i ↦ π (a i)) = J := by
      ext y
      simp only [I, mem_image, mem_filter]
      refine ⟨fun ⟨i, ⟨_, hiJ⟩, hiy⟩ ↦ hiy ▸ hiJ, fun hyJ ↦ ?_⟩
      obtain ⟨i, hi_le, rfl⟩ := mem_image.mp (hJA hyJ)
      exact ⟨i, ⟨hi_le, hyJ⟩, rfl⟩
    have hI_card : #I = u := by rw [← hJ_card, ← hIJ, card_image_of_injective I hinj]
    obtain ⟨hl_sum, hl_le, hl_comb⟩ := perturbedMult_update_sum_nsmul hrt hn_sum hn_pos hn_two
      hn_le_ge hn_lt hI_sub hI_card a j
    obtain ⟨hc_sub, hc_proj, hc_card, hV_ne⟩ := coset_subsumSet_subset hinj hsub hl_le hl_sum
    have hproj_eq : ∑ i : Fin m,
        Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i • π (a i) =
        π (d j) + t_bar := by
      have hmap : ∑ i : Fin m,
          Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i • π (a i) =
          π (∑ i : Fin m,
            Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i • a i) := by
        simp [map_sum, map_nsmul]
      have ht_sum : π (∑ i ∈ I, a i) = t_bar := by
        rw [map_sum, ← hJ_sum, ← hIJ, sum_image fun i₁ _ i₂ _ h ↦ hinj h]
      rw [hmap, hl_comb, map_add, ht_sum]
    have hsub_filt : (∑ i : Fin m,
          Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i • a i) +ᵥ
        (∑ i : Fin m, (A_sub i).val.subsumSet
          (Function.update (perturbedMult r t n I) j (perturbedMult r t n I j - 1) i)).map
          (Function.Embedding.subtype _) ⊆ K.filter (fun x ↦ π x = π (d j) + t_bar) :=
      fun x hx ↦ mem_filter.mpr ⟨hc_sub hx, (hc_proj x hx).trans hproj_eq⟩
    exact hV_ne.card_pos.trans_le (hc_card.symm.trans_le (card_le_card hsub_filt))
  have hR_sub_K : R ⊆ K.image π := by
    intro q hq
    obtain ⟨x, hx⟩ := card_pos.mp (hR_mem q hq)
    obtain ⟨hxK, rfl⟩ := mem_filter.mp hx
    exact mem_image_of_mem π hxK
  rcases le_or_gt p #R with hp_le | hR_lt
  · exact Or.inl (hp_le.trans ((card_le_card hR_sub_K).trans card_image_le))
  · right
    have hR_ge : m + u * r.val ≤ #R := by omega
    let B_cosets : Finset (G ⧸ H) := univ.image (fun j : Fin m ↦ π (b j))
    have hB_card : #B_cosets = m := by simp [B_cosets, card_image_of_injective _ hb_inj]
    have hIcc_mem : π (∑ i ∈ Icc r t, a i) ∈ T_sub := by
      rw [hT_def, subsumSet_val_eq_powersetCard_image, mem_image]
      refine ⟨(Icc r t).image (fun i ↦ π (a i)), ?_, ?_⟩
      · rw [mem_powersetCard, card_image_of_injective _ hinj, Fin.card_Icc]
        exact ⟨image_subset_image fun i hi ↦ mem_Iic.mpr (mem_Icc.mp hi).2, by omega⟩
      · rw [sum_image fun i₁ _ i₂ _ h ↦ hinj h, ← map_sum]
    have hB_sub_R : B_cosets ⊆ R := by
      intro q hq
      obtain ⟨j, _, rfl⟩ := mem_image.mp hq
      have hadd := add_mem_add (mem_image_of_mem (fun j : Fin m ↦ π (d j)) (mem_univ j)) hIcc_mem
      have heq : π (d j) + π (∑ i ∈ Icc r t, a i) = π (b j) := by simp [d, map_sub]
      exact heq ▸ hadd
    have hB_sum : ∑ j : Fin m, #(U j) ≤ ∑ q ∈ B_cosets, #(K.filter (fun x ↦ π x = q)) := by
      rw [sum_image fun j₁ _ j₂ _ h ↦ hb_inj h]
      exact sum_le_sum fun j _ ↦
        card_fiber_le_card_filter_subsumSet hinj hsub hn_sum hn_pos hn_le_ge hn_lt j
    have hsdiff_card : u * r.val ≤ #(R \ B_cosets) := by
      have hadd_card := card_sdiff_add_card_eq_card hB_sub_R
      omega
    have hsdiff_sum : u * r.val ≤ ∑ q ∈ R \ B_cosets, #(K.filter (fun x ↦ π x = q)) := by
      calc
        u * r.val ≤ #(R \ B_cosets) := hsdiff_card
        _ = ∑ _q ∈ R \ B_cosets, 1 := by simp
        _ ≤ ∑ q ∈ R \ B_cosets, #(K.filter (fun x ↦ π x = q)) :=
          sum_le_sum fun q hq ↦ hR_mem q (sdiff_subset hq)
    calc
      (∑ j : Fin m, #(U j)) + u * r.val
          ≤ (∑ q ∈ B_cosets, #(K.filter (fun x ↦ π x = q))) +
              ∑ q ∈ R \ B_cosets, #(K.filter (fun x ↦ π x = q)) :=
        Nat.add_le_add hB_sum hsdiff_sum
      _ = ∑ q ∈ B_cosets ∪ (R \ B_cosets), #(K.filter (fun x ↦ π x = q)) :=
        (sum_union disjoint_sdiff_self_right).symm
      _ = ∑ q ∈ R, #(K.filter (fun x ↦ π x = q)) := by rw [union_sdiff_of_subset hB_sub_R]
      _ ≤ ∑ q ∈ K.image π, #(K.filter (fun x ↦ π x = q)) := sum_le_sum_of_subset hR_sub_K
      _ = #K := (card_eq_sum_card_image π K).symm

/-! ### Quadratic water-filling inequality -/

private lemma double_sum_sub_mul_sub {m : ℕ} (x y : Fin m → ℤ) :
    (∑ i : Fin m, ∑ j : Fin m, (x i - x j) * (y i - y j)) =
      2 * ((m : ℤ) * (∑ i : Fin m, x i * y i) - (∑ i : Fin m, x i) * ∑ i : Fin m, y i) := by
  have hexp : ∀ i j : Fin m,
      (x i - x j) * (y i - y j) = (x i * y i + x j * y j) - (x i * y j + x j * y i) := by
    intro i j; ring
  have h1 : (∑ i : Fin m, ∑ _j : Fin m, x i * y i) = (m : ℤ) * ∑ i : Fin m, x i * y i := by
    simp [← mul_sum]
  have h2 : (∑ _i : Fin m, ∑ j : Fin m, x j * y j) = (m : ℤ) * ∑ i : Fin m, x i * y i := by
    simp
  have h3 : (∑ i : Fin m, ∑ j : Fin m, x i * y j) = (∑ i : Fin m, x i) * ∑ i : Fin m, y i := by
    simp_rw [← mul_sum, ← sum_mul]
  have h4 : (∑ i : Fin m, ∑ j : Fin m, x j * y i) = (∑ i : Fin m, x i) * ∑ i : Fin m, y i := by
    simp_rw [← sum_mul, ← mul_sum]
  simp_rw [hexp, sum_sub_distrib, sum_add_distrib]
  rw [h1, h2, h3, h4]
  ring

/-- **Quadratic water-filling inequality**: for nonincreasing fiber sizes `s : Fin m → ℕ` summing
to `cardA` and water-filling multiplicities `n : Fin m → ℕ` with threshold indices `r ≤ t : Fin m`
summing to `k + 1`, the `ℤ`-valued quadratic combination satisfies
`k * cardA - k ^ 2 + 1 ≤ m * (∑ i, n i * s i) - m * (∑ i, n i ^ 2) + 2 * (∑ i, n i) - cardA +
(t.val - r.val + 1) * r.val`. -/
theorem water_filling_quadratic_le {m k cardA : ℕ} {s n : Fin m → ℕ} {r t : Fin m}
    (hrt : r ≤ t)
    (hs_anti : ∀ i j, i ≤ j → s j ≤ s i)
    (hs_sum : ∑ i : Fin m, s i = cardA)
    (hn_sum : ∑ i : Fin m, n i = k + 1)
    (hn_pos : ∀ i, 1 ≤ n i)
    (hn_one : ∀ i, t < i → n i = 1)
    (hn_le_ge : ∀ i, r ≤ i → n i ≤ s i)
    (hn_lt : ∀ i, i < r → n i + 1 ≤ s i)
    (hdiff_lt_mid : ∀ i j, i < r → r ≤ j → j ≤ t → s i - n i = s j - n j + 1)
    (hdiff_lt : ∀ i j, i < r → j < r → s i - n i = s j - n j)
    (hdiff_mid : ∀ i j, r ≤ i → i ≤ t → r ≤ j → j ≤ t → s i - n i = s j - n j)
    (hdiff_gt : ∀ i j, i ≤ t → t < j → s j - n j ≤ s i - n i) :
    (k : ℤ) * (cardA : ℤ) - (k : ℤ) ^ 2 + 1 ≤
      (m : ℤ) * (∑ i : Fin m, (n i : ℤ) * (s i : ℤ)) -
        (m : ℤ) * (∑ i : Fin m, (n i : ℤ) ^ 2) +
        2 * (∑ i : Fin m, (n i : ℤ)) - (cardA : ℤ) +
        ((t.val - r.val + 1 : ℕ) * r.val : ℤ) := by
  have hn_le : ∀ x : Fin m, n x ≤ s x := fun x ↦
    if hx : x < r then Nat.le_of_succ_le (hn_lt x hx) else hn_le_ge x (not_lt.mp hx)
  have hcast_sub : ∀ x : Fin m, ((s x - n x : ℕ) : ℤ) = (s x : ℤ) - (n x : ℤ) :=
    fun x ↦ Nat.cast_sub (hn_le x)
  have hpair_lt : ∀ i j : Fin m, i < j →
      (if i < r ∧ r ≤ j ∧ j ≤ t then (-1 : ℤ) else 0) ≤
        ((n i : ℤ) - (n j : ℤ)) * ((s i : ℤ) - (s j : ℤ)) - ((n i : ℤ) - (n j : ℤ)) ^ 2 := by
    intro i j hij
    have hs_ij : (s j : ℤ) ≤ (s i : ℤ) := Nat.cast_le.mpr (hs_anti i j hij.le)
    rcases lt_or_ge t j with htj | hjt
    · have hnot : ¬ (i < r ∧ r ≤ j ∧ j ≤ t) := fun h ↦ not_lt_of_ge h.2.2 htj
      rw [ite_eq_right hnot]
      rcases lt_or_ge t i with hti | hit
      · rw [hn_one i hti, hn_one j htj]
        norm_num
      · have hnj : n j = 1 := hn_one j htj
        have hni_pos : 1 ≤ n i := hn_pos i
        have hnn_nonneg : 0 ≤ (n i : ℤ) - (n j : ℤ) := by omega
        have hdiff_z : (s j : ℤ) - (n j : ℤ) ≤ (s i : ℤ) - (n i : ℤ) := by
          have h := Nat.cast_le (α := ℤ).mpr (hdiff_gt i j hit htj)
          rwa [hcast_sub j, hcast_sub i] at h
        have hgap : 0 ≤ ((s i : ℤ) - (s j : ℤ)) - ((n i : ℤ) - (n j : ℤ)) := by linarith
        have hprod : 0 ≤ ((n i : ℤ) - (n j : ℤ)) *
            (((s i : ℤ) - (s j : ℤ)) - ((n i : ℤ) - (n j : ℤ))) :=
          mul_nonneg hnn_nonneg hgap
        linarith
    · rcases lt_or_ge i r with hir | hri
      · rcases lt_or_ge j r with hjr | hrj
        · have hnot : ¬ (i < r ∧ r ≤ j ∧ j ≤ t) := fun h ↦ not_lt_of_ge h.2.1 hjr
          rw [ite_eq_right hnot]
          have h := congr_arg (Nat.cast (R := ℤ)) (hdiff_lt i j hir hjr)
          rw [hcast_sub i, hcast_sub j] at h
          have heq : (s i : ℤ) - (s j : ℤ) = (n i : ℤ) - (n j : ℤ) := by linarith
          rw [heq]
          ring_nf
          exact le_rfl
        · rw [ite_eq_left ⟨hir, hrj, hjt⟩]
          have h := congr_arg (Nat.cast (R := ℤ)) (hdiff_lt_mid i j hir hrj hjt)
          rw [hcast_sub i, Nat.cast_add, hcast_sub j, Nat.cast_one] at h
          have heq : (s i : ℤ) - (s j : ℤ) = (n i : ℤ) - (n j : ℤ) + 1 := by linarith
          rw [heq]
          linarith
      · have hnot : ¬ (i < r ∧ r ≤ j ∧ j ≤ t) := fun h ↦ not_lt_of_ge hri h.1
        rw [ite_eq_right hnot]
        have h := congr_arg (Nat.cast (R := ℤ))
          (hdiff_mid i j hri (hij.le.trans hjt) (hri.trans hij.le) hjt)
        rw [hcast_sub i, hcast_sub j] at h
        have heq : (s i : ℤ) - (s j : ℤ) = (n i : ℤ) - (n j : ℤ) := by linarith
        rw [heq]
        ring_nf
        exact le_rfl
  have hpair_all : ∀ i j : Fin m,
      - (if i < r ∧ r ≤ j ∧ j ≤ t then (1 : ℤ) else 0) -
          (if j < r ∧ r ≤ i ∧ i ≤ t then (1 : ℤ) else 0) ≤
        ((n i : ℤ) - (n j : ℤ)) * ((s i : ℤ) - (s j : ℤ)) - ((n i : ℤ) - (n j : ℤ)) ^ 2 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := hpair_lt i j hij
      have hnot2 : ¬ (j < r ∧ r ≤ i ∧ i ≤ t) :=
        fun h ↦ not_lt_of_ge (h.1.le.trans h.2.1) hij
      rw [ite_eq_right hnot2]
      split_ifs at h1 ⊢ <;> linarith
    · have hnot : ¬ (i < r ∧ r ≤ i ∧ i ≤ t) := fun h ↦ not_lt_of_ge h.2.1 h.1
      rw [ite_eq_right hnot]
      norm_num
    · have h1 := hpair_lt j i hji
      have hnot1 : ¬ (i < r ∧ r ≤ j ∧ j ≤ t) :=
        fun h ↦ not_lt_of_ge (h.1.le.trans h.2.1) hji
      rw [ite_eq_right hnot1]
      have hsymm : ((n i : ℤ) - (n j : ℤ)) * ((s i : ℤ) - (s j : ℤ)) -
            ((n i : ℤ) - (n j : ℤ)) ^ 2 =
          ((n j : ℤ) - (n i : ℤ)) * ((s j : ℤ) - (s i : ℤ)) -
            ((n j : ℤ) - (n i : ℤ)) ^ 2 := by ring
      rw [hsymm]
      split_ifs at h1 ⊢ <;> linarith
  have hsum_ind1 : ∑ i : Fin m, ∑ j : Fin m, (if i < r ∧ r ≤ j ∧ j ≤ t then (1 : ℤ) else 0) =
      ((t.val - r.val + 1 : ℕ) * r.val : ℤ) := by
    have hprod_pt : ∀ i j : Fin m,
        (if i < r ∧ r ≤ j ∧ j ≤ t then (1 : ℤ) else 0) =
          (if i < r then 1 else 0) * if r ≤ j ∧ j ≤ t then 1 else 0 := by
      intro i j
      by_cases h1 : i < r <;> by_cases h2 : r ≤ j ∧ j ≤ t <;> simp [h1, h2]
    have hr_sum : ∑ i : Fin m, (if i < r then (1 : ℤ) else 0) = (r.val : ℤ) := by
      have hfilt : univ.filter (fun i : Fin m ↦ i < r) = Iio r := by ext i; simp
      simp [hfilt]
    have hmid_sum : ∑ j : Fin m, (if r ≤ j ∧ j ≤ t then (1 : ℤ) else 0) =
        ((t.val - r.val + 1 : ℕ) : ℤ) := by
      have hfilt : univ.filter (fun j : Fin m ↦ r ≤ j ∧ j ≤ t) = Icc r t := by ext j; simp
      simp only [← sum_filter, hfilt, sum_const, Fin.card_Icc, nsmul_eq_mul, mul_one]
      have hle : r.val ≤ t.val := Fin.le_def.mp hrt
      omega
    calc
      ∑ i : Fin m, ∑ j : Fin m, (if i < r ∧ r ≤ j ∧ j ≤ t then (1 : ℤ) else 0)
          = ∑ i : Fin m, ∑ j : Fin m,
              ((if i < r then (1 : ℤ) else 0) * if r ≤ j ∧ j ≤ t then 1 else 0) :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hprod_pt i j
      _ = (∑ i : Fin m, if i < r then (1 : ℤ) else 0) *
            ∑ j : Fin m, if r ≤ j ∧ j ≤ t then 1 else 0 := by
        simp_rw [← mul_sum, ← sum_mul]
      _ = ((t.val - r.val + 1 : ℕ) * r.val : ℤ) := by
        rw [hr_sum, hmid_sum, mul_comm]
  have hsum_ind2 : ∑ i : Fin m, ∑ j : Fin m, (if j < r ∧ r ≤ i ∧ i ≤ t then (1 : ℤ) else 0) =
      ((t.val - r.val + 1 : ℕ) * r.val : ℤ) := by
    rw [sum_comm]
    exact hsum_ind1
  have hid_ns := double_sum_sub_mul_sub (fun i ↦ (n i : ℤ)) (fun i ↦ (s i : ℤ))
  have hid_nn := double_sum_sub_mul_sub (fun i ↦ (n i : ℤ)) (fun i ↦ (n i : ℤ))
  have hsq_eq : (∑ i : Fin m, ∑ j : Fin m, ((n i : ℤ) - (n j : ℤ)) ^ 2) =
      2 * ((m : ℤ) * (∑ i : Fin m, (n i : ℤ) ^ 2) - (∑ i : Fin m, (n i : ℤ)) ^ 2) := by
    simpa [sq] using hid_nn
  have hle := sum_le_sum (s := univ) fun i _ ↦
    sum_le_sum (s := univ) fun j _ ↦ hpair_all i j
  simp only [sum_sub_distrib, sum_neg_distrib, hsum_ind1, hsum_ind2, hid_ns, hsq_eq] at hle
  have hn_sum_z : ∑ i : Fin m, (n i : ℤ) = (k : ℤ) + 1 := by exact_mod_cast hn_sum
  have hs_sum_z : ∑ i : Fin m, (s i : ℤ) = (cardA : ℤ) := by exact_mod_cast hs_sum
  rw [hn_sum_z] at hle ⊢
  rw [hs_sum_z] at hle
  have halg : ((k : ℤ) + 1) * (cardA : ℤ) - ((k : ℤ) + 1) ^ 2 +
      2 * ((k : ℤ) + 1) - (cardA : ℤ) =
      (k : ℤ) * (cardA : ℤ) - (k : ℤ) ^ 2 + 1 := by ring
  linarith

end Papers.arxiv_2403_03549
