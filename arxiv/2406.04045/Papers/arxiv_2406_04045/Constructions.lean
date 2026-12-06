module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, W. Kyle Beatty, "On the
   Diameter of Undirected Cayley Graphs of Finite Abelian Groups", arXiv:2406.04045v1,
   https://arxiv.org/abs/2406.04045, DOI: https://doi.org/10.2140/cnt.2025.14.1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04045.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit $s$-Spanning Set Constructions and Lower Bounds

This module formalizes Section 2 together with Theorems 1.5 and 1.7 of Béla Bajnok and
W. Kyle Beatty, *On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups*
(`arXiv:2406.04045v1`):

1. **Two-variable index diamond counts (Lemma 2.1)**: Exact counts for fibers of `indexSet2 s`
   along `λ₁ + λ₂ = h`, parity subsets, and total cardinality `|I(s)| = 2s² + 2s + 1`.
2. **Cyclic $s$-spanning sets and extremal cyclic bound (Proposition 2.2 & Theorem 1.5)**:
   `{s, s + 1}` is an $s$-spanning set in `ZMod n` whenever `2 ≤ n ≤ 2s² + 2s + 1`, and no
   cyclic group (indeed, no finite abelian group) of order exceeding `2s² + 2s + 1` admits an
   $s$-spanning 2-subset.
3. **Noncyclic constructions and lower bounds (Proposition 2.3, Theorem 2.4, Corollary 2.5, and
   Theorem 1.7)**:
   - `{(0, 1), (1, 1)}` is an $s$-spanning set in `ZMod s × ZMod (2 * s)`, establishing the
     lower bound `2s²` on the maximum order of a noncyclic group with an $s$-spanning 2-subset
     for `s ≥ 2` (while for `s = 1` no noncyclic finite abelian group admits a `1`-spanning
     2-subset).
   - For `2 ≤ c ≤ s` with `c - 1 ≤ 2 * (s % c)`, `u = s / c`, `v = u + 1`, and `k = 2 * u * v`,
     `ZMod c × ZMod (c * k)` is $s$-regular via `{(1, u), (1, v)}` (with formal counterexamples
     at the excluded boundary cases `c = 1` and `s < c`).
   - When `2s + 1` is composite with prime divisor `p`, `ZMod p × ZMod (p * k)` with
     `k = ((2s + 1) / p) ^ 2 / 2` (explicitly `2 * (s / p) * (s / p + 1)`) is noncyclic of
     order `2s² + 2s - (p² - 1) / 2` and $s$-regular.

## Main declarations

* `Papers.arxiv_2406_04045.card_indexSet2_filter_add_eq`,
  `Papers.arxiv_2406_04045.card_indexSet2_filter_same_parity`,
  `Papers.arxiv_2406_04045.card_indexSet2_filter_diff_parity`,
  `Papers.arxiv_2406_04045.card_indexSet2`: Lemma 2.1.
* `Papers.arxiv_2406_04045.isSpanningSet_pair_succ_zmod`: Proposition 2.2.
* `Papers.arxiv_2406_04045.cyclic_card_le_of_ediam_addCayley_le`,
  `Papers.arxiv_2406_04045.exists_cyclic_ediam_addCayley_le_max`: Theorem 1.5.
* `Papers.arxiv_2406_04045.isSpanningSet_zmod_prod_two_mul`: Proposition 2.3.
* `Papers.arxiv_2406_04045.isSpanningSet_floor_ceil`,
  `Papers.arxiv_2406_04045.not_isSpanningSet_floor_ceil_c_one`,
  `Papers.arxiv_2406_04045.not_isSpanningSet_floor_ceil_lt`: Theorem 2.4 and its boundary
  counterexamples.
* `Papers.arxiv_2406_04045.exists_noncyclic_isSpanningSet_of_dvd_two_mul_add_one`,
  `Papers.arxiv_2406_04045.exists_noncyclic_isSpanningSet_two_mul_sq`,
  `Papers.arxiv_2406_04045.not_exists_noncyclic_isSpanningSet_one`: Corollary 2.5 and
  Theorem 1.7.

## Source correspondence

* Lemma 2.1 (`main.tex:232-241`):
  `card_indexSet2_filter_add_eq`, `card_indexSet2_filter_same_parity`,
  `card_indexSet2_filter_diff_parity`, `card_indexSet2`.
* Proposition 2.2 (`main.tex:248-252`): `isSpanningSet_pair_succ_zmod`.
* Theorem 1.5 (`main.tex:145-148`):
  `cyclic_card_le_of_ediam_addCayley_le`, `exists_cyclic_ediam_addCayley_le_max`.
* Proposition 2.3 (`main.tex:271-275`): `isSpanningSet_zmod_prod_two_mul`.
* Theorem 2.4 (`main.tex:294-298`): `isSpanningSet_floor_ceil`,
  `not_isSpanningSet_floor_ceil_c_one`, `not_isSpanningSet_floor_ceil_lt`.
* Corollary 2.5 (`main.tex:324-328`) & Theorem 1.7 (`main.tex:167-174`):
  `exists_noncyclic_isSpanningSet_of_dvd_two_mul_add_one`,
  `exists_noncyclic_isSpanningSet_two_mul_sq`, `not_exists_noncyclic_isSpanningSet_one`.

## Formalization Notes

Theorem 1.7(1) (`main.tex:167-170`) requires `2 ≤ s` because no noncyclic finite abelian group
admits a `1`-spanning 2-subset (`not_exists_noncyclic_isSpanningSet_one`). Theorem 2.4
(`main.tex:294-298`) requires `2 ≤ c ≤ s` because the `c = 1` case gives `⌈s / 1⌉ = s ≠ s + 1`
(and fails to span at `c = 1, s = 2`, see `not_isSpanningSet_floor_ceil_c_one`) while `s < c`
gives `k = 0` (`not_isSpanningSet_floor_ceil_lt`). See `README.md`.
-/

public section

namespace Papers.arxiv_2406_04045

open Finset SimpleGraph

/-! ### Lemma 2.1: Counting Lattice Points in `indexSet2 s` -/

section IndexSetCount

/-- **Lemma 2.1(1)** (`main.tex:236`):
For `1 ≤ s` and an integer `h` with `|h| ≤ s`, the number of ordered pairs `(λ₁, λ₂) ∈ indexSet2 s`
with `λ₁ + λ₂ = h` equals `s + 1` when `s - h` is even (i.e. `s` and `h` have the same parity)
and `s` otherwise. -/
theorem card_indexSet2_filter_add_eq {s : ℕ} (hs : 1 ≤ s) {h : ℤ} (hh : |h| ≤ (s : ℤ)) :
    ((indexSet2 s).filter (fun p ↦ p.1 + p.2 = h)).card =
      if Even ((s : ℤ) - h) then s + 1 else s := by
  have hh_b : -(s : ℤ) ≤ h ∧ h ≤ (s : ℤ) := abs_le.mp hh
  let lo : ℤ := -(((s : ℤ) - h) / 2)
  let hi : ℤ := ((s : ℤ) + h) / 2
  have hbij :
      (Finset.Icc lo hi).image (fun l₁ : ℤ ↦ (l₁, h - l₁)) =
        (indexSet2 s).filter (fun p ↦ p.1 + p.2 = h) := by
    ext ⟨l₁, l₂⟩
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter, mem_indexSet2_iff, lo, hi]
    constructor
    · rintro ⟨x, hx, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨?_, by ring⟩
      rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 (h - x) with hsub0 | hsub0
      · rw [abs_of_nonneg hx0, abs_of_nonneg hsub0]; omega
      · rw [abs_of_nonneg hx0, abs_of_nonpos hsub0]; omega
      · rw [abs_of_nonpos hx0, abs_of_nonneg hsub0]; omega
      · rw [abs_of_nonpos hx0, abs_of_nonpos hsub0]; omega
    · rintro ⟨habs, hsum⟩
      refine ⟨l₁, ?_, ?_⟩
      · rcases le_total 0 l₁ with hl1 | hl1 <;> rcases le_total 0 l₂ with hl2 | hl2
        · rw [abs_of_nonneg hl1, abs_of_nonneg hl2] at habs; omega
        · rw [abs_of_nonneg hl1, abs_of_nonpos hl2] at habs; omega
        · rw [abs_of_nonpos hl1, abs_of_nonneg hl2] at habs; omega
        · rw [abs_of_nonpos hl1, abs_of_nonpos hl2] at habs; omega
      · ext
        · dsimp
        · dsimp; omega
  have hinj : Function.Injective (fun l₁ : ℤ ↦ (l₁, h - l₁)) := fun a b hab ↦
    (Prod.mk.inj hab).1
  rw [← hbij, Finset.card_image_of_injective _ hinj, Int.card_Icc]
  dsimp [lo, hi]
  by_cases hev : Even ((s : ℤ) - h)
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hev hnot)]
    rcases hev with ⟨k, hk⟩
    omega
  · rw [ite_eq_right_iff.mpr (fun hev' ↦ absurd hev' hev)]
    have hmod : ((s : ℤ) - h) % 2 ≠ 0 := by
      intro h0
      exact hev ⟨((s : ℤ) - h) / 2, by omega⟩
    omega

/-- **Lemma 2.1(2), same-parity count** (`main.tex:237`):
For `1 ≤ s`, there are `(s + 1) ^ 2` pairs `(λ₁, λ₂) ∈ indexSet2 s` such that `s - (λ₁ + λ₂)`
is even. -/
theorem card_indexSet2_filter_same_parity {s : ℕ} (hs : 1 ≤ s) :
    ((indexSet2 s).filter (fun p ↦ Even ((s : ℤ) - (p.1 + p.2)))).card = (s + 1) ^ 2 := by
  let S := (indexSet2 s).filter (fun p ↦ Even ((s : ℤ) - (p.1 + p.2)))
  let t : Finset ℤ := (Finset.range (s + 1)).image (fun k : ℕ ↦ (s : ℤ) - 2 * (k : ℤ))
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ t := by
    intro p hp
    simp only [S, Finset.mem_filter, mem_indexSet2_iff] at hp
    rcases hp with ⟨habs, r, hr⟩
    have hsum_le : |p.1 + p.2| ≤ (s : ℤ) := (abs_add_le p.1 p.2).trans habs
    have hsum_bounds : -(s : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (s : ℤ) := abs_le.mp hsum_le
    have hr0 : 0 ≤ r := by omega
    let k : ℕ := r.toNat
    have hk_eq : (k : ℤ) = r := Int.toNat_of_nonneg hr0
    simp only [t, Finset.mem_image, Finset.mem_range]
    refine ⟨k, ?_, ?_⟩
    · have hk_lt : (k : ℤ) < ((s + 1 : ℕ) : ℤ) := by push_cast; omega
      exact Int.ofNat_lt.mp hk_lt
    · omega
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ ↦ p.1 + p.2) hmaps
  have hinj : Function.Injective (fun k : ℕ ↦ (s : ℤ) - 2 * (k : ℤ)) := fun a b hab ↦
    Nat.cast_injective (by linarith : (a : ℤ) = (b : ℤ))
  rw [hcard, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  have hterm :
      ∀ k ∈ Finset.range (s + 1),
        (S.filter (fun p ↦ p.1 + p.2 = (s : ℤ) - 2 * (k : ℤ))).card = s + 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hfilt :
        S.filter (fun p ↦ p.1 + p.2 = (s : ℤ) - 2 * (k : ℤ)) =
          (indexSet2 s).filter (fun p ↦ p.1 + p.2 = (s : ℤ) - 2 * (k : ℤ)) := by
      ext p
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp1, _⟩, hp3⟩
        exact ⟨hp1, hp3⟩
      · rintro ⟨hp1, hp2⟩
        refine ⟨⟨hp1, ⟨(k : ℤ), by omega⟩⟩, hp2⟩
    have hh : |(s : ℤ) - 2 * (k : ℤ)| ≤ (s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hev_k : Even ((s : ℤ) - ((s : ℤ) - 2 * (k : ℤ))) := ⟨(k : ℤ), by omega⟩
    rw [hfilt, card_indexSet2_filter_add_eq hs hh,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hev_k hnot)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **Lemma 2.1(2), opposite-parity count** (`main.tex:237`):
For `1 ≤ s`, there are `s ^ 2` pairs `(λ₁, λ₂) ∈ indexSet2 s` such that `s - (λ₁ + λ₂)` is odd. -/
theorem card_indexSet2_filter_diff_parity {s : ℕ} (hs : 1 ≤ s) :
    ((indexSet2 s).filter (fun p ↦ ¬ Even ((s : ℤ) - (p.1 + p.2)))).card = s ^ 2 := by
  let S := (indexSet2 s).filter (fun p ↦ ¬ Even ((s : ℤ) - (p.1 + p.2)))
  let t : Finset ℤ := (Finset.range s).image (fun k : ℕ ↦ (s : ℤ) - (2 * (k : ℤ) + 1))
  have hmaps : ∀ p ∈ S, p.1 + p.2 ∈ t := by
    intro p hp
    simp only [S, Finset.mem_filter, mem_indexSet2_iff] at hp
    rcases hp with ⟨habs, hnev⟩
    have hsum_le : |p.1 + p.2| ≤ (s : ℤ) := (abs_add_le p.1 p.2).trans habs
    have hsum_bounds : -(s : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (s : ℤ) := abs_le.mp hsum_le
    have hmod : ((s : ℤ) - (p.1 + p.2)) % 2 ≠ 0 := by
      intro h0
      exact hnev ⟨((s : ℤ) - (p.1 + p.2)) / 2, by omega⟩
    let r : ℤ := ((s : ℤ) - (p.1 + p.2) - 1) / 2
    have hr0 : 0 ≤ r := by omega
    let k : ℕ := r.toNat
    have hk_eq : (k : ℤ) = r := Int.toNat_of_nonneg hr0
    simp only [t, Finset.mem_image, Finset.mem_range]
    refine ⟨k, ?_, ?_⟩
    · have hk_lt : (k : ℤ) < (s : ℤ) := by omega
      exact Int.ofNat_lt.mp hk_lt
    · omega
  have hcard := Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ ↦ p.1 + p.2) hmaps
  have hinj : Function.Injective (fun k : ℕ ↦ (s : ℤ) - (2 * (k : ℤ) + 1)) := fun a b hab ↦
    Nat.cast_injective (by linarith : (a : ℤ) = (b : ℤ))
  rw [hcard, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
  have hterm :
      ∀ k ∈ Finset.range s,
        (S.filter (fun p ↦ p.1 + p.2 = (s : ℤ) - (2 * (k : ℤ) + 1))).card = s := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hnev_k : ¬ Even ((s : ℤ) - ((s : ℤ) - (2 * (k : ℤ) + 1))) := by
      rintro ⟨r, hr⟩
      omega
    have hfilt :
        S.filter (fun p ↦ p.1 + p.2 = (s : ℤ) - (2 * (k : ℤ) + 1)) =
          (indexSet2 s).filter (fun p ↦ p.1 + p.2 = (s : ℤ) - (2 * (k : ℤ) + 1)) := by
      ext p
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp1, _⟩, hp3⟩
        exact ⟨hp1, hp3⟩
      · rintro ⟨hp1, hp2⟩
        refine ⟨⟨hp1, ?_⟩, hp2⟩
        rw [hp2]
        exact hnev_k
    have hh : |(s : ℤ) - (2 * (k : ℤ) + 1)| ≤ (s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    rw [hfilt, card_indexSet2_filter_add_eq hs hh,
      ite_eq_right_iff.mpr (fun hev' ↦ absurd hev' hnev_k)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- **Lemma 2.1(3)** (`main.tex:239`):
For every `s : ℕ`, `indexSet2 s` has cardinality `2 * s ^ 2 + 2 * s + 1`. -/
theorem card_indexSet2 (s : ℕ) : (indexSet2 s).card = 2 * s ^ 2 + 2 * s + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : indexSet2 0 = {(0, 0)} := by
      ext p
      simp only [mem_indexSet2_iff, CharP.cast_eq_zero, Finset.mem_singleton, Prod.ext_iff]
      have h1 : |p.1| ≤ 0 ↔ p.1 = 0 := abs_nonpos_iff
      have h2 : |p.2| ≤ 0 ↔ p.2 = 0 := abs_nonpos_iff
      constructor
      · intro h
        exact ⟨h1.mp (by linarith [abs_nonneg p.2]), h2.mp (by linarith [abs_nonneg p.1])⟩
      · rintro ⟨hp1, hp2⟩
        simp [hp1, hp2]
    rw [h0, Finset.card_singleton]
    ring
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := indexSet2 s) (p := fun p ↦ Even ((s : ℤ) - (p.1 + p.2)))
    rw [card_indexSet2_filter_same_parity hs, card_indexSet2_filter_diff_parity hs] at hsplit
    linarith

end IndexSetCount

/-! ### Proposition 2.2 & Theorem 1.5: Cyclic Groups and `{s, s + 1}` -/

section CyclicConstructions

private lemma injOn_indexSet2_succ_linear {s : ℕ} (hs : 1 ≤ s) :
    Set.InjOn (fun p : ℤ × ℤ ↦ p.1 * (s : ℤ) + p.2 * ((s : ℤ) + 1))
      (indexSet2 s : Set (ℤ × ℤ)) := by
  suffices hle :
      ∀ p ∈ (indexSet2 s : Set (ℤ × ℤ)), ∀ q ∈ (indexSet2 s : Set (ℤ × ℤ)),
        q.2 ≤ p.2 → p.1 * (s : ℤ) + p.2 * ((s : ℤ) + 1) = q.1 * (s : ℤ) + q.2 * ((s : ℤ) + 1) →
          p = q by
    intro p hp q hq heq
    rcases le_total q.2 p.2 with hqp | hpq
    · exact hle p hp q hq hqp heq
    · exact (hle q hq p hp hpq heq.symm).symm
  intro p hp q hq hqp heq
  rw [Finset.mem_coe, mem_indexSet2_iff] at hp hq
  have hp1_b : -(s : ℤ) ≤ p.1 ∧ p.1 ≤ (s : ℤ) :=
    abs_le.mp (by linarith [abs_nonneg p.2])
  have hp2_b : -(s : ℤ) ≤ p.2 ∧ p.2 ≤ (s : ℤ) :=
    abs_le.mp (by linarith [abs_nonneg p.1])
  have hq1_b : -(s : ℤ) ≤ q.1 ∧ q.1 ≤ (s : ℤ) :=
    abs_le.mp (by linarith [abs_nonneg q.2])
  have hq2_b : -(s : ℤ) ≤ q.2 ∧ q.2 ≤ (s : ℤ) :=
    abs_le.mp (by linarith [abs_nonneg q.1])
  have hs_pos : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hprod_eq : (p.2 - q.2) * ((s : ℤ) + 1) = (q.1 - p.1) * (s : ℤ) := by linarith
  have hdvd : (s : ℤ) ∣ p.2 - q.2 := by
    refine ⟨(q.1 - p.1) - (p.2 - q.2), ?_⟩
    linarith
  rcases hdvd with ⟨d, hd⟩
  have hs_ne : (s : ℤ) ≠ 0 := by omega
  have hq1_p1 : q.1 - p.1 = d * ((s : ℤ) + 1) := by
    have hmul : (q.1 - p.1) * (s : ℤ) = (d * ((s : ℤ) + 1)) * (s : ℤ) := by
      calc
        (q.1 - p.1) * (s : ℤ) = (p.2 - q.2) * ((s : ℤ) + 1) := hprod_eq.symm
        _ = ((s : ℤ) * d) * ((s : ℤ) + 1) := by rw [hd]
        _ = (d * ((s : ℤ) + 1)) * (s : ℤ) := by ring
    exact mul_right_cancel₀ hs_ne hmul
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by
    have hlow : 0 ≤ (s : ℤ) * d := by omega
    have hhigh : (s : ℤ) * d ≤ 2 * (s : ℤ) := by omega
    have hd0 : 0 ≤ d := by nlinarith
    have hd2 : d ≤ 2 := by nlinarith
    omega
  rcases hd_cases with rfl | rfl | rfl
  · ext <;> omega
  · exfalso
    have hsum_pq : (p.2 - q.2) + (q.1 - p.1) = 2 * (s : ℤ) + 1 := by linarith
    have hp_neg : -p.1 + p.2 ≤ (s : ℤ) := by
      linarith [neg_le_abs p.1, le_abs_self p.2]
    have hq_pos : q.1 - q.2 ≤ (s : ℤ) := by
      linarith [le_abs_self q.1, neg_le_abs q.2]
    omega
  · exfalso
    omega

/-- For `2 ≤ n` and any `s : ℕ`, the elements `(s : ZMod n)` and `((s + 1 : ℕ) : ZMod n)` are
distinct, so `{(s : ZMod n), ((s + 1 : ℕ) : ZMod n)}` has cardinality `2`. -/
theorem card_pair_succ_zmod {s n : ℕ} (hn : 2 ≤ n) :
    ({(s : ZMod n), ((s + 1 : ℕ) : ZMod n)} : Finset (ZMod n)).card = 2 := by
  have : NeZero n := ⟨by omega⟩
  refine Finset.card_pair ?_
  intro h
  have h1 : (1 : ZMod n) = 0 := by
    calc
      (1 : ZMod n) = ((s + 1 : ℕ) : ZMod n) - (s : ZMod n) := by push_cast; ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_one'' (by omega : n ≠ 1), ZMod.val_zero] at hval
  omega

/-- **Proposition 2.2** (`main.tex:248-252`):
For all integers `1 ≤ s` and `2 ≤ n ≤ 2 * s ^ 2 + 2 * s + 1`, the 2-subset
`{(s : ZMod n), ((s + 1 : ℕ) : ZMod n)}` is an $s$-spanning set of `ZMod n`. -/
theorem isSpanningSet_pair_succ_zmod {s n : ℕ} (hs : 1 ≤ s) (hn2 : 2 ≤ n)
    (hn : n ≤ 2 * s ^ 2 + 2 * s + 1) :
    IsSpanningSet s ({(s : ZMod n), ((s + 1 : ℕ) : ZMod n)} : Finset (ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 * (s : ℤ) + p.2 * ((s : ℤ) + 1)
  let B : ℤ := (s : ℤ) ^ 2 + (s : ℤ)
  have himg_sub : (indexSet2 s).image φ ⊆ Finset.Icc (-B) B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    rw [mem_indexSet2_iff] at hp
    rw [Finset.mem_Icc]
    have habs_le : |φ p| ≤ B := by
      calc
        |φ p| ≤ |p.1 * (s : ℤ)| + |p.2 * ((s : ℤ) + 1)| := abs_add_le _ _
        _ = |p.1| * |(s : ℤ)| + |p.2| * |(s : ℤ) + 1| := by rw [abs_mul, abs_mul]
        _ = |p.1| * (s : ℤ) + |p.2| * ((s : ℤ) + 1) := by
              rw [abs_of_nonneg (Int.natCast_nonneg s),
                abs_of_nonneg (by positivity : (0 : ℤ) ≤ (s : ℤ) + 1)]
        _ ≤ (|p.1| + |p.2|) * ((s : ℤ) + 1) := by nlinarith [abs_nonneg p.1]
        _ ≤ (s : ℤ) * ((s : ℤ) + 1) := by nlinarith
        _ = B := by dsimp [B]; ring
    exact abs_le.mp habs_le
  have himg_card : ((indexSet2 s).image φ).card = (Finset.Icc (-B) B).card := by
    rw [Finset.card_image_of_injOn (injOn_indexSet2_succ_linear hs), card_indexSet2, Int.card_Icc]
    dsimp [B]
    have hsq : 0 ≤ (s : ℤ) ^ 2 := sq_nonneg _
    have hcard_eq :
        (((s : ℤ) ^ 2 + (s : ℤ) + 1 - -((s : ℤ) ^ 2 + (s : ℤ))).toNat : ℤ) =
          (2 * s ^ 2 + 2 * s + 1 : ℕ) := by
      push_cast
      omega
    exact Nat.cast_injective hcard_eq.symm
  have himg_eq : (indexSet2 s).image φ = Finset.Icc (-B) B :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hn_nat : n ≤ 2 * (s ^ 2 + s) + 1 := by linarith
  have hn_int : (n : ℤ) ≤ 2 * ((s : ℤ) ^ 2 + (s : ℤ)) + 1 := by exact_mod_cast hn_nat
  let I : Finset ℤ := Finset.Ico (-B) (-B + (n : ℤ))
  have hI_inj : Set.InjOn (fun m : ℤ ↦ (m : ZMod n)) (I : Set ℤ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hdvd : (n : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).mp hab
    rcases hdvd with ⟨d, hd⟩
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd
    omega
  have hI_surj : I.image (fun m : ℤ ↦ (m : ZMod n)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hI_inj, Int.card_Ico, ZMod.card]
    dsimp [B] at hn_int ⊢
    omega
  rw [isSpanningSet_pair_iff]
  intro g
  have hg_mem : g ∈ I.image (fun m : ℤ ↦ (m : ZMod n)) := by
    rw [hI_surj]
    exact Finset.mem_univ g
  rcases Finset.mem_image.mp hg_mem with ⟨m, hmI, rfl⟩
  rw [Finset.mem_Ico] at hmI
  have hm_icc : m ∈ Finset.Icc (-B) B := by
    rw [Finset.mem_Icc]
    dsimp [B] at hmI ⊢
    omega
  rw [← himg_eq, Finset.mem_image] at hm_icc
  rcases hm_icc with ⟨p, hp_idx, hp_val⟩
  rw [mem_indexSet2_iff] at hp_idx
  refine ⟨p.1, p.2, hp_idx, ?_⟩
  have hcast : ((φ p : ℤ) : ZMod n) = (m : ZMod n) := by rw [hp_val]
  calc
    p.1 • (s : ZMod n) + p.2 • ((s + 1 : ℕ) : ZMod n)
      = ((φ p : ℤ) : ZMod n) := by
          dsimp [φ]
          simp only [zsmul_eq_mul]
          push_cast
          ring
    _ = (m : ZMod n) := hcast

/-- Any finite abelian group admitting an $s$-spanning 2-subset has order at most
`2 * s ^ 2 + 2 * s + 1`. -/
theorem card_le_of_isSpanningSet_two {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    {A : Finset G} (hA : A.card = 2) (hspan : IsSpanningSet s A) :
    Fintype.card G ≤ 2 * s ^ 2 + 2 * s + 1 := by
  classical
  rcases Finset.card_eq_two.mp hA with ⟨a₁, a₂, _, rfl⟩
  rw [isSpanningSet_pair_iff] at hspan
  let f : ℤ × ℤ → G := fun p ↦ p.1 • a₁ + p.2 • a₂
  have hsub : (Finset.univ : Finset G) ⊆ (indexSet2 s).image f := by
    intro g _
    rcases hspan g with ⟨l₁, l₂, hl, rfl⟩
    exact Finset.mem_image.mpr ⟨(l₁, l₂), mem_indexSet2_iff.mpr hl, rfl⟩
  calc
    Fintype.card G = (Finset.univ : Finset G).card := (Finset.card_univ).symm
    _ ≤ ((indexSet2 s).image f).card := Finset.card_le_card hsub
    _ ≤ (indexSet2 s).card := Finset.card_image_le
    _ = 2 * s ^ 2 + 2 * s + 1 := card_indexSet2 s

/-- **Theorem 1.5, upper bound** (`main.tex:145-148`):
For `1 ≤ s`, any finite cyclic group `G` admitting a 2-subset `A` whose undirected Cayley graph
`SimpleGraph.addCayley (A : Set G)` has extended diameter at most `s` has order at most
`2 * s ^ 2 + 2 * s + 1`. -/
theorem cyclic_card_le_of_ediam_addCayley_le {G : Type*} [AddCommGroup G] [Fintype G]
    (_hG : IsAddCyclic G) {s : ℕ} (_hs : 1 ≤ s) {A : Finset G} (hA : A.card = 2)
    (hdiam : (addCayley (A : Set G)).ediam ≤ s) :
    Fintype.card G ≤ 2 * s ^ 2 + 2 * s + 1 :=
  card_le_of_isSpanningSet_two hA (isSpanningSet_iff_ediam_addCayley_le.mpr hdiam)

/-- **Theorem 1.5, sharpness** (`main.tex:145-148`):
For `1 ≤ s`, `ZMod (2 * s ^ 2 + 2 * s + 1)` is cyclic of order `2 * s ^ 2 + 2 * s + 1` and
possesses a 2-subset `A` which is $s$-spanning (equivalently,
`(SimpleGraph.addCayley A).ediam ≤ s`). -/
theorem exists_cyclic_ediam_addCayley_le_max {s : ℕ} (hs : 1 ≤ s) :
    let N := 2 * s ^ 2 + 2 * s + 1
    IsAddCyclic (ZMod N) ∧ Fintype.card (ZMod N) = N ∧
      ∃ A : Finset (ZMod N), A.card = 2 ∧ IsSpanningSet s A ∧
        (addCayley (A : Set (ZMod N))).ediam ≤ s := by
  intro N
  have hN2 : 2 ≤ N := by dsimp [N]; nlinarith
  have : NeZero N := ⟨by omega⟩
  refine ⟨inferInstance, ZMod.card N,
    {(s : ZMod N), ((s + 1 : ℕ) : ZMod N)},
    card_pair_succ_zmod hN2,
    isSpanningSet_pair_succ_zmod hs hN2 le_rfl,
    isSpanningSet_iff_ediam_addCayley_le.mp (isSpanningSet_pair_succ_zmod hs hN2 le_rfl)⟩

end CyclicConstructions

/-! ### Proposition 2.3 & Theorem 2.4: Noncyclic Constructions -/

section NoncyclicConstructions

private lemma exists_pair_zmod_prod_two_mul_of_le {s : ℕ} {a b : ℤ}
    (ha0 : 0 ≤ a) (has : a < (s : ℤ)) (hb0 : 0 ≤ b) (hbs : b ≤ (s : ℤ)) :
    ∃ l₁ l₂ : ℤ, |l₁| + |l₂| ≤ (s : ℤ) ∧
      ((l₂ : ZMod s), ((l₁ + l₂ : ℤ) : ZMod (2 * s))) = ((a : ZMod s), (b : ZMod (2 * s))) := by
  by_cases hab : a ≤ b
  · have h1 : |b - a| = b - a := abs_of_nonneg (by omega)
    have h2 : |a| = a := abs_of_nonneg ha0
    refine ⟨b - a, a, by rw [h1, h2]; omega, ?_⟩
    ext <;> simp [sub_add_cancel]
  · by_cases h2ab : 2 * a - (s : ℤ) ≤ b
    · have h1 : |b - a| = a - b :=
        (abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hab))).trans (neg_sub b a)
      have h2 : |a| = a := abs_of_nonneg ha0
      refine ⟨b - a, a, by rw [h1, h2]; linarith, ?_⟩
      ext <;> simp [sub_add_cancel]
    · have h1 : |b - a + (s : ℤ)| = b - a + (s : ℤ) := abs_of_nonneg (by omega)
      have h2 : |a - (s : ℤ)| = (s : ℤ) - a := by
        rw [abs_of_nonpos (by omega), neg_sub]
      refine ⟨b - a + (s : ℤ), a - (s : ℤ), by rw [h1, h2]; linarith, ?_⟩
      ext
      · simp
      · have hsum : b - a + (s : ℤ) + (a - (s : ℤ)) = b := by ring
        simp [hsum]

/-- **Proposition 2.3** (`main.tex:271-275`):
For every integer `1 ≤ s`,
`{((0 : ZMod s), (1 : ZMod (2 * s))), ((1 : ZMod s), (1 : ZMod (2 * s)))}`
is an $s$-spanning set of `ZMod s × ZMod (2 * s)`. -/
theorem isSpanningSet_zmod_prod_two_mul {s : ℕ} (hs : 1 ≤ s) :
    IsSpanningSet s
      ({((0 : ZMod s), (1 : ZMod (2 * s))),
        ((1 : ZMod s), (1 : ZMod (2 * s)))} : Finset (ZMod s × ZMod (2 * s))) := by
  have : NeZero s := ⟨by omega⟩
  have : NeZero (2 * s) := ⟨by omega⟩
  rw [isSpanningSet_pair_iff]
  rintro ⟨x, y⟩
  by_cases hy : y.val ≤ s
  · rcases exists_pair_zmod_prod_two_mul_of_le (s := s) (a := (x.val : ℤ)) (b := (y.val : ℤ))
      (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (ZMod.val_lt x))
      (Int.natCast_nonneg _) (Int.ofNat_le.mpr hy) with ⟨l₁, l₂, hl, heq⟩
    refine ⟨l₁, l₂, hl, ?_⟩
    rcases Prod.mk.inj heq with ⟨hx, hy'⟩
    norm_cast at hx hy'
    rw [ZMod.natCast_zmod_val] at hx hy'
    ext
    · simpa [zsmul_eq_mul] using hx
    · simpa [zsmul_eq_mul] using hy'
  · have hy_gt : s < y.val := Nat.lt_of_not_ge hy
    have hy_lt : y.val < 2 * s := ZMod.val_lt y
    have hx_lt : x.val < s := ZMod.val_lt x
    let a : ℤ := if x.val = 0 then 0 else (s : ℤ) - (x.val : ℤ)
    let b : ℤ := 2 * (s : ℤ) - (y.val : ℤ)
    have ha0 : 0 ≤ a := by dsimp [a]; split_ifs <;> omega
    have has : a < (s : ℤ) := by dsimp [a]; split_ifs <;> omega
    rcases exists_pair_zmod_prod_two_mul_of_le (s := s) (a := a) (b := b) ha0 has (by omega)
      (by omega) with ⟨l₁, l₂, hl, heq⟩
    refine ⟨-l₁, -l₂, by simpa [abs_neg] using hl, ?_⟩
    rcases Prod.mk.inj heq with ⟨hx, hy'⟩
    have ha_eq : (a : ZMod s) = -x := by
      dsimp [a]
      split_ifs with hx0
      · have hx_zero : x = 0 := (ZMod.val_eq_zero x).mp hx0
        simp [hx_zero]
      · have hs0 : ((s : ℕ) : ZMod s) = 0 := ZMod.natCast_self s
        push_cast
        rw [hs0, ZMod.natCast_zmod_val, zero_sub]
    have hb_eq : (b : ZMod (2 * s)) = -y := by
      dsimp [b]
      have h2s : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
      push_cast at h2s ⊢
      rw [h2s, ZMod.natCast_zmod_val, zero_sub]
    ext
    · have hx2 : -((l₂ : ZMod s)) = x := by
        rw [hx, ha_eq, neg_neg]
      simpa [zsmul_eq_mul] using hx2
    · have hy2 : -(((l₁ + l₂ : ℤ) : ZMod (2 * s))) = y := by
        rw [hy', hb_eq, neg_neg]
      have hcast : (((-l₁ + -l₂ : ℤ) : ZMod (2 * s))) = -(((l₁ + l₂ : ℤ) : ZMod (2 * s))) := by
        push_cast
        ring
      calc
        ((-l₁ : ℤ) • (1 : ZMod (2 * s)) + (-l₂ : ℤ) • (1 : ZMod (2 * s)))
          = (((-l₁ + -l₂ : ℤ) : ZMod (2 * s))) := by simp only [zsmul_eq_mul]; push_cast; ring
        _ = -(((l₁ + l₂ : ℤ) : ZMod (2 * s))) := hcast
        _ = y := hy2

/-- **Theorem 2.4** (`main.tex:294-298`):
Let `2 ≤ c ≤ s` with `c - 1 ≤ 2 * (s % c)`, and set `u = s / c`, `v = u + 1` (`= ⌈s / c⌉`), and
`k = 2 * u * v`. Then `ZMod c × ZMod (c * k)` is $s$-regular via `{(1, u), (1, v)}`. -/
theorem isSpanningSet_floor_ceil {c s : ℕ} (hc : 2 ≤ c) (hcs : c ≤ s)
    (hrem : c - 1 ≤ 2 * (s % c)) :
    let u := s / c
    let v := u + 1
    let k := 2 * u * v
    IsSRegular c k s ∧
      IsSpanningSet s
        ({((1 : ZMod c), (u : ZMod (c * k))),
          ((1 : ZMod c), (v : ZMod (c * k)))} : Finset (ZMod c × ZMod (c * k))) := by
  intro u v k
  have hu_pos : 1 ≤ u := Nat.div_pos hcs (by omega)
  have hk_pos : 1 ≤ k := by dsimp [k, v]; nlinarith
  have : NeZero c := ⟨by omega⟩
  have : NeZero (c * k) := ⟨by nlinarith⟩
  let g₁ : ZMod c × ZMod (c * k) := ((1 : ZMod c), (u : ZMod (c * k)))
  let g₂ : ZMod c × ZMod (c * k) := ((1 : ZMod c), (v : ZMod (c * k)))
  let ψ : ℤ × ℤ → ZMod c × ZMod (c * k) := fun p ↦ p.1 • g₁ + p.2 • g₂
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (-((c * v : ℕ) : ℤ) + 1) ((c * v : ℕ) : ℤ) ×ˢ
      Finset.Icc (0 : ℤ) (((c * u : ℕ) : ℤ) - 1)
  have hB_inj : Set.InjOn ψ (B : Set (ℤ × ℤ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp hq
    have h1 : ((p.1 + p.2 : ℤ) : ZMod c) = ((q.1 + q.2 : ℤ) : ZMod c) := by
      have hfst := congrArg Prod.fst heq
      dsimp [ψ, g₁, g₂] at hfst
      simpa [zsmul_eq_mul, add_mul] using hfst
    have h2 :
        ((p.1 * (u : ℤ) + p.2 * (v : ℤ) : ℤ) : ZMod (c * k)) =
          ((q.1 * (u : ℤ) + q.2 * (v : ℤ) : ℤ) : ZMod (c * k)) := by
      have hsnd := congrArg Prod.snd heq
      dsimp [ψ, g₁, g₂] at hsnd
      simpa [zsmul_eq_mul] using hsnd
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp h1 with ⟨d₁, hd₁⟩
    rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (c * k)).mp h2 with ⟨d₂, hd₂⟩
    have hv_eq : (v : ℤ) = (u : ℤ) + 1 := Nat.cast_succ u
    have hcu_dvd_p2 : ((c * u : ℕ) : ℤ) ∣ q.2 - p.2 := by
      refine ⟨d₂ * (2 * (v : ℤ)) - d₁, ?_⟩
      have hck : ((c * k : ℕ) : ℤ) = ((c * u : ℕ) : ℤ) * (2 * (v : ℤ)) := by
        dsimp [k]; ring
      have hcu_cast : ((c * u : ℕ) : ℤ) = (c : ℤ) * (u : ℤ) := by push_cast; ring
      rw [hck] at hd₂
      rw [hcu_cast] at hd₂ ⊢
      calc
        q.2 - p.2 =
            (q.1 * (u : ℤ) + q.2 * (v : ℤ) - (p.1 * (u : ℤ) + p.2 * (v : ℤ))) -
              (q.1 + q.2 - (p.1 + p.2)) * (u : ℤ) := by rw [hv_eq]; ring
        _ = (c : ℤ) * (u : ℤ) * (2 * (v : ℤ)) * d₂ - ((c : ℤ) * d₁) * (u : ℤ) := by
              rw [hd₂, hd₁]
        _ = (c : ℤ) * (u : ℤ) * (d₂ * (2 * (v : ℤ)) - d₁) := by ring
    rcases hcu_dvd_p2 with ⟨e₂, he₂⟩
    have he2_zero : e₂ = 0 := by nlinarith
    have hp2_eq : p.2 = q.2 := by nlinarith
    have h2cv_dvd_p1 : (2 * ((c * v : ℕ) : ℤ)) ∣ q.1 - p.1 := by
      have h2cv : (2 * ((c * v : ℕ) : ℤ)) * (u : ℤ) = ((c * k : ℕ) : ℤ) := by
        dsimp [k]; ring
      have hu_ne : (u : ℤ) ≠ 0 := by positivity
      have hm : (2 * ((c * v : ℕ) : ℤ) * d₂) * (u : ℤ) = (q.1 - p.1) * (u : ℤ) := by
        calc
          (2 * ((c * v : ℕ) : ℤ) * d₂) * (u : ℤ)
            = ((c * k : ℕ) : ℤ) * d₂ := by rw [← h2cv]; ring
          _ = q.1 * (u : ℤ) + q.2 * (v : ℤ) - (p.1 * (u : ℤ) + p.2 * (v : ℤ)) := hd₂.symm
          _ = (q.1 - p.1) * (u : ℤ) := by rw [hp2_eq]; ring
      exact ⟨d₂, mul_right_cancel₀ hu_ne hm.symm⟩
    rcases h2cv_dvd_p1 with ⟨e₁, he₁⟩
    have he1_zero : e₁ = 0 := by nlinarith
    have hp1_eq : p.1 = q.1 := by nlinarith
    exact Prod.ext hp1_eq hp2_eq
  have hB_surj : B.image ψ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hB_inj, Finset.card_product, Int.card_Icc, Int.card_Icc,
      Fintype.card_prod, ZMod.card, ZMod.card]
    dsimp [k]
    have h1 : (((c * v : ℕ) : ℤ) + 1 - (-((c * v : ℕ) : ℤ) + 1)).toNat = 2 * (c * v) := by
      omega
    have h2 : (((c * u : ℕ) : ℤ) - 1 + 1 - 0).toNat = c * u := by omega
    zify at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hspan : IsSpanningSet s ({g₁, g₂} : Finset (ZMod c × ZMod (c * k))) := by
    rw [isSpanningSet_pair_iff]
    intro g
    have hg_mem : g ∈ B.image ψ := by
      rw [hB_surj]
      exact Finset.mem_univ g
    rcases Finset.mem_image.mp hg_mem with ⟨⟨l₁, l₂⟩, hpB, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hpB
    rcases hpB with ⟨hl1, hl2⟩
    by_cases hle : |l₁| + |l₂| ≤ (s : ℤ)
    · exact ⟨l₁, l₂, hle, rfl⟩
    · have hdiv_mod : s = c * u + s % c := (Nat.div_add_mod s c).symm
      have hcv_eq : c * v = c * u + c := by dsimp [v]; ring
      have hsum_nat : c * v + c * u ≤ 2 * s + 1 := by omega
      have hsum_bound : ((c * v : ℕ) : ℤ) + ((c * u : ℕ) : ℤ) ≤ 2 * (s : ℤ) + 1 := by
        exact_mod_cast hsum_nat
      let eps : ℤ := if 0 ≤ l₁ then 1 else -1
      let l₁' : ℤ := l₁ - eps * ((c * v : ℕ) : ℤ)
      let l₂' : ℤ := l₂ - ((c * u : ℕ) : ℤ)
      refine ⟨l₁', l₂', ?_, ?_⟩
      · have hl2_abs : |l₂| = l₂ := abs_of_nonneg hl2.1
        have hl2'_abs : |l₂'| = ((c * u : ℕ) : ℤ) - l₂ := by
          dsimp [l₂']
          rw [abs_of_nonpos (by omega), neg_sub]
        by_cases hl1_sign : 0 ≤ l₁
        · have hl1_abs : |l₁| = l₁ := abs_of_nonneg hl1_sign
          have hl1'_abs : |l₁'| = ((c * v : ℕ) : ℤ) - l₁ := by
            dsimp [l₁', eps]
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hl1_sign hnot), one_mul,
              abs_of_nonpos (by omega), neg_sub]
          rw [hl1'_abs, hl2'_abs]
          omega
        · have hl1_abs : |l₁| = -l₁ := abs_of_nonpos (by omega)
          have hl1'_abs : |l₁'| = ((c * v : ℕ) : ℤ) + l₁ := by
            dsimp [l₁', eps]
            rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hl1_sign)]
            have hnonneg : 0 ≤ l₁ - -1 * ((c : ℤ) * (v : ℤ)) := by push_cast at hl1; omega
            rw [abs_of_nonneg hnonneg]
            ring
          rw [hl1'_abs, hl2'_abs]
          omega
      · have h1_mod : ((l₁' + l₂' : ℤ) : ZMod c) = ((l₁ + l₂ : ℤ) : ZMod c) := by
          refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mpr ?_
          refine ⟨eps * (v : ℤ) + (u : ℤ), ?_⟩
          dsimp [l₁', l₂']
          ring
        have h2_mod :
            ((l₁' * (u : ℤ) + l₂' * (v : ℤ) : ℤ) : ZMod (c * k)) =
              ((l₁ * (u : ℤ) + l₂ * (v : ℤ) : ℤ) : ZMod (c * k)) := by
          refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (c * k)).mpr ?_
          have heps_even : 2 ∣ eps + 1 := by
            dsimp [eps]
            split_ifs <;> omega
          rcases heps_even with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          have hk_cast : (k : ℤ) = 2 * (u : ℤ) * (v : ℤ) := by dsimp [k]
          dsimp [l₁', l₂']
          rw [hk_cast]
          calc
            l₁ * (u : ℤ) + l₂ * (v : ℤ) -
                ((l₁ - eps * ((c : ℤ) * (v : ℤ))) * (u : ℤ) +
                  (l₂ - (c : ℤ) * (u : ℤ)) * (v : ℤ))
              = (eps + 1) * (c : ℤ) * (u : ℤ) * (v : ℤ) := by ring
            _ = (2 * m) * (c : ℤ) * (u : ℤ) * (v : ℤ) := by rw [hm]
            _ = (c : ℤ) * (2 * (u : ℤ) * (v : ℤ)) * m := by ring
        dsimp [ψ]
        ext
        · dsimp [g₁, g₂]
          simpa [zsmul_eq_mul, add_mul] using h1_mod
        · dsimp [g₁, g₂]
          simpa [zsmul_eq_mul] using h2_mod
  exact ⟨⟨u, v, hspan⟩, hspan⟩

/-- Counterexample for Theorem 2.4 (`main.tex:294-298`) at `c = 1, s = 2`: here
`s % c = 0 ≥ (c - 1) / 2`, `u = ⌊2 / 1⌋ = 2`, `v = ⌈2 / 1⌉ = 2`, and `k = 2 * u * v = 8`, yet
`{(1, 2), (1, 2)}` only spans elements with even second coordinate in `ZMod 1 × ZMod 8`. -/
theorem not_isSpanningSet_floor_ceil_c_one :
    ¬ IsSpanningSet 2
      ({((1 : ZMod 1), (2 : ZMod 8)),
        ((1 : ZMod 1), (2 : ZMod 8))} : Finset (ZMod 1 × ZMod 8)) := by
  rw [isSpanningSet_pair_iff]
  intro h
  rcases h ((0 : ZMod 1), (1 : ZMod 8)) with ⟨l₁, l₂, _, hsum⟩
  have h2 := congrArg Prod.snd hsum
  have h2_int : ((l₁ * 2 + l₂ * 2 : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) := by
    simpa [zsmul_eq_mul] using h2
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp h2_int with ⟨d, hd⟩
  omega

/-- Counterexample for Theorem 2.4 (`main.tex:294-298`) when `s < c` (`c = 3, s = 1`): here
`s % c = 1 ≥ (c - 1) / 2 = 1`, `u = ⌊1 / 3⌋ = 0`, `v = ⌈1 / 3⌉ = 1`, and `k = 2 * u * v = 0`,
so `ZMod 3 × ZMod (3 * 0)` is infinite and `{(1, 0), (1, 1)}` is not `1`-spanning. -/
theorem not_isSpanningSet_floor_ceil_lt :
    Infinite (ZMod 3 × ZMod (3 * 0)) ∧
      ¬ IsSpanningSet 1
        ({((1 : ZMod 3), (0 : ZMod (3 * 0))),
          ((1 : ZMod 3), (1 : ZMod (3 * 0)))} : Finset (ZMod 3 × ZMod (3 * 0))) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_zero]
    exact Infinite.of_injective (fun n : ℤ ↦ ((0 : ZMod 3), (n : ZMod 0)))
      (fun _ _ h ↦ congrArg Prod.snd h)
  · rw [isSpanningSet_pair_iff]
    intro h
    rcases h ((0 : ZMod 3), (2 : ZMod (3 * 0))) with ⟨l₁, l₂, hl, hsum⟩
    have h2 := congrArg Prod.snd hsum
    change l₁ * (0 : ℤ) + l₂ * (1 : ℤ) = (2 : ℤ) at h2
    simp only [mul_zero, zero_add, mul_one] at h2
    rw [h2] at hl
    norm_num at hl
    linarith [abs_nonneg l₁]

end NoncyclicConstructions

/-! ### Corollary 2.5 & Theorem 1.7: Noncyclic Lower Bounds -/

section NoncyclicBounds

private lemma not_isAddCyclic_zmod_prod_mul {c k : ℕ} (hc : 2 ≤ c) (hk : 1 ≤ k) :
    ¬ IsAddCyclic (ZMod c × ZMod (c * k)) := by
  have : NeZero c := ⟨by omega⟩
  have : NeZero (c * k) := ⟨by nlinarith⟩
  intro hcyc
  rcases hcyc.exists_generator with ⟨g, hg⟩
  have hck_smul : ∀ x : ZMod c × ZMod (c * k), (c * k) • x = 0 := by
    intro x
    ext
    · have hmul : (c * k) • x.1 = (k * c) • x.1 := congrArg (· • x.1) (Nat.mul_comm c k)
      change (c * k) • x.1 = 0
      rw [hmul, mul_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change (c * k) • x.2 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hord_le : addOrderOf g ≤ c * k :=
    addOrderOf_le_of_nsmul_eq_zero (by nlinarith) (hck_smul g)
  have hcard_eq : addOrderOf g = Nat.card (ZMod c × ZMod (c * k)) :=
    addOrderOf_eq_card_of_forall_mem_zmultiples hg
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card] at hcard_eq
  nlinarith

/-- **Corollary 2.5 & Theorem 1.7(2)** (`main.tex:324-328`, `main.tex:171`):
For `1 ≤ s`, if `2 * s + 1` is composite and `p` is a prime divisor of `2 * s + 1`, there exists
`k ≥ 1` such that `G = ZMod p × ZMod (p * k)` is noncyclic of order
`2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2` and $s$-regular (hence admits an $s$-spanning 2-subset). -/
theorem exists_noncyclic_isSpanningSet_of_dvd_two_mul_add_one {s p : ℕ} (_hs : 1 ≤ s)
    (hcomp : ¬ Nat.Prime (2 * s + 1)) (hp : Nat.Prime p) (hdvd : p ∣ 2 * s + 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      ¬ IsAddCyclic (ZMod p × ZMod (p * k)) ∧
      Nat.card (ZMod p × ZMod (p * k)) = 2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2 ∧
      IsSRegular p k s ∧
      ∃ A : Finset (ZMod p × ZMod (p * k)), A.card = 2 ∧ IsSpanningSet s A := by
  rcases hdvd with ⟨t, ht⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have ht_odd : t % 2 = 1 := by
    have hmod2 := congrArg (· % 2) ht
    simp only [Nat.mul_add_mod_self_left, Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod] at hmod2
    omega
  have ht_ne1 : t ≠ 1 := by
    rintro rfl
    rw [mul_one] at ht
    rw [ht] at hcomp
    exact hcomp hp
  have hp3 : 3 ≤ p := by omega
  have ht3 : 3 ≤ t := by omega
  let a := p / 2
  let b := t / 2
  have hp_div_mod : 2 * a + p % 2 = p := Nat.div_add_mod p 2
  have ht_div_mod : 2 * b + t % 2 = t := Nat.div_add_mod t 2
  have hp_eq : p = 2 * a + 1 := by linarith
  have ht_eq : t = 2 * b + 1 := by linarith
  have hs_eq : s = p * b + a := by nlinarith
  have hs_div : s / p = b := by
    rw [hs_eq, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : a < p), add_zero]
  have hs_mod : s % p = a := by
    rw [hs_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : a < p)]
  have hps : p ≤ s := by nlinarith
  have hrem : p - 1 ≤ 2 * (s % p) := by omega
  let k := 2 * (s / p) * (s / p + 1)
  have hk_pos : 1 ≤ k := by dsimp [k]; rw [hs_div]; nlinarith
  have : NeZero p := ⟨by omega⟩
  have : NeZero (p * k) := ⟨by nlinarith⟩
  have hreg : IsSRegular p k s := (isSpanningSet_floor_ceil (by omega : 2 ≤ p) hps hrem).1
  rcases hreg.exists_ne (by omega : 2 ≤ p) hk_pos with ⟨u, v, huv_ne, hspan⟩
  refine ⟨k, hk_pos, not_isAddCyclic_zmod_prod_mul (by omega : 2 ≤ p) hk_pos, ?_, hreg,
    {((1 : ZMod p), u), ((1 : ZMod p), v)}, ?_, hspan⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
    have hp_sq_sub : (p ^ 2 - 1) / 2 = 2 * a * (a + 1) := by
      have hp_sq : p ^ 2 = 2 * (2 * a * (a + 1)) + 1 := by rw [hp_eq]; ring
      rw [hp_sq]
      omega
    rw [hp_sq_sub]
    dsimp [k]
    rw [hs_div]
    have hle_sub : 2 * a * (a + 1) ≤ 2 * s ^ 2 + 2 * s := by nlinarith
    zify [hle_sub]
    have hp_int : (p : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast hp_eq
    have hs_int : (s : ℤ) = (p : ℤ) * (b : ℤ) + (a : ℤ) := by exact_mod_cast hs_eq
    rw [hs_int, hp_int]
    ring
  · refine Finset.card_pair ?_
    intro h
    exact huv_ne (congrArg Prod.snd h)

/-- **Theorem 1.7(1)** (`main.tex:170`):
For every `2 ≤ s`, `ZMod s × ZMod (2 * s)` is a noncyclic finite abelian group of order `2 * s ^ 2`
admitting an $s$-spanning 2-subset. -/
theorem exists_noncyclic_isSpanningSet_two_mul_sq {s : ℕ} (hs : 2 ≤ s) :
    ¬ IsAddCyclic (ZMod s × ZMod (2 * s)) ∧
      Nat.card (ZMod s × ZMod (2 * s)) = 2 * s ^ 2 ∧
      ∃ A : Finset (ZMod s × ZMod (2 * s)), A.card = 2 ∧ IsSpanningSet s A := by
  have : NeZero s := ⟨by omega⟩
  have : NeZero (2 * s) := ⟨by omega⟩
  have hnc : ¬ IsAddCyclic (ZMod s × ZMod (2 * s)) := by
    rw [Nat.mul_comm 2 s]
    exact not_isAddCyclic_zmod_prod_mul hs (by decide : 1 ≤ 2)
  refine ⟨hnc, ?_,
    {((0 : ZMod s), (1 : ZMod (2 * s))), ((1 : ZMod s), (1 : ZMod (2 * s)))}, ?_,
    isSpanningSet_zmod_prod_two_mul (by omega)⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
    ring
  · refine Finset.card_pair ?_
    intro h
    have h1 : ((0 : ZMod s)).val = ((1 : ZMod s)).val := congrArg (fun p ↦ p.1.val) h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : s ≠ 1)] at h1
    omega

/-- Base case `s = 1` for Theorem 1.7: no noncyclic finite abelian group admits a `1`-spanning
2-subset (since any such group has order at most `a(2, 1) = 5`, and the unique noncyclic group of
order `≤ 5` has exponent `2`, so the `1`-span of any 2-subset `{a₁, a₂}` is contained in
`{0, a₁, a₂}` of size at most `3`). -/
theorem not_exists_noncyclic_isSpanningSet_one {G : Type*} [AddCommGroup G] [Finite G]
    (hG : ¬ IsAddCyclic G) (A : Finset G) (hA : A.card = 2) :
    ¬ IsSpanningSet 1 A := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro hspan
  have hle5 : Fintype.card G ≤ 5 := by
    simpa using card_le_of_isSpanningSet_two hA hspan
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hcard4 : Fintype.card G = 4 := by
    interval_cases hcard : Fintype.card G
    · exfalso
      have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact hG inferInstance
    · exfalso
      have : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact hG (isAddCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hcard))
    · exfalso
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact hG (isAddCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hcard))
    · rfl
    · exfalso
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      exact hG (isAddCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hcard))
  have hexp2 : ∀ x : G, x + x = 0 := by
    intro x
    have hdvd : addOrderOf x ∣ 4 := hcard4 ▸ addOrderOf_dvd_card
    have hord_ne4 : addOrderOf x ≠ 4 := by
      intro h4
      have hcard_eq : addOrderOf x = Nat.card G :=
        h4.trans (hcard4.symm.trans Nat.card_eq_fintype_card.symm)
      exact hG (isAddCyclic_of_addOrderOf_eq_card x hcard_eq)
    have hord_dvd2 : addOrderOf x ∣ 2 := by
      have hle4 : addOrderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      have hord_pos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd (by decide)
      interval_cases hord : addOrderOf x <;> omega
    have h2 : (2 : ℕ) • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hord_dvd2
    simpa [two_nsmul] using h2
  rcases Finset.card_eq_two.mp hA with ⟨a₁, a₂, _, rfl⟩
  rw [isSpanningSet_pair_iff] at hspan
  have hsub : (Finset.univ : Finset G) ⊆ ({0, a₁, a₂} : Finset G) := by
    intro g _
    rcases hspan g with ⟨l₁, l₂, hl, rfl⟩
    push_cast at hl
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hneg1 : -a₁ = a₁ := neg_eq_iff_add_eq_zero.mpr (hexp2 a₁)
    have hneg2 : -a₂ = a₂ := neg_eq_iff_add_eq_zero.mpr (hexp2 a₂)
    have hl1_b : -1 ≤ l₁ ∧ l₁ ≤ 1 := abs_le.mp (by linarith [abs_nonneg l₂])
    have hl2_b : -1 ≤ l₂ ∧ l₂ ≤ 1 := abs_le.mp (by linarith [abs_nonneg l₁])
    rcases hl1_b with ⟨hl1_lo, hl1_hi⟩
    rcases hl2_b with ⟨hl2_lo, hl2_hi⟩
    interval_cases l₁ <;> interval_cases l₂ <;> simp at hl ⊢ <;>
      simp [hneg1, hneg2]
  have hle3 : Fintype.card G ≤ 3 := by
    calc
      Fintype.card G = (Finset.univ : Finset G).card := (Finset.card_univ).symm
      _ ≤ ({0, a₁, a₂} : Finset G).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        calc
          ({0, a₁, a₂} : Finset G).card ≤ ({a₁, a₂} : Finset G).card + 1 :=
            Finset.card_insert_le _ _
          _ ≤ (1 + 1) + 1 := by
            have h1 := Finset.card_insert_le a₁ ({a₂} : Finset G)
            rw [Finset.card_singleton] at h1
            omega
          _ = 3 := rfl
  omega

end NoncyclicBounds

end Papers.arxiv_2406_04045
