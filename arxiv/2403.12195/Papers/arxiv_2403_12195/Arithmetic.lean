module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.Defs
public import Mathlib.Data.Nat.Prime.Basic

import PaperLib.NumberTheory.ExplicitPrimeBounds.SqrtThreeInterval
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic and Prime-Gap Obstructions for PackIt! (`arXiv:2403.12195v1`)

Formalizes the arithmetic and prime-gap section (`results.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
- Exact rectangle count `K m n`, upper bound `K n n ≤ 2 * n`, and expansion-turn count
  `expansionTurnCount` equaling `gamma m n`.
- Small-gap and large-gap impossibility theorems (`thm:small-gap` and `thm:large-gap`), the `7 × 1`
  necessity witness for `m ≤ n`, and concrete impossibilities for `n ∈ {6, 18, 23, 30, 35, 47}`.
- Open conjecture `MainConjecture` (`conjecture:main`) as a `Prop`.
- `Claim 1.4` (`1.4 * n ≤ K n n` for `100 ≤ n`), Pell recurrence repair, `thm:basic-imposibility`
  via `SqrtThreeInterval`, and unconditional Theorem 4 via `ShortIntervalPrimes`.

## Source correspondence

- `results.tex` (lines 13--310, `fig_small_gap.tex`,
  `fig_large_gap.tex`), `sat.tex` (fn. 1, Table `tab:sat-results`).

## Formalization Notes

1. `results.tex` (lines 120--133, 152, `arXiv:2403.12195v1`): `thm:large-gap` omits checking
   `K m n + 1 > n` (i.e. `n ≤ K m n`) when `K m n + 1` is prime; `(1, 2)` and `(3, 9)` satisfy
   `m ≤ n` and the large-gap inequality yet admit perfect packings
   (`large_gap_written_counterexample_one_two`, `large_gap_written_counterexample_three_nine`).
   Adding `(K m n + 1).Prime → n ≤ K m n` (automatic for square grids `n × n`) yields the sharp
   repaired theorem `not_admitsPerfectPacking_of_large_gap`.
2. `results.tex` (lines 253, 270, 283, `arXiv:2403.12195v1`): `claim:infinite-solutions` swaps the
   two coordinates of `(n_i, t_i)` (producing `(181, 64)` from `(11, 31)` and `(1, 3)`, where
   `64^2 - 8 * 181^2 ≠ -7`; `written_pell_recurrence_counterexample`), line 270 writes
   `n_i^2 - 8 t_i^2`, and line 283 writes `t_i^2 = 1 + 8 n_i^2` (and needs `1 < n_i`, i.e.,
   `1 < t_i`, so `(t_i - 1) / 2 > 0`). Repaired in `pell_nonhom_step` and `K_and_gamma_of_pell_sol`.
-/

@[expose] public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid Filter
open scoped Topology

/-! ### Section 1: Rectangle-Count and Expansion-Count Lemmas -/

private lemma sum_fin_add_one (k : ℕ) : (∑ i : Fin k, (i.1 + 1)) = tri k := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1), tri_eq_sum_range]

private lemma area_bounds_of_isValidSequence {m n : ℕ} {G : Matrix (Fin m) (Fin n) Bool}
    {moves : List (GenIntRect 2)} (hval : IsValidSequenceFrom m n G 1 moves) :
    tri moves.length ≤ ∑ i : Fin moves.length, (moves[i.1]).toFinset.card ∧
      ∑ i : Fin moves.length, (moves[i.1]).toFinset.card < tri (moves.length + 1) := by
  have hlo : ∀ i : Fin moves.length, i.1 + 1 ≤ (moves[i.1]).toFinset.card := fun i ↦ by
    rcases (hval i.1 i.2).2.2.1 with h | h <;> omega
  have hhi : ∀ i : Fin moves.length, (moves[i.1]).toFinset.card ≤ (i.1 + 1) + 1 := fun i ↦ by
    rcases (hval i.1 i.2).2.2.1 with h | h <;> omega
  constructor
  · calc tri moves.length = ∑ i : Fin moves.length, (i.1 + 1) := (sum_fin_add_one _).symm
      _ ≤ ∑ i : Fin moves.length, (moves[i.1]).toFinset.card :=
          Finset.sum_le_sum fun i _ ↦ hlo i
  · calc ∑ i : Fin moves.length, (moves[i.1]).toFinset.card
        ≤ ∑ i : Fin moves.length, ((i.1 + 1) + 1) := Finset.sum_le_sum fun i _ ↦ hhi i
      _ = (∑ i : Fin moves.length, (i.1 + 1)) + ∑ _i : Fin moves.length, 1 :=
          Finset.sum_add_distrib
      _ = tri moves.length + moves.length := by
          rw [sum_fin_add_one, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ < tri moves.length + (moves.length + 1) := Nat.lt_succ_self _
      _ = tri (moves.length + 1) := (tri_succ _).symm

/-- Exact rectangle count (`results.tex`, `lemma:K-def`): any perfect packing of `m × n` uses
`K m n` rectangles. -/
theorem K_eq_of_isPerfectPacking {m n : ℕ} {moves : List (GenIntRect 2)}
    (h : IsPerfectPacking m n moves) : moves.length = K m n := by
  obtain ⟨hval, hcov⟩ := isPerfectPackingFrom_iff.mp (isPerfectPacking_iff.mp h)
  have hcard := card_usedAfter_of_valid hval
  rw [hcov, card_gridBoxFinset, matrixUsedCells_false, Finset.card_empty, zero_add] at hcard
  have ⟨hlo, hhi⟩ := area_bounds_of_isValidSequence hval
  rw [← hcard] at hlo hhi
  exact ((tau_eq_iff (m * n) moves.length).mpr ⟨hlo, hhi⟩).symm.trans (K_def m n).symm

/-- Explicit real floor formula (`results.tex`, line 106 fn. 1):
$\tau(r) = \lfloor \sqrt{8r + 1}/2 - 1/2 \rfloor$ for every $r \in \mathbb{N}$. -/
theorem tau_eq_floor_real (r : ℕ) :
    (tau r : ℤ) = ⌊Real.sqrt (8 * (r : ℝ) + 1) / 2 - 1 / 2⌋ := by
  symm; rw [Int.floor_eq_iff]; push_cast
  have hlo_nat : (2 * tau r + 1) ^ 2 ≤ 8 * r + 1 := by
    have := two_mul_tri (tau r); have := tri_tau_le r; nlinarith
  have hhi_nat : 8 * r + 1 < (2 * tau r + 3) ^ 2 := by
    have := two_mul_tri (tau r + 1); have := lt_tri_tau_succ r; nlinarith
  have hlo_real : (2 * (tau r : ℝ) + 1) ^ 2 ≤ 8 * (r : ℝ) + 1 := by exact_mod_cast hlo_nat
  have hhi_real : 8 * (r : ℝ) + 1 < (2 * (tau r : ℝ) + 3) ^ 2 := by exact_mod_cast hhi_nat
  have hsq_lo : 2 * (tau r : ℝ) + 1 ≤ Real.sqrt (8 * (r : ℝ) + 1) :=
    Real.le_sqrt_of_sq_le hlo_real
  have hsq_hi : Real.sqrt (8 * (r : ℝ) + 1) < 2 * (tau r : ℝ) + 3 :=
    (Real.sqrt_lt' (by positivity)).mpr hhi_real
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness of the number of rectangles (`results.tex`, `lemma:K-def`). -/
theorem perfectPacking_length_unique {m n : ℕ} {moves₁ moves₂ : List (GenIntRect 2)}
    (h₁ : IsPerfectPacking m n moves₁) (h₂ : IsPerfectPacking m n moves₂) :
    moves₁.length = moves₂.length :=
  (K_eq_of_isPerfectPacking h₁).trans (K_eq_of_isPerfectPacking h₂).symm

/-- For every `n`, `n ≤ K n n`. -/
lemma le_K_self (n : ℕ) : n ≤ K n n := by
  rw [K_def, ← tri_le_iff_le_tau]
  have h2t := two_mul_tri n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hmul : n * (n + 1) ≤ 2 * (n * n) := by nlinarith
    omega

/-- Strict linear bound `K n n < 2 * n` for positive `n` (`sat.tex` fn. 1). -/
theorem K_sq_lt_two_mul {n : ℕ} (hn : 0 < n) : K n n < 2 * n := by
  have h2t := two_mul_tri (2 * n)
  have hlt : n * n < tri (2 * n) := by nlinarith
  exact tri_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (tri_K_le n n) hlt)

/-- Linear upper bound `K n n ≤ 2 * n` (`sat.tex` fn. 1). -/
theorem K_sq_le_two_mul (n : ℕ) : K n n ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [K_def, Nat.zero_mul, tau_def]; decide
  · exact (K_sq_lt_two_mul hn).le

/-- Number of expansion turns in `moves` (1-based turns `t = 1 + i` with area `t + 1`). -/
def expansionTurnCount (moves : List (GenIntRect 2)) : ℕ :=
  ((Finset.univ : Finset (Fin moves.length)).filter
    fun i ↦ (moves[i.1]).toFinset.card = (1 + i.1) + 1).card

lemma expansionTurnCount_def (moves : List (GenIntRect 2)) :
    expansionTurnCount moves =
      ((Finset.univ : Finset (Fin moves.length)).filter
        fun i ↦ (moves[i.1]).toFinset.card = (1 + i.1) + 1).card := rfl

lemma expansionTurnCount_eq (moves : List (GenIntRect 2)) :
    expansionTurnCount moves =
      ((Finset.univ : Finset (Fin moves.length)).filter
        fun i ↦ (moves[i.1]).toFinset.card = i.1 + 2).card := by
  rw [expansionTurnCount_def]
  simp only [show ∀ a : ℕ, 1 + a + 1 = a + 2 from fun _ ↦ by omega]

private lemma sum_card_eq_tri_add_expansionTurnCount {m n : ℕ}
    {G : Matrix (Fin m) (Fin n) Bool} {moves : List (GenIntRect 2)}
    (hval : IsValidSequenceFrom m n G 1 moves) :
    ∑ i : Fin moves.length, (moves[i.1]).toFinset.card =
      tri moves.length + expansionTurnCount moves := by
  have hpt : ∀ i : Fin moves.length,
      (moves[i.1]).toFinset.card =
        (i.1 + 1) + (if (moves[i.1]).toFinset.card = (1 + i.1) + 1 then 1 else 0) := fun i ↦ by
    rcases (hval i.1 i.2).2.2.1 with h | h <;> split_ifs <;> omega
  calc ∑ i : Fin moves.length, (moves[i.1]).toFinset.card
      = ∑ i : Fin moves.length,
          ((i.1 + 1) + (if (moves[i.1]).toFinset.card = (1 + i.1) + 1 then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hpt i
    _ = (∑ i : Fin moves.length, (i.1 + 1)) +
          ∑ i : Fin moves.length,
            (if (moves[i.1]).toFinset.card = (1 + i.1) + 1 then 1 else 0) :=
          Finset.sum_add_distrib
    _ = tri moves.length + expansionTurnCount moves := by
          rw [sum_fin_add_one, Finset.sum_boole, Nat.cast_id, expansionTurnCount_def]

/-- Exact expansion-turn count (`results.tex`, `lemma:gap-def`): every perfect packing of `m × n`
uses exactly `gamma m n` expansion turns. -/
theorem expansionTurnCount_eq_gamma {m n : ℕ} {moves : List (GenIntRect 2)}
    (h : IsPerfectPacking m n moves) : expansionTurnCount moves = gamma m n := by
  obtain ⟨hval, hcov⟩ := isPerfectPackingFrom_iff.mp (isPerfectPacking_iff.mp h)
  have hcard := card_usedAfter_of_valid hval
  rw [hcov, card_gridBoxFinset, matrixUsedCells_false, Finset.card_empty, zero_add,
    sum_card_eq_tri_add_expansionTurnCount hval, K_eq_of_isPerfectPacking h] at hcard
  have htri := tri_K_add_gamma m n
  omega

/-! ### Section 2: Small-Gap and Large-Gap Impossibility -/

private lemma card_ne_prime_of_rectFits {m n p : ℕ} {R : GenIntRect 2}
    (hm : m ≤ n) (hp : p.Prime) (hnp : n < p) (hfit : rectFits m n R) :
    R.toFinset.card ≠ p := by
  intro hcard
  rw [GenIntRect.card_toFinset, Fin.prod_univ_two] at hcard
  have hdvd : p ∣ R.sideCard 0 * R.sideCard 1 := hcard ▸ dvd_refl p
  have hside := sideCard_le_of_rectFits hfit
  rcases hp.dvd_mul.mp hdvd with h0 | h1
  · have hle := Nat.le_of_dvd (R.one_le_sideCard 0) h0
    omega
  · have hle := Nat.le_of_dvd (R.one_le_sideCard 1) h1
    omega

/-- In any perfect packing of `m × n` with `m ≤ n`, every prime turn `p ∈ primeGapSet m n`
must be an expansion turn (have area `p + 1`). -/
theorem prime_turn_must_expand {m n p : ℕ} {moves : List (GenIntRect 2)}
    (h : IsPerfectPacking m n moves) (hm : m ≤ n) (hp : p ∈ primeGapSet m n) :
    ∃ hp_len : p - 1 < moves.length, (moves[p - 1]'hp_len).toFinset.card = p + 1 := by
  obtain ⟨hnp, hpK, hpp⟩ := mem_primeGapSet_iff.mp hp
  have hp2 : 2 ≤ p := hpp.two_le
  have hlen : moves.length = K m n := K_eq_of_isPerfectPacking h
  have hp_len : p - 1 < moves.length := by omega
  refine ⟨hp_len, ?_⟩
  obtain ⟨hval, _⟩ := isPerfectPackingFrom_iff.mp (isPerfectPacking_iff.mp h)
  obtain ⟨_, hfit, harea, _⟩ := hval (p - 1) hp_len
  have hne : (moves[p - 1]'hp_len).toFinset.card ≠ p :=
    card_ne_prime_of_rectFits hm hpp hnp hfit
  rcases harea with ha | ha <;> omega

/-- Small-gap impossibility (`results.tex`, `thm:small-gap`, standing `m ≤ n`): if
`gamma m n < (primeGapSet m n).card`, then the `m × n` grid admits no perfect packing. -/
theorem not_admitsPerfectPacking_of_small_gap {m n : ℕ} (hm : m ≤ n)
    (hgap : gamma m n < (primeGapSet m n).card) : ¬ AdmitsPerfectPacking m n := by
  rintro ⟨moves, h⟩
  let E : Finset (Fin moves.length) :=
    Finset.univ.filter fun i ↦ (moves[i.1]).toFinset.card = (1 + i.1) + 1
  have hE_card : E.card = gamma m n := by
    simpa [E, expansionTurnCount_def] using expansionTurnCount_eq_gamma h
  have hsub : (primeGapSet m n).image (fun p ↦ p - 1) ⊆ E.image Fin.val := by
    intro idx hidx
    rcases Finset.mem_image.mp hidx with ⟨p, hp, rfl⟩
    obtain ⟨hp_len, hcard⟩ := prime_turn_must_expand h hm hp
    obtain ⟨_, _, hpp⟩ := mem_primeGapSet_iff.mp hp
    have hp1 : 1 ≤ p := hpp.pos
    refine Finset.mem_image.mpr ⟨⟨p - 1, hp_len⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  have hinj : Set.InjOn (fun p ↦ p - 1) (primeGapSet m n) := by
    intro p hp q hq hpq
    dsimp only at hpq
    have hp1 : 1 ≤ p := (mem_primeGapSet_iff.mp hp).2.2.pos
    have hq1 : 1 ≤ q := (mem_primeGapSet_iff.mp hq).2.2.pos
    omega
  have hcard_le : (primeGapSet m n).card ≤ gamma m n := by
    calc (primeGapSet m n).card
        = ((primeGapSet m n).image (fun p ↦ p - 1)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (E.image Fin.val).card := Finset.card_le_card hsub
      _ ≤ E.card := Finset.card_image_le
      _ = gamma m n := hE_card
  omega

private lemma mkGridRect_disjoint {x₁ y₁ w₁ h₁ x₂ y₂ w₂ h₂ : ℕ}
    (hw₁ : 1 ≤ w₁) (hh₁ : 1 ≤ h₁) (hw₂ : 1 ≤ w₂) (hh₂ : 1 ≤ h₂)
    (hsep : x₁ + w₁ ≤ x₂ ∨ x₂ + w₂ ≤ x₁ ∨ y₁ + h₁ ≤ y₂ ∨ y₂ + h₂ ≤ y₁) :
    Disjoint (mkGridRect x₁ y₁ w₁ h₁ hw₁ hh₁).toFinset
      (mkGridRect x₂ y₂ w₂ h₂ hw₂ hh₂).toFinset := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [GenIntRect.mem_toFinset] at hp₁ hp₂
  have h10 := hp₁ 0; have h11 := hp₁ 1; have h20 := hp₂ 0; have h21 := hp₂ 1
  simp only [mkGridRect_lower_zero, mkGridRect_upper_zero, mkGridRect_lower_one,
    mkGridRect_upper_one] at h10 h11 h20 h21
  omega

private lemma isValidSequence_of_pairwise {m n : ℕ} (ms : List (GenIntRect 2))
    (hfit : ∀ R ∈ ms, rectFits m n R)
    (harea : ∀ i (hi : i < ms.length),
      (ms[i]'hi).toFinset.card = 1 + i ∨ (ms[i]'hi).toFinset.card = 1 + i + 1)
    (hpair : ms.Pairwise fun A B ↦ Disjoint A.toFinset B.toFinset) :
    IsValidSequenceFrom m n (Matrix.of fun _ _ ↦ false) 1 ms := by
  intro i hi
  refine ⟨by omega, hfit _ (List.getElem_mem hi), harea i hi, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [mem_usedAfter_iff, matrixUsedCells_false, Finset.notMem_empty, false_or] at hx2
  obtain ⟨S, hSm, hxS⟩ := hx2
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hSm
  have hj_lt : j < i := by have := hj; rw [List.length_take] at this; omega
  have hji := List.pairwise_iff_getElem.mp hpair j i (hj_lt.trans hi) hi hj_lt
  rw [List.getElem_take] at hxS
  exact Finset.disjoint_left.mp hji hxS hx1

private lemma mem_mkGridRect {x y w h : ℕ} (hw : 1 ≤ w) (hh : 1 ≤ h) {p : Fin 2 → ℤ}
    (hx0 : (x : ℤ) ≤ p 0) (hx1 : p 0 < x + w) (hy0 : (y : ℤ) ≤ p 1) (hy1 : p 1 < y + h) :
    p ∈ (mkGridRect x y w h hw hh).toFinset :=
  GenIntRect.mem_toFinset.mpr fun k ↦ by fin_cases k <;> simp <;> omega

/-- The `7 × 1` grid admits a perfect packing `[1×1, 2×1, 4×1]`. -/
theorem admitsPerfectPacking_seven_one : AdmitsPerfectPacking 7 1 := by
  let R₁ := mkGridRect 0 0 1 1 (by omega) (by omega)
  let R₂ := mkGridRect 1 0 2 1 (by omega) (by omega)
  let R₃ := mkGridRect 3 0 4 1 (by omega) (by omega)
  let ms := [R₁, R₂, R₃]
  refine (admitsPerfectPacking_iff).mpr ⟨ms, ?_⟩
  rw [isPerfectPacking_iff, isPerfectPackingFrom_iff]
  have hfits : ∀ R ∈ ms, rectFits 7 1 R := fun R hR ↦ by
    simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl <;>
      exact (rectFits_mkGridRect_iff (by omega) (by omega)).mpr (by omega)
  refine ⟨isValidSequence_of_pairwise ms hfits (fun i hi ↦ ?_) ?_, ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [ms, List.length_cons, List.length_nil] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · exact Or.inl (by simp [ms, R₁])
    · exact Or.inl (by simp [ms, R₂])
    · exact Or.inr (by simp [ms, R₃])
  · dsimp only [ms, R₁, R₂, R₃]
    refine .cons (fun S hS ↦ ?_) (.cons (fun S hS ↦ ?_) (.cons (fun _ h ↦ by cases h) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl <;>
        exact mkGridRect_disjoint (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl
      exact mkGridRect_disjoint (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine Finset.Subset.antisymm (usedAfter_subset_gridBoxFinset _ ms hfits) ?_
    intro x hx
    rw [mem_gridBoxFinset_iff] at hx
    rw [mem_usedAfter_iff]
    refine Or.inr ?_
    by_cases hx0 : x 0 = 0
    · exact ⟨R₁, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
    · by_cases hx12 : x 0 ≤ 2
      · exact ⟨R₂, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
      · exact ⟨R₃, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩

/-- Sharpness witness for `m ≤ n` in `not_admitsPerfectPacking_of_small_gap`: `7 × 1` satisfies
`gamma 7 1 < (primeGapSet 7 1).card` despite admitting a perfect packing. -/
theorem small_gap_seven_one : gamma 7 1 < (primeGapSet 7 1).card := by
  have hK : K 7 1 = 3 := (K_def 7 1).trans ((tau_eq_iff (7 * 1) 3).mpr (by decide))
  have hgam : gamma 7 1 = 1 := by rw [gamma_def, hK]; decide
  have hsub : ({2, 3} : Finset ℕ) ⊆ primeGapSet 7 1 := by
    intro p hp
    rw [mem_primeGapSet_iff, hK]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide
  have hcard : 2 ≤ (primeGapSet 7 1).card :=
    le_trans (by decide : 2 ≤ ({2, 3} : Finset ℕ).card) (Finset.card_le_card hsub)
  omega

/-- Upper bound `(primeGapSet m n).card + 1_{K+1 prime} ≤ K m n`. -/
theorem card_primeGapSet_add_ind_le_K (m n : ℕ) :
    (primeGapSet m n).card + (if (K m n + 1).Prime then 1 else 0) ≤ K m n := by
  by_cases hKp : (K m n + 1).Prime
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hKp h]
    have hK1 : 1 ≤ K m n := by have := hKp.two_le; omega
    have hsub : primeGapSet m n ⊆ Finset.Icc 2 (K m n) := fun p hp ↦ by
      obtain ⟨_, hpK, hpp⟩ := mem_primeGapSet_iff.mp hp
      exact Finset.mem_Icc.mpr ⟨hpp.two_le, hpK⟩
    have hcard := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 2 (K m n))
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKp, add_zero]
    have hsub : primeGapSet m n ⊆ Finset.Ioc 0 (K m n) := fun p hp ↦ by
      obtain ⟨hnp, hpK, _⟩ := mem_primeGapSet_iff.mp hp
      exact Finset.mem_Ioc.mpr ⟨by omega, hpK⟩
    exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc 0 (K m n))

/-- Compiled-source erratum witness (`results.tex:120-133, 152`): `(1, 2)` satisfies `m ≤ n`
and the unguarded large-gap inequality, yet `1 × 2` admits a perfect packing. -/
theorem large_gap_written_counterexample_one_two :
    1 ≤ 2 ∧
      K 1 2 - (primeGapSet 1 2).card - (if (K 1 2 + 1).Prime then 1 else 0) < gamma 1 2 ∧
      AdmitsPerfectPacking 1 2 := by
  have hK : K 1 2 = 1 := (K_def 1 2).trans ((tau_eq_iff (1 * 2) 1).mpr (by decide))
  have hgam : gamma 1 2 = 1 := by rw [gamma_def, hK]; decide
  have hP : primeGapSet 1 2 = ∅ := by
    ext p; rw [mem_primeGapSet_iff, hK]; simp only [Finset.notMem_empty, iff_false]; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hK, hgam, hP, Finset.card_empty, ite_eq_left_iff.mpr (by decide)]; omega
  · let R := mkGridRect 0 0 1 2 (by omega) (by omega)
    refine (admitsPerfectPacking_iff).mpr ⟨[R], ?_⟩
    rw [isPerfectPacking_iff, isPerfectPackingFrom_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by simpa only [List.length_singleton, Nat.lt_one_iff] using hi
      subst hi0
      refine ⟨by omega, (rectFits_mkGridRect_iff (by omega) (by omega)).mpr (by omega),
        Or.inr (by simp [R]), ?_⟩
      simp [usedAfter_nil]
    · refine Finset.Subset.antisymm (usedAfter_subset_gridBoxFinset _ _ fun S hS ↦ ?_) ?_
      · simp only [List.mem_singleton] at hS; subst hS
        exact (rectFits_mkGridRect_iff (by omega) (by omega)).mpr (by omega)
      · intro x hx
        rw [mem_gridBoxFinset_iff] at hx
        rw [usedAfter_cons, usedAfter_nil, matrixUsedCells_false, Finset.empty_union,
          GenIntRect.mem_toFinset]
        intro k; fin_cases k <;> simp [R] <;> omega

/-- Non-degenerate (`2 ≤ m`) compiled-source erratum witness (`results.tex:120-133, 152`):
`(3, 9)` satisfies `3 ≤ 9` and the unguarded large-gap inequality, yet `3 × 9` admits a perfect
packing. -/
theorem large_gap_written_counterexample_three_nine :
    3 ≤ 9 ∧
      K 3 9 - (primeGapSet 3 9).card - (if (K 3 9 + 1).Prime then 1 else 0) < gamma 3 9 ∧
      AdmitsPerfectPacking 3 9 := by
  have hK : K 3 9 = 6 := (K_def 3 9).trans ((tau_eq_iff (3 * 9) 6).mpr (by decide))
  have hgam : gamma 3 9 = 6 := by rw [gamma_def, hK]; decide
  have hP : primeGapSet 3 9 = ∅ := by
    ext p; rw [mem_primeGapSet_iff, hK]; simp only [Finset.notMem_empty, iff_false]; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hK, hgam, hP, Finset.card_empty, ite_eq_left_iff.mpr (by decide)]; omega
  · let R₁ := mkGridRect 0 7 1 2 (by omega) (by omega)
    let R₂ := mkGridRect 2 0 1 3 (by omega) (by omega)
    let R₃ := mkGridRect 1 5 1 4 (by omega) (by omega)
    let R₄ := mkGridRect 1 0 1 5 (by omega) (by omega)
    let R₅ := mkGridRect 2 3 1 6 (by omega) (by omega)
    let R₆ := mkGridRect 0 0 1 7 (by omega) (by omega)
    let ms := [R₁, R₂, R₃, R₄, R₅, R₆]
    refine (admitsPerfectPacking_iff).mpr ⟨ms, ?_⟩
    rw [isPerfectPacking_iff, isPerfectPackingFrom_iff]
    have hfits : ∀ R ∈ ms, rectFits 3 9 R := fun R hR ↦ by
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (rectFits_mkGridRect_iff (by omega) (by omega)).mpr (by omega)
    refine ⟨isValidSequence_of_pairwise ms hfits (fun i hi ↦ ?_) ?_, ?_⟩
    · have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        simp only [ms, List.length_cons, List.length_nil] at hi; omega
      rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Or.inr (by simp [ms, R₁, R₂, R₃, R₄, R₅, R₆])
    · dsimp only [ms, R₁, R₂, R₃, R₄, R₅, R₆]
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
        (.cons (fun _ h ↦ by cases h) .nil)))))
      all_goals
        intro S hS
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
        repeat' rcases hS with rfl | hS
        all_goals exact mkGridRect_disjoint (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine Finset.Subset.antisymm (usedAfter_subset_gridBoxFinset _ ms hfits) ?_
      intro x hx
      rw [mem_gridBoxFinset_iff] at hx
      rw [mem_usedAfter_iff]
      refine Or.inr ?_
      have hx0 : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
      rcases hx0 with h0 | h0 | h0
      · by_cases h1 : x 1 ≤ 6
        · exact ⟨R₆, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨R₁, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
      · by_cases h1 : x 1 ≤ 4
        · exact ⟨R₄, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨R₃, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
      · by_cases h1 : x 1 ≤ 2
        · exact ⟨R₂, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨R₅, by simp [ms], mem_mkGridRect _ _ (by omega) (by omega) (by omega) (by omega)⟩

/-- Sharp repaired large-gap impossibility (`results.tex`, `thm:large-gap` with the missing
`K m n + 1 > n` guard when `(K m n + 1).Prime`): if `m ≤ n`, `(K m n + 1).Prime → n ≤ K m n`,
and `K m n - |P(m, n)| - 1_{K+1 prime} < gamma m n`, then `m × n` admits no perfect packing. -/
theorem not_admitsPerfectPacking_of_large_gap {m n : ℕ} (hm : m ≤ n)
    (hK : (K m n + 1).Prime → n ≤ K m n)
    (hgap : K m n - (primeGapSet m n).card - (if (K m n + 1).Prime then 1 else 0) < gamma m n) :
    ¬ AdmitsPerfectPacking m n := by
  rintro ⟨moves, h⟩
  have hlen : moves.length = K m n := K_eq_of_isPerfectPacking h
  obtain ⟨hval, _⟩ := isPerfectPackingFrom_iff.mp (isPerfectPacking_iff.mp h)
  let E : Finset (Fin moves.length) :=
    Finset.univ.filter fun i ↦ (moves[i.1]).toFinset.card = (1 + i.1) + 1
  let NE : Finset (Fin moves.length) :=
    Finset.univ.filter fun i ↦ (moves[i.1]).toFinset.card ≠ (1 + i.1) + 1
  have hE_card : E.card = gamma m n := by
    simpa [E, expansionTurnCount_def] using expansionTurnCount_eq_gamma h
  have hpart : E.card + NE.card = K m n := by
    have hdisj_EN : Disjoint E NE := by
      rw [Finset.disjoint_left]
      intro i hiE hiNE
      simp only [E, NE, Finset.mem_filter, Finset.mem_univ, true_and] at hiE hiNE
      exact hiNE hiE
    have hunion_EN : E ∪ NE = Finset.univ := by
      ext i
      simp only [E, NE, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj_EN, hunion_EN, Finset.card_univ, Fintype.card_fin,
      hlen]
  let NE_nat : Finset ℕ := NE.image Fin.val
  have hNE_card : NE_nat.card = NE.card :=
    Finset.card_image_of_injective _ Fin.val_injective
  have hthree_le : ∀ p ∈ primeGapSet m n, 3 ≤ p := fun p hp ↦ by
    obtain ⟨hnp, hpK, hpp⟩ := mem_primeGapSet_iff.mp hp
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n ≤ 1 := by omega
      have hmn3 : m * n < tri 2 := by
        have ht2 : tri 2 = 3 := by decide
        nlinarith
      have hK2 : K m n < 2 := tri_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (tri_K_le m n) hmn3)
      have hp2 := hpp.two_le
      omega
    omega
  let S₁ : Finset ℕ := (primeGapSet m n).image (fun p ↦ p - 2)
  have hS₁_inj : Set.InjOn (fun p ↦ p - 2) (primeGapSet m n) := fun p hp q hq hpq ↦ by
    dsimp only at hpq
    have hp3 := hthree_le p hp
    have hq3 := hthree_le q hq
    omega
  have hS₁_card : S₁.card = (primeGapSet m n).card := Finset.card_image_of_injOn hS₁_inj
  have hS₁_sub : S₁ ⊆ NE_nat := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    obtain ⟨hnp, hpK, hpp⟩ := mem_primeGapSet_iff.mp hp
    have hp3 := hthree_le p hp
    have hp_len : p - 2 < moves.length := by omega
    obtain ⟨_, hfit, _, _⟩ := hval (p - 2) hp_len
    have hne : (moves[p - 2]'hp_len).toFinset.card ≠ p :=
      card_ne_prime_of_rectFits hm hpp hnp hfit
    refine Finset.mem_image.mpr ⟨⟨p - 2, hp_len⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      rfl⟩
    dsimp only; omega
  let S₂ : Finset ℕ := if (K m n + 1).Prime then {K m n - 1} else ∅
  have hS₂_card : S₂.card = (if (K m n + 1).Prime then 1 else 0) := by
    by_cases hKp : (K m n + 1).Prime
    · simp [S₂, hKp]
    · simp [S₂, hKp]
  have hS₂_sub : S₂ ⊆ NE_nat := fun x hx ↦ by
    by_cases hKp : (K m n + 1).Prime
    · simp only [S₂, ite_eq_left_iff.mpr fun h ↦ absurd hKp h, Finset.mem_singleton] at hx
      subst hx
      have hK1 : 1 ≤ K m n := by have := hKp.two_le; omega
      have hK_len : K m n - 1 < moves.length := by omega
      obtain ⟨_, hfit, _, _⟩ := hval (K m n - 1) hK_len
      have hlt : n < K m n + 1 := Nat.lt_succ_of_le (hK hKp)
      have hne : (moves[K m n - 1]'hK_len).toFinset.card ≠ K m n + 1 :=
        card_ne_prime_of_rectFits hm hKp hlt hfit
      refine Finset.mem_image.mpr ⟨⟨K m n - 1, hK_len⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only; omega
    · simp only [S₂, ite_eq_right_iff.mpr fun h ↦ absurd h hKp, Finset.notMem_empty] at hx
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, hp, rfl⟩
    have hpK := (mem_primeGapSet_iff.mp hp).2.1
    have hp3 := hthree_le p hp
    by_cases hKp : (K m n + 1).Prime
    · simp only [S₂, ite_eq_left_iff.mpr fun h ↦ absurd hKp h, Finset.mem_singleton] at hx2
      omega
    · simp only [S₂, ite_eq_right_iff.mpr fun h ↦ absurd h hKp, Finset.notMem_empty] at hx2
  have hle : (primeGapSet m n).card + (if (K m n + 1).Prime then 1 else 0) ≤ NE.card := by
    calc (primeGapSet m n).card + (if (K m n + 1).Prime then 1 else 0)
        = S₁.card + S₂.card := by rw [hS₁_card, hS₂_card]
      _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ NE_nat.card := Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
      _ = NE.card := hNE_card
  omega

/-- Square-grid specialization of `not_admitsPerfectPacking_of_large_gap` (where `n ≤ K n n` holds
unconditionally). -/
theorem not_admitsPerfectPacking_of_large_gap_sq {n : ℕ}
    (hgap : K n n - (primeGapSet n n).card - (if (K n n + 1).Prime then 1 else 0) < gamma n n) :
    ¬ AdmitsPerfectPacking n n :=
  not_admitsPerfectPacking_of_large_gap le_rfl (fun _ ↦ le_K_self n) hgap

/-! ### Section 3: Concrete Prime-Gap Impossibilities (`n ∈ {6, 18, 23, 30, 35, 47}`) -/

private lemma not_admitsPerfectPacking_sq_small {n k : ℕ}
    (hK : tri k ≤ n * n ∧ n * n < tri (k + 1)) (ps : Finset ℕ)
    (hps : ∀ p ∈ ps, n < p ∧ p ≤ k ∧ p.Prime) (hlt : n * n - tri k < ps.card) :
    ¬ AdmitsPerfectPacking n n := by
  have hK_eq : K n n = k := (K_def n n).trans ((tau_eq_iff (n * n) k).mpr hK)
  have hgam : gamma n n = n * n - tri k := by rw [gamma_def, hK_eq]
  have hsub : ps ⊆ primeGapSet n n := fun p hp ↦ by
    rw [mem_primeGapSet_iff, hK_eq]; exact hps p hp
  have hcard := Finset.card_le_card hsub
  exact not_admitsPerfectPacking_of_small_gap le_rfl (by omega)

private lemma not_admitsPerfectPacking_sq_large {n k : ℕ}
    (hK : tri k ≤ n * n ∧ n * n < tri (k + 1)) (ps : Finset ℕ)
    (hps : ∀ p ∈ ps, n < p ∧ p ≤ k ∧ p.Prime) (hcomp : ¬ (k + 1).Prime)
    (hlt : k - ps.card < n * n - tri k) :
    ¬ AdmitsPerfectPacking n n := by
  have hK_eq : K n n = k := (K_def n n).trans ((tau_eq_iff (n * n) k).mpr hK)
  have hgam : gamma n n = n * n - tri k := by rw [gamma_def, hK_eq]
  have hsub : ps ⊆ primeGapSet n n := fun p hp ↦ by
    rw [mem_primeGapSet_iff, hK_eq]; exact hps p hp
  have hcard := Finset.card_le_card hsub
  have hind : (if (K n n + 1).Prime then 1 else 0) = 0 := by
    rw [hK_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hcomp]
  exact not_admitsPerfectPacking_of_large_gap_sq (by omega)

/-- `6 × 6` admits no perfect packing (`thm:small-gap`, `results.tex:106`). -/
theorem not_admitsPerfectPacking_six : ¬ AdmitsPerfectPacking 6 6 :=
  not_admitsPerfectPacking_sq_small (k := 8) (by decide) {7} (by decide) (by decide)

/-- `18 × 18` admits no perfect packing (`thm:large-gap`, `results.tex:139`). -/
theorem not_admitsPerfectPacking_eighteen : ¬ AdmitsPerfectPacking 18 18 :=
  not_admitsPerfectPacking_sq_large (k := 24) (by decide) {19, 23} (by decide) (by decide)
    (by decide)

/-- `23 × 23` admits no perfect packing (`thm:small-gap`, `tab:sat-results`). -/
theorem not_admitsPerfectPacking_twentyThree : ¬ AdmitsPerfectPacking 23 23 :=
  not_admitsPerfectPacking_sq_small (k := 32) (by decide) {29, 31} (by decide) (by decide)

/-- `30 × 30` admits no perfect packing (`thm:large-gap`, `tab:sat-results`). -/
theorem not_admitsPerfectPacking_thirty : ¬ AdmitsPerfectPacking 30 30 :=
  not_admitsPerfectPacking_sq_large (k := 41) (by decide) {31, 37, 41} (by decide) (by decide)
    (by decide)

/-- `35 × 35` admits no perfect packing (`thm:small-gap`, `tab:sat-results`). -/
theorem not_admitsPerfectPacking_thirtyFive : ¬ AdmitsPerfectPacking 35 35 :=
  not_admitsPerfectPacking_sq_small (k := 49) (by decide) {37, 41, 43, 47} (by decide) (by decide)

/-- `47 × 47` admits no perfect packing (`thm:large-gap`, `tab:sat-results`). -/
theorem not_admitsPerfectPacking_fortySeven : ¬ AdmitsPerfectPacking 47 47 :=
  not_admitsPerfectPacking_sq_large (k := 65) (by decide) {53, 59, 61} (by decide) (by decide)
    (by decide)

/-! ### Section 4: Main Conjecture (`results.tex:176-183`) -/

/-- Main conjecture (`results.tex`, `conjecture:main`): every `m × n` grid with `0 < m ≤ n`
whose gap satisfies `|P(m, n)| ≤ gamma m n ≤ K m n - |P(m, n)| - 1_{K+1 prime}` admits a
perfect packing. -/
def MainConjecture : Prop :=
  ∀ m n : ℕ, 0 < m → m ≤ n →
    (primeGapSet m n).card ≤ gamma m n →
    gamma m n ≤ K m n - (primeGapSet m n).card - (if (K m n + 1).Prime then 1 else 0) →
    AdmitsPerfectPacking m n

lemma mainConjecture_def :
    MainConjecture =
      (∀ m n : ℕ, 0 < m → m ≤ n →
        (primeGapSet m n).card ≤ gamma m n →
        gamma m n ≤ K m n - (primeGapSet m n).card - (if (K m n + 1).Prime then 1 else 0) →
        AdmitsPerfectPacking m n) := rfl

lemma mainConjecture_iff :
    MainConjecture ↔
      ∀ m n : ℕ, 0 < m → m ≤ n →
        (primeGapSet m n).card ≤ gamma m n →
        gamma m n ≤ K m n - (primeGapSet m n).card - (if (K m n + 1).Prime then 1 else 0) →
        AdmitsPerfectPacking m n := Iff.rfl

/-! ### Section 5: `Claim 1.4` (`results.tex:207-210`) -/

/-- Integer ceiling form of `Claim 1.4`: `(7 * n + 4) / 5 ≤ K n n` for all `100 ≤ n`. -/
theorem seven_mul_add_four_div_five_le_K {n : ℕ} (hn : 100 ≤ n) :
    (7 * n + 4) / 5 ≤ K n n := by
  rw [K_def, ← tri_le_iff_le_tau]
  set l : ℕ := (7 * n + 4) / 5
  have hl : 5 * l ≤ 7 * n + 4 := Nat.mul_div_le (7 * n + 4) 5
  have h2t := two_mul_tri l
  have hsq : 91 * n + 36 ≤ n * n := by nlinarith
  have h50 : 50 * tri l ≤ 50 * (n * n) := by
    calc 50 * tri l = (5 * l) * (5 * l + 5) := by linarith
      _ ≤ (7 * n + 4) * (7 * n + 9) := Nat.mul_le_mul hl (by omega)
      _ = 49 * (n * n) + (91 * n + 36) := by ring
      _ ≤ 50 * (n * n) := by omega
  omega

/-- Cleared-denominator `ℕ` form of `Claim 1.4`: `14 * n ≤ 10 * K n n` for `100 ≤ n`. -/
theorem fourteen_mul_le_ten_mul_K {n : ℕ} (hn : 100 ≤ n) : 14 * n ≤ 10 * K n n := by
  have h1 := seven_mul_add_four_div_five_le_K hn
  omega

/-- Real form of `Claim 1.4` (`results.tex`, `claim:1.4`): `(1.4 : ℝ) * n ≤ K n n` for `100 ≤ n`. -/
theorem real_claim_one_four {n : ℕ} (hn : 100 ≤ n) : (1.4 : ℝ) * (n : ℝ) ≤ (K n n : ℝ) := by
  have h : (14 : ℝ) * (n : ℝ) ≤ 10 * (K n n : ℝ) := by
    exact_mod_cast fourteen_mul_le_ten_mul_K hn
  linarith

/-! ### Section 6: Pell Equation Erratum, Repair, and Theorem 3 (`thm:basic-imposibility`) -/

/-- Erratum witness (`results.tex:253, 270`): plugging `(n₀, t₀) = (11, 31)` and
`(nₕ, tₕ) = (1, 3)` into `(t₀ tₕ + 8 n₀ nₕ, t₀ nₕ + n₀ tₕ)` gives `(181, 64)`, violating
`t₁² - 8 n₁² = -7`. -/
theorem written_pell_recurrence_counterexample :
    let n₀ : ℤ := 11
    let t₀ : ℤ := 31
    let nₕ : ℤ := 1
    let tₕ : ℤ := 3
    let n₁ : ℤ := t₀ * tₕ + 8 * n₀ * nₕ
    let t₁ : ℤ := t₀ * nₕ + n₀ * tₕ
    t₀ ^ 2 - 8 * n₀ ^ 2 = -7 ∧ tₕ ^ 2 - 8 * nₕ ^ 2 = 1 ∧
      (n₁, t₁) = (181, 64) ∧ t₁ ^ 2 - 8 * n₁ ^ 2 ≠ -7 := by
  decide

/-- Repaired recurrence (`results.tex`, `claim:infinite-solutions`): composing a solution
`(n₀, t₀)` of `t² - 8 n² = -7` with `(nₕ, tₕ)` of `t² - 8 n² = 1` via
`(t₀ nₕ + n₀ tₕ, t₀ tₕ + 8 n₀ nₕ)` yields another solution of `t² - 8 n² = -7`. -/
theorem pell_nonhom_step {n₀ t₀ nₕ tₕ : ℤ}
    (h₀ : t₀ ^ 2 - 8 * n₀ ^ 2 = -7) (hₕ : tₕ ^ 2 - 8 * nₕ ^ 2 = 1) :
    (t₀ * tₕ + 8 * n₀ * nₕ) ^ 2 - 8 * (t₀ * nₕ + n₀ * tₕ) ^ 2 = -7 := by
  have hid : (t₀ * tₕ + 8 * n₀ * nₕ) ^ 2 - 8 * (t₀ * nₕ + n₀ * tₕ) ^ 2 =
      (t₀ ^ 2 - 8 * n₀ ^ 2) * (tₕ ^ 2 - 8 * nₕ ^ 2) := by ring
  rw [hid, h₀, hₕ]
  norm_num

private lemma pell_gen_bounds (k : ℕ) :
    let s₀ : Pell.Solution₁ 8 := Pell.Solution₁.mk 3 1 (by decide)
    (k : ℤ) < (s₀ ^ k).x ∧ 0 ≤ (s₀ ^ k).y := by
  intro s₀
  induction k with
  | zero => simp [s₀]
  | succ k ih =>
    rcases ih with ⟨ihx, ihy⟩
    rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    have hsx : s₀.x = 3 := rfl
    have hsy : s₀.y = 1 := rfl
    rw [hsx, hsy]
    constructor <;> omega

/-- Infinitely many positive solutions to `t² - 8 n² = -7`, generated via `Pell.Solution₁ 8`. -/
theorem infinite_pell_solutions :
    {n : ℕ | 0 < n ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun hbdd ↦ ?_
  obtain ⟨N, hN⟩ := hbdd
  let s₀ : Pell.Solution₁ 8 := Pell.Solution₁.mk 3 1 (by decide)
  obtain ⟨hsx, hsy⟩ := pell_gen_bounds N
  have hsx' : (N : ℤ) < (s₀ ^ N).x := hsx
  have hsy' : 0 ≤ (s₀ ^ N).y := hsy
  let nZ : ℤ := 31 * (s₀ ^ N).y + 11 * (s₀ ^ N).x
  let tZ : ℤ := 31 * (s₀ ^ N).x + 8 * 11 * (s₀ ^ N).y
  have hn_pos : 0 < nZ := by dsimp [nZ]; omega
  have ht_pos : 0 < tZ := by dsimp [tZ]; omega
  lift nZ to ℕ using hn_pos.le with nn hnn
  lift tZ to ℕ using ht_pos.le with tn htn
  have hsol : (tn : ℤ) ^ 2 - 8 * (nn : ℤ) ^ 2 = -7 := by
    rw [htn, hnn]
    exact pell_nonhom_step (n₀ := 11) (t₀ := 31) (by decide) (s₀ ^ N).prop
  have hmem : nn ∈ {n : ℕ | 0 < n ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7} :=
    ⟨by omega, tn, by omega, hsol⟩
  have hle := hN hmem
  have hN_lt : (N : ℤ) < nn := by rw [hnn]; dsimp [nZ]; omega
  omega

/-- Every integer solution `(n, t)` of `t² - 8 n² = -7` has odd `t`. -/
theorem odd_of_pell_sol {n t : ℕ} (h : (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7) : Odd t := by
  by_contra hev
  rw [Nat.not_odd_iff_even] at hev
  rcases hev with ⟨k, rfl⟩
  have hsq : ((k + k : ℕ) : ℤ) ^ 2 = 4 * (k : ℤ) ^ 2 := by push_cast; ring
  omega

/-- Reduction from Pell solutions (`results.tex`, `claim:back-to-original`): for `1 < n` and
`0 < t` satisfying `t² - 8 n² = -7`, `(t - 1) / 2 = K n n` and `gamma n n = 1`. -/
theorem K_and_gamma_of_pell_sol {n t : ℕ} (hn : 1 < n) (ht : 0 < t)
    (h : (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7) :
    (t - 1) / 2 = K n n ∧ gamma n n = 1 := by
  obtain ⟨k, hk⟩ := odd_of_pell_sol h
  have hk_sub : (t - 1) / 2 = k := by omega
  have hsq : ((2 * k + 1 : ℕ) : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7 := hk ▸ h
  have htri : tri k + 1 = n * n := by
    have h2t := two_mul_tri k
    have hmul : (2 * (k : ℤ) + 1) ^ 2 - 8 * (n : ℤ) ^ 2 = -7 := by exact_mod_cast hsq
    have h2tZ : (2 : ℤ) * tri k = (k : ℤ) * (k + 1) := by exact_mod_cast h2t
    have hid : (2 * (k : ℤ) + 1) ^ 2 - 4 * ((k : ℤ) * (k + 1)) = 1 := by ring
    have htriZ : (tri k : ℤ) + 1 = (n : ℤ) * n := by linarith
    exact_mod_cast htriZ
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0
    rw [tri_zero] at htri
    nlinarith
  have hlo : tri k ≤ n * n := by omega
  have hhi : n * n < tri (k + 1) := by rw [tri_succ]; omega
  have hK : K n n = k := (K_def n n).trans ((tau_eq_iff (n * n) k).mpr ⟨hlo, hhi⟩)
  refine ⟨hk_sub.trans hK.symm, ?_⟩
  rw [gamma_def, hK]
  omega

/-- Every `n ≥ 100` has at least two primes in `(n, K n n]`, using `SqrtThreeInterval` twice
and `Claim 1.4` (`4/3 < 7/5`). -/
theorem two_le_card_primeGapSet_of_hundred_le {n : ℕ} (hn : 100 ≤ n) :
    2 ≤ (primeGapSet n n).card := by
  have hnR : (33 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 33 ≤ n)
  obtain ⟨p₁, hp₁, hnp₁, hp₁_le⟩ := Nat.exists_prime_gt_and_le_two_div_sqrt_three hnR
  have hp₁_gt : n < p₁ := by exact_mod_cast hnp₁
  have hp₁R : (33 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (by omega : 33 ≤ p₁)
  obtain ⟨p₂, hp₂, hp₁p₂, hp₂_le⟩ := Nat.exists_prime_gt_and_le_two_div_sqrt_three hp₁R
  have hp₂_gt : p₁ < p₂ := by exact_mod_cast hp₁p₂
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp₂_ub : (p₂ : ℝ) ≤ (4 / 3 : ℝ) * (n : ℝ) := by
    calc (p₂ : ℝ) ≤ 2 * (p₁ : ℝ) / Real.sqrt 3 := hp₂_le
      _ ≤ 2 * (2 * (n : ℝ) / Real.sqrt 3) / Real.sqrt 3 := by gcongr
      _ = 4 * (n : ℝ) / (Real.sqrt 3 ^ 2) := by ring
      _ = (4 / 3 : ℝ) * (n : ℝ) := by rw [hsq3]; ring
  have hK_real := real_claim_one_four hn
  have hp₂_K : (p₂ : ℝ) ≤ (K n n : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  have hp₂_le_K : p₂ ≤ K n n := by exact_mod_cast hp₂_K
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ primeGapSet n n := by
    intro p hp
    rw [mem_primeGapSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨hp₁_gt, hp₂_gt.le.trans hp₂_le_K, hp₁⟩
    · exact ⟨hp₁_gt.trans hp₂_gt, hp₂_le_K, hp₂⟩
  have hcard2 : ({p₁, p₂} : Finset ℕ).card = 2 := Finset.card_pair hp₂_gt.ne
  exact hcard2 ▸ Finset.card_le_card hsub

/-- Any Pell solution `(n, t)` with `100 ≤ n` yields an unpackable `n × n` grid. -/
theorem not_admitsPerfectPacking_of_pell_sol {n t : ℕ} (hn : 100 ≤ n) (ht : 0 < t)
    (h : (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7) : ¬ AdmitsPerfectPacking n n := by
  have hgam := (K_and_gamma_of_pell_sol (by omega) ht h).2
  have hcard := two_le_card_primeGapSet_of_hundred_le hn
  exact not_admitsPerfectPacking_of_small_gap le_rfl (by omega)

/-- Theorem 3 (`results.tex`, `thm:basic-imposibility`): infinitely many positive integers `n`
for which the `n × n` grid admits no perfect packing. -/
theorem infinite_not_admitsPerfectPacking :
    {n : ℕ | 0 < n ∧ ¬ AdmitsPerfectPacking n n}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun hbdd ↦ ?_
  obtain ⟨N, hN⟩ := hbdd
  have hinf := infinite_pell_solutions
  have hunbdd : ¬ BddAbove
      {n : ℕ | 0 < n ∧ ∃ t : ℕ, 0 < t ∧ (t : ℤ) ^ 2 - 8 * (n : ℤ) ^ 2 = -7} :=
    Set.Infinite.not_bddAbove hinf
  rw [not_bddAbove_iff] at hunbdd
  obtain ⟨n, ⟨hn0, t, ht0, hsol⟩, hn_gt⟩ := hunbdd (max N 100)
  have hn100 : 100 ≤ n := (le_max_right N 100).trans_lt hn_gt |>.le
  have hnot := not_admitsPerfectPacking_of_pell_sol hn100 ht0 hsol
  have hle := hN ⟨hn0, hnot⟩
  have hn_gt_N : N < n := lt_of_le_of_lt (le_max_left N 100) hn_gt
  omega

/-! ### Section 7: Unconditional Theorem 4 (`results.tex:305-309`) -/

private lemma tendsto_log_div_log_seven_fifths :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log ((7 / 5 : ℝ) * (n : ℝ))) atTop (𝓝 1) := by
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun n : ℕ ↦ Real.log (7 / 5 : ℝ) * (Real.log (n : ℝ))⁻¹ + 1)
      atTop (𝓝 (Real.log (7 / 5 : ℝ) * 0 + 1)) :=
    (hlog_inv.const_mul _).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hsum
  have hinv := hsum.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
  rw [Real.log_mul (by norm_num) hn_pos.ne']
  field_simp [hlog_ne]

private lemma tendsto_primeCounting_seven_fifths_sub_div :
    Tendsto
      (fun n : ℕ ↦
        ((Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) - (Nat.primeCounting n : ℝ)) /
          ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (2 / 5 : ℝ)) := by
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNT_n :
      Tendsto (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 1) :=
    (hPNT.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [Nat.floor_natCast]
  have h75_top : Tendsto (fun n : ℕ ↦ (7 / 5 : ℝ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 7 / 5)
  have hPNT_75 :
      Tendsto
        (fun n : ℕ ↦
          (Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) /
            (((7 / 5 : ℝ) * (n : ℝ)) / Real.log ((7 / 5 : ℝ) * (n : ℝ))))
        atTop (𝓝 1) :=
    hPNT.comp h75_top
  have h75_term :
      Tendsto
        (fun n : ℕ ↦
          (Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
        atTop (𝓝 (7 / 5 : ℝ)) := by
    have hprod := (hPNT_75.mul tendsto_log_div_log_seven_fifths).const_mul (7 / 5 : ℝ)
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have h75_gt1 : (1 : ℝ) < (7 / 5 : ℝ) * (n : ℝ) := by linarith
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn1).ne'
    have hlog75_ne : Real.log ((7 / 5 : ℝ) * (n : ℝ)) ≠ 0 := (Real.log_pos h75_gt1).ne'
    generalize Real.log ((7 / 5 : ℝ) * (n : ℝ)) = L at hlog75_ne ⊢
    generalize Real.log (n : ℝ) = Ln at hlog_ne ⊢
    field_simp [hn_ne, hlog_ne, hlog75_ne]
  have hdiff := h75_term.sub hPNT_n
  norm_num at hdiff
  exact hdiff.congr fun n ↦ (sub_div _ _ _).symm

private lemma tendsto_natCast_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hsq_mul : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsq_pos
    have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← hsq_mul, Real.log_mul hsq_pos.ne' hsq_pos.ne', ← two_mul]
    linarith
  have hdiv : (n : ℝ) / (2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left hn_pos.le hlog_pos hlog_le
  have heq : Real.sqrt (n : ℝ) / 2 = (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
    rw [div_eq_div_iff (by norm_num) (by positivity)]
    calc Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ))
        = 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = (n : ℝ) * 2 := by rw [hsq_mul]; ring
  linarith

/-- Unconditional Theorem 4 (`results.tex`, lines 305--309): for every fixed `c : ℕ`, only
finitely many positive `n` with `gamma n n = c` admit a perfect packing of the `n × n` grid. -/
theorem finite_admitsPerfectPacking_of_gamma_eq (c : ℕ) :
    {n : ℕ | 0 < n ∧ gamma n n = c ∧ AdmitsPerfectPacking n n}.Finite := by
  have hev_ratio :=
    (tendsto_order.mp tendsto_primeCounting_seven_fifths_sub_div).1 (1 / 5 : ℝ) (by norm_num)
  have hev_quot := tendsto_natCast_div_log_atTop.eventually_ge_atTop (5 * ((c : ℝ) + 1))
  have hev := (eventually_ge_atTop 100).and (hev_ratio.and hev_quot)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine (Finset.finite_toSet (Finset.range N)).subset fun n ⟨_, hgam, hadm⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  have hnN : N ≤ n := Nat.not_lt.mp hlt
  obtain ⟨hn100, hratio, hquot⟩ := hN n hnN
  have hc_pos : (0 : ℝ) < 5 * ((c : ℝ) + 1) := by positivity
  have hquot_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := hc_pos.trans_le hquot
  have hdiff_gt : (c : ℝ) + 1 <
      (Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) - (Nat.primeCounting n : ℝ) := by
    have hmul := (lt_div_iff₀ hquot_pos).mp hratio
    linarith
  have hfloor_le_K : ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ ≤ K n n := by
    have hK_real := real_claim_one_four hn100
    have hf : (⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (7 / 5 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    exact Nat.cast_le.mp (hf.trans (by linarith))
  have hn_le_floor : n ≤ ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ := by
    conv_lhs => rw [← Nat.floor_natCast (R := ℝ) n]
    exact Nat.floor_mono (by linarith)
  have hcnt_le :
      Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ - Nat.primeCounting n ≤
        (primeGapSet n n).card := by
    rw [← Nat.card_primes_Ioc_eq_primeCounting_sub hn_le_floor]
    exact Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfloor_le_K))
  have hmono : Nat.primeCounting n ≤ Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ :=
    Nat.monotone_primeCounting hn_le_floor
  have hcnt_real :
      (Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ : ℝ) - (Nat.primeCounting n : ℝ) ≤
        ((primeGapSet n n).card : ℝ) := by
    have hcast : ((Nat.primeCounting ⌊(7 / 5 : ℝ) * (n : ℝ)⌋₊ - Nat.primeCounting n : ℕ) : ℝ) ≤
        ((primeGapSet n n).card : ℝ) := by exact_mod_cast hcnt_le
    rwa [Nat.cast_sub hmono] at hcast
  have hgap_gt : c < (primeGapSet n n).card := by
    have h1 : (c : ℝ) + 1 < ((primeGapSet n n).card : ℝ) := hdiff_gt.trans_le hcnt_real
    exact Nat.lt_of_not_le fun hle ↦ by
      have hleR : ((primeGapSet n n).card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hle
      linarith
  exact not_admitsPerfectPacking_of_small_gap le_rfl (hgam ▸ hgap_gt) hadm

end Papers.arxiv_2403_12195
