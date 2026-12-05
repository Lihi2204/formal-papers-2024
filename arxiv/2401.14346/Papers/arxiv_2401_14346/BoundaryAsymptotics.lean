module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2401_14346.PeriodicityAndMines

/-!
# Generating Function and Asymptotic Growth of Boundary Landmine Deaths

This module formalizes the second half of Section 7 of É. Angelini, M. S. Branicky, G. Resta,
N. J. A. Sloane, and D. W. Wilson, *The Comma Sequence: A Simple Sequence With Bizarre Properties*
(`arXiv:2401.14346`) under standard Lean axioms, building on Conjecture 7.1
proved in `Papers.arxiv_2401_14346.PeriodicityAndMines`.

## Main declarations

- `boundaryDeathsSeries`, `triangularDiffSeries`, `geomTriangularTerm`, `geomTriangularSeries`,
  `one_sub_X_pow_mul_geomTriangularTerm`, `geomTriangularSeries_eq_triangularDiffSeries`,
  `one_sub_X_mul_boundaryDeathsSeries`: generating-function identity `\eqref{Eq7.2}` in
  `PowerSeries ℤ`.
- `oddDivisorsCount`, `triangularIndicator`, `triangularDiffCount_eq_oddDivisorsCount_sub`:
  odd-divisor decomposition `A136107(m) = A001227(m) - A010054(m)`.
- `commaBoundaryDeaths_Icc_two_twentyFour`: verification of `\eqref{Eq7.1}` (`D(b)` for
  `2 ≤ b ≤ 24`, OEIS A368364).
- `sum_Icc_oddDivisorsCount_eq`, `abs_commaBoundaryDeaths_sub_le`,
  `tendsto_commaBoundaryDeaths_div_leading`: partial-sum identity via `ArithmeticFunction.σ 0`
  and explicit `O(√b)` asymptotic `\eqref{Eq7.3}`–`\eqref{Eq7.5}` around
  `b * (Real.log (2 * b) / 2 + Real.eulerMascheroniConstant - 1 / 2)`.

## Source correspondence

- `\eqref{Eq7.1}`: `commaBoundaryDeaths_Icc_two_twentyFour`.
- `\eqref{Eq7.2}`: `boundaryDeathsSeries`, `triangularDiffSeries`, `geomTriangularTerm`,
  `geomTriangularSeries`, `one_sub_X_pow_mul_geomTriangularTerm`,
  `geomTriangularSeries_eq_triangularDiffSeries`, `one_sub_X_mul_boundaryDeathsSeries`.
- `\eqref{Eq7.3}`–`\eqref{Eq7.5}`: `oddDivisorsCount`, `triangularIndicator`,
  `triangularDiffCount_eq_oddDivisorsCount_sub`, `sum_Icc_oddDivisorsCount_eq`,
  `abs_commaBoundaryDeaths_sub_le`, `tendsto_commaBoundaryDeaths_div_leading`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset Filter Topology ArithmeticFunction PaperLib.ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### Generating function identity `\eqref{Eq7.2}` in `PowerSeries ℤ` -/

/-- Formal power series `D(X) = ∑_{b ≥ 2} D(b) X ^ b` in `PowerSeries ℤ`. -/
noncomputable def boundaryDeathsSeries : PowerSeries ℤ :=
  PowerSeries.mk fun b ↦ if 2 ≤ b then (commaBoundaryDeaths b 1 : ℤ) else 0

theorem boundaryDeathsSeries_def :
    boundaryDeathsSeries =
      PowerSeries.mk fun b ↦ if 2 ≤ b then (commaBoundaryDeaths b 1 : ℤ) else 0 := rfl

/-- Formal power series `∑_{m ≥ 0} triangularDiffCount m * X ^ m` in `PowerSeries ℤ`. -/
noncomputable def triangularDiffSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ (triangularDiffCount m : ℤ)

theorem triangularDiffSeries_def :
    triangularDiffSeries = PowerSeries.mk fun m ↦ (triangularDiffCount m : ℤ) := rfl

/-- The `n`-th geometric summand `X ^ (n * (n + 3) / 2) / (1 - X ^ n)` in `PowerSeries ℤ`. -/
noncomputable def geomTriangularTerm (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦
    if n * (n + 3) / 2 ≤ m ∧ n ∣ (m - n * (n + 3) / 2) then (1 : ℤ) else 0

theorem geomTriangularTerm_def (n : ℕ) :
    geomTriangularTerm n =
      PowerSeries.mk fun m ↦
        if n * (n + 3) / 2 ≤ m ∧ n ∣ (m - n * (n + 3) / 2) then (1 : ℤ) else 0 := rfl

/-- For every `n ≥ 1`, `(1 - X ^ n) * geomTriangularTerm n = X ^ (n * (n + 3) / 2)` in
`PowerSeries ℤ`. -/
theorem one_sub_X_pow_mul_geomTriangularTerm {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ n) * geomTriangularTerm n = PowerSeries.X ^ (n * (n + 3) / 2) := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', geomTriangularTerm,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  have hn_le_t : n ≤ n * (n + 3) / 2 := by
    have : 2 * n ≤ n * (n + 3) := by nlinarith
    omega
  by_cases h4 : m = n * (n + 3) / 2
  · subst h4
    have h1 : n * (n + 3) / 2 ≤ n * (n + 3) / 2 ∧
        n ∣ (n * (n + 3) / 2 - n * (n + 3) / 2) := ⟨le_rfl, by simp⟩
    simp only [h1, and_self, ↓reduceIte]
    by_cases h2 : n ≤ n * (n + 3) / 2
    · have hnot : ¬ (n * (n + 3) / 2 ≤ n * (n + 3) / 2 - n) := by omega
      simp [h2, hnot]
    · simp [h2]
  · simp only [h4, ↓reduceIte, sub_eq_zero, ← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨htm, hdvd⟩
      have hpos_diff : 1 ≤ m - n * (n + 3) / 2 := by omega
      have hn_le_diff : n ≤ m - n * (n + 3) / 2 := Nat.le_of_dvd hpos_diff hdvd
      have hdvd_sub : n ∣ (m - n - n * (n + 3) / 2) := by
        rw [show m - n - n * (n + 3) / 2 = m - n * (n + 3) / 2 - n by omega]
        exact Nat.dvd_sub hdvd (dvd_refl n)
      exact ⟨by omega, by omega, hdvd_sub⟩
    · rintro ⟨hnm, htm', hdvd'⟩
      have heq_sub : m - n * (n + 3) / 2 = (m - n - n * (n + 3) / 2) + n := by omega
      refine ⟨by omega, ?_⟩
      rw [heq_sub]
      exact dvd_add hdvd' (dvd_refl n)

/-- Formal power series `∑_{n ≥ 1} X ^ (n * (n + 3) / 2) / (1 - X ^ n)` in `PowerSeries ℤ`. -/
noncomputable def geomTriangularSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.Icc 1 m,
      if n * (n + 3) / 2 ≤ m ∧ n ∣ (m - n * (n + 3) / 2) then (1 : ℤ) else 0

theorem geomTriangularSeries_def :
    geomTriangularSeries =
      PowerSeries.mk fun m ↦
        ∑ n ∈ Finset.Icc 1 m,
          if n * (n + 3) / 2 ≤ m ∧ n ∣ (m - n * (n + 3) / 2) then (1 : ℤ) else 0 := rfl

/-- Coefficientwise equality `geomTriangularSeries = triangularDiffSeries` in `PowerSeries ℤ`. -/
theorem geomTriangularSeries_eq_triangularDiffSeries :
    geomTriangularSeries = triangularDiffSeries := by
  ext m
  rw [geomTriangularSeries, triangularDiffSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    triangularDiffCount_def]
  norm_cast
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun d _ ↦ (d, (m - d * (d + 3) / 2) / d + 1)) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdm⟩, hle, hdvd⟩ := hd
    set q := (m - d * (d + 3) / 2) / d
    set n := q + 1
    have hmul : d * q = m - d * (d + 3) / 2 := Nat.mul_div_cancel' hdvd
    have h2_d3 := two_mul_tri_shift d
    have hdn_eq : d * (2 * n + d + 1) = 2 * m := by
      have h2m : 2 * m = d * (d + 3) + 2 * (d * q) := by omega
      have hring : d * (2 * (q + 1) + d + 1) = d * (d + 3) + 2 * (d * q) := by ring
      rw [show n = q + 1 from rfl, hring, h2m]
    have heq : triangular (d + n) = triangular n + m :=
      (triangular_add_eq_iff d n m).mpr hdn_eq
    have hn1 : 1 ≤ n := Nat.le_add_left 1 q
    obtain ⟨hsum_le, _⟩ := triangular_sub_triangular_ge hn1 hd1
    have hcomm_t : triangular (n + d) = triangular (d + n) := congrArg triangular (add_comm n d)
    rw [hcomm_t] at hsum_le
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hd1, hdm⟩, ⟨hn1, by omega⟩⟩, heq⟩
  · intro d₁ _ d₂ _ heq
    exact congrArg Prod.fst heq
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hd1, hdm⟩, ⟨hn1, hnm⟩⟩, heq⟩ := hp
    have hprod := (triangular_add_eq_iff p.1 p.2 m).mp heq
    have h2_d3 := two_mul_tri_shift p.1
    have hp2_eq : (p.2 - 1) + 1 = p.2 := Nat.sub_add_cancel hn1
    have h2m : 2 * m = p.1 * (p.1 + 3) + 2 * (p.1 * (p.2 - 1)) := by
      have hring : p.1 * (2 * ((p.2 - 1) + 1) + p.1 + 1) =
          p.1 * (p.1 + 3) + 2 * (p.1 * (p.2 - 1)) := by ring
      rw [hp2_eq] at hring
      omega
    have hle_m : p.1 * (p.1 + 3) / 2 ≤ m := by omega
    have hsub_m : m - p.1 * (p.1 + 3) / 2 = p.1 * (p.2 - 1) := by omega
    refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdm⟩,
      ⟨hle_m, ⟨p.2 - 1, hsub_m⟩⟩⟩, ?_⟩
    rw [hsub_m, Nat.mul_div_cancel_left _ (by omega : 0 < p.1), hp2_eq]

/-- **Generating-function identity `\eqref{Eq7.2}` in `PowerSeries ℤ`**:
`(1 - X) * D(X) = ∑_{n ≥ 1} X ^ (n * (n + 3) / 2) / (1 - X ^ n) - X ^ 2`. -/
theorem one_sub_X_mul_boundaryDeathsSeries :
    (1 - PowerSeries.X) * boundaryDeathsSeries = geomTriangularSeries - PowerSeries.X ^ 2 := by
  rw [geomTriangularSeries_eq_triangularDiffSeries]
  ext b
  rw [sub_mul, one_mul, map_sub, map_sub, boundaryDeathsSeries, triangularDiffSeries,
    PowerSeries.coeff_X_pow]
  rcases b with _ | _ | _ | b'
  · simp [PowerSeries.coeff_mk]
  · simp [PowerSeries.coeff_mk, triangularDiffCount_one]
  · simp [PowerSeries.coeff_mk, commaBoundaryDeaths_one_eq_sum_Icc_three le_rfl,
      triangularDiffCount_two]
  · have hb3 : 2 ≤ b' + 3 := by omega
    have hb2_prev : 2 ≤ b' + 2 := by omega
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero]
    rw [commaBoundaryDeaths_one_eq_sum_Icc_three hb3,
      commaBoundaryDeaths_one_eq_sum_Icc_three hb2_prev]
    have hsplit : Finset.Icc 3 (b' + 3) = insert (b' + 3) (Finset.Icc 3 (b' + 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    push_cast
    ring

/-! ### Odd-divisor bridge and `O(√b)` asymptotic `\eqref{Eq7.3}`–`\eqref{Eq7.5}` -/

/-- Number of positive odd divisors of `m` (OEIS A001227). -/
def oddDivisorsCount (m : ℕ) : ℕ := (m.divisors.filter (fun d ↦ d % 2 = 1)).card

theorem oddDivisorsCount_def (m : ℕ) :
    oddDivisorsCount m = (m.divisors.filter (fun d ↦ d % 2 = 1)).card := rfl

@[simp, grind =] theorem oddDivisorsCount_zero : oddDivisorsCount 0 = 0 := by
  simp [oddDivisorsCount]

/-- Indicator `1` if `m` is a positive triangular number `T(k)` (`k ≥ 1`), and `0` otherwise
(OEIS A010054). -/
def triangularIndicator (m : ℕ) : ℕ :=
  if 0 < ((Finset.Icc 1 m).filter (fun k ↦ triangular k = m)).card then 1 else 0

theorem triangularIndicator_def (m : ℕ) :
    triangularIndicator m =
      if 0 < ((Finset.Icc 1 m).filter (fun k ↦ triangular k = m)).card then 1 else 0 := rfl

@[simp, grind =] theorem triangularIndicator_zero : triangularIndicator 0 = 0 := by
  simp [triangularIndicator]

private lemma triangularIndicator_eq_one_iff (m : ℕ) :
    triangularIndicator m = 1 ↔ ∃ k ∈ Finset.Icc 1 m, triangular k = m := by
  unfold triangularIndicator
  split_ifs with hpos
  · rw [Finset.card_pos] at hpos
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    obtain ⟨k, hk⟩ := hpos
    exact ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
  · rw [Finset.card_pos] at hpos
    refine ⟨by simp, fun ⟨k, hk, htk⟩ ↦ hpos ⟨k, Finset.mem_filter.mpr ⟨hk, htk⟩⟩⟩

private lemma triangularIndicator_eq_zero_iff (m : ℕ) :
    triangularIndicator m = 0 ↔ ¬ ∃ k ∈ Finset.Icc 1 m, triangular k = m := by
  unfold triangularIndicator
  split_ifs with hpos
  · rw [Finset.card_pos] at hpos
    refine ⟨by simp, fun hnot ↦ ?_⟩
    obtain ⟨k, hk⟩ := hpos
    exact absurd ⟨k, (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩ hnot
  · rw [Finset.card_pos] at hpos
    exact ⟨fun _ ⟨k, hk, htk⟩ ↦ hpos ⟨k, Finset.mem_filter.mpr ⟨hk, htk⟩⟩, fun _ ↦ rfl⟩

/-- Identity `A136107(m) = A001227(m) - A010054(m)`: for every `m ≥ 1`,
`triangularDiffCount m = oddDivisorsCount m - triangularIndicator m`. -/
theorem triangularDiffCount_eq_oddDivisorsCount_sub {m : ℕ} (hm : 1 ≤ m) :
    triangularDiffCount m = oddDivisorsCount m - triangularIndicator m := by
  set S_all := (Finset.Icc 1 m ×ˢ Finset.Icc 0 m).filter
    (fun p ↦ triangular (p.1 + p.2) = triangular p.2 + m)
  set S_pos := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
    (fun p ↦ triangular (p.1 + p.2) = triangular p.2 + m)
  set S_zero := S_all.filter (fun p ↦ p.2 = 0)
  have hsplit_all : S_all.card = S_pos.card + S_zero.card := by
    have hcomp : S_all.filter (fun p ↦ ¬ p.2 = 0) = S_pos := by
      ext p
      simp only [S_all, S_pos, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    rw [← hcomp, add_comm]
    exact (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ p.2 = 0)).symm
  have hzero_eq : S_zero.card = triangularIndicator m := by
    by_cases hex : ∃ k ∈ Finset.Icc 1 m, triangular k = m
    · obtain ⟨k, hk_mem, htk⟩ := hex
      have huniq : S_zero = {(k, 0)} := by
        ext p
        constructor
        · intro hp
          have hp_all := (Finset.mem_filter.mp hp).1
          have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp).2
          have heq : triangular (p.1 + p.2) = triangular p.2 + m :=
            (Finset.mem_filter.mp hp_all).2
          rw [hp2, add_zero, triangular_zero, zero_add] at heq
          exact Finset.mem_singleton.mpr
            (Prod.ext (triangular_strictMono.injective (heq.trans htk.symm)) hp2)
        · intro hp
          rw [Finset.mem_singleton.mp hp]
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hk_mem, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩, by simp [htk]⟩, rfl⟩
      rw [huniq, Finset.card_singleton,
        (triangularIndicator_eq_one_iff m).mpr ⟨k, hk_mem, htk⟩]
    · have hemp : S_zero = ∅ := by
        ext p
        simp only [Finset.notMem_empty, iff_false]
        intro hp
        have hp_all := (Finset.mem_filter.mp hp).1
        have hp2 : p.2 = 0 := (Finset.mem_filter.mp hp).2
        have hp_prod := (Finset.mem_filter.mp hp_all).1
        have hp1 := (Finset.mem_product.mp hp_prod).1
        have heq : triangular (p.1 + p.2) = triangular p.2 + m :=
          (Finset.mem_filter.mp hp_all).2
        rw [hp2, add_zero, triangular_zero, zero_add] at heq
        exact hex ⟨p.1, hp1, heq⟩
      rw [hemp, Finset.card_empty, (triangularIndicator_eq_zero_iff m).mpr hex]
  have hall_eq_odd : S_all.card = oddDivisorsCount m := by
    rw [oddDivisorsCount]
    refine Finset.card_bij
      (fun p _ ↦ if p.1 % 2 = 1 then p.1 else 2 * p.2 + p.1 + 1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      obtain ⟨⟨⟨hd1, hdm⟩, ⟨_, hnm⟩⟩, heq⟩ := hp
      have hprod := (triangular_add_eq_iff p.1 p.2 m).mp heq
      rw [Finset.mem_filter, Nat.mem_divisors]
      split_ifs with hodd
      · refine ⟨⟨?_, by omega⟩, hodd⟩
        have hdvd2 : p.1 ∣ 2 * m := ⟨2 * p.2 + p.1 + 1, hprod.symm⟩
        have hcop : Nat.Coprime p.1 2 :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
        exact hcop.dvd_of_dvd_mul_left hdvd2
      · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : p.1 % 2 = 0)
        refine ⟨⟨⟨k, by nlinarith⟩, by omega⟩, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp₁ hp₂
      obtain ⟨⟨⟨hd1_1, _⟩, _⟩, heq₁⟩ := hp₁
      obtain ⟨⟨⟨hd2_1, _⟩, _⟩, heq₂⟩ := hp₂
      have hprod₁ := (triangular_add_eq_iff p₁.1 p₁.2 m).mp heq₁
      have hprod₂ := (triangular_add_eq_iff p₂.1 p₂.2 m).mp heq₂
      split_ifs at heq with h1 h2 h2
      · have hv_eq : 2 * p₁.2 + p₁.1 + 1 = 2 * p₂.2 + p₂.1 + 1 :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < p₁.1) (by rw [hprod₁, ← hprod₂, heq])
        exact Prod.ext heq (by omega)
      · exfalso
        have hlt₁ : p₁.1 < 2 * p₁.2 + p₁.1 + 1 := by omega
        rw [heq] at hprod₁
        have hgt₂ : 2 * p₂.2 + p₂.1 + 1 < p₂.1 := by nlinarith
        omega
      · exfalso
        rw [← heq] at hprod₂
        have hgt₁ : 2 * p₁.2 + p₁.1 + 1 < p₁.1 := by nlinarith
        have hlt₂ : p₂.1 < 2 * p₂.2 + p₂.1 + 1 := by omega
        omega
      · have hd_eq : p₁.1 = p₂.1 :=
          Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * p₁.2 + p₁.1 + 1)
            (by rw [hprod₁, ← hprod₂, heq])
        exact Prod.ext hd_eq (by omega)
    · intro w hw
      rw [Finset.mem_filter, Nat.mem_divisors] at hw
      obtain ⟨⟨hdvd, _⟩, hodd⟩ := hw
      have hw1 : 1 ≤ w := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hwm : w ≤ m := Nat.le_of_dvd (by omega) hdvd
      set v := 2 * m / w
      have hwv : w * v = 2 * m := Nat.mul_div_cancel' (dvd_mul_of_dvd_right hdvd 2)
      have hv_le : v ≤ 2 * m := by nlinarith
      have hv_even : v % 2 = 0 := by
        obtain ⟨q, rfl⟩ := hdvd
        have : v = 2 * q := by
          rw [show v = 2 * (w * q) / w from rfl, show 2 * (w * q) = w * (2 * q) by ring,
            Nat.mul_div_cancel_left _ (by omega)]
        omega
      by_cases hlt : w < v
      · set n := (v - w - 1) / 2
        have hvn : 2 * n + w + 1 = v := by omega
        have htri_eq : triangular (w + n) = triangular n + m :=
          (triangular_add_eq_iff w n m).mpr (by rw [hvn, hwv])
        have hn_le : n ≤ m := by omega
        refine ⟨(w, n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hw1, hwm⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩⟩, htri_eq⟩, ?_⟩
        dsimp only; exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hodd hnot)
      · have hgt : v < w := by omega
        have hv1 : 1 ≤ v := by nlinarith
        set n := (w - v - 1) / 2
        have hwn : 2 * n + v + 1 = w := by omega
        have htri_eq : triangular (v + n) = triangular n + m :=
          (triangular_add_eq_iff v n m).mpr (by rw [hwn, mul_comm v w, hwv])
        have hn_le : n ≤ m := by omega
        refine ⟨(v, n), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hv1, by omega⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩⟩,
            htri_eq⟩, ?_⟩
        dsimp only
        rw [← hwn]
        exact ite_eq_right_iff.mpr (fun hodd' ↦ by omega)
  change S_pos.card = oddDivisorsCount m - triangularIndicator m
  omega

/-- Verification of `\eqref{Eq7.1}` (`D(b)` for `2 ≤ b ≤ 24`, OEIS A368364). -/
theorem commaBoundaryDeaths_Icc_two_twentyFour :
    (List.range' 2 23).map (fun b ↦ commaBoundaryDeaths b 1) =
      [0, 1, 2, 4, 5, 7, 8, 11, 12, 14, 16, 18, 20, 23, 24, 26, 29, 31, 33, 36, 38, 40, 42] := by
  have hcongr : (List.range' 2 23).map (fun b ↦ commaBoundaryDeaths b 1) =
      (List.range' 2 23).map (fun b ↦
        ∑ m ∈ Finset.Icc 3 b, (oddDivisorsCount m - triangularIndicator m)) := by
    refine List.map_congr_left fun b hb ↦ ?_
    rw [List.mem_range'] at hb
    rw [commaBoundaryDeaths_one_eq_sum_Icc_three (by omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact triangularDiffCount_eq_oddDivisorsCount_sub (by have := (Finset.mem_Icc.mp hm).1; omega)
  rw [hcongr]
  decide

/-- Partial-sum identity for `oddDivisorsCount`:
`∑ m ∈ Finset.Icc 1 b, oddDivisorsCount m = summatory (σ 0) b - summatory (σ 0) (b / 2)`. -/
theorem sum_Icc_oddDivisorsCount_eq (b : ℕ) :
    ∑ m ∈ Finset.Icc 1 b, oddDivisorsCount m =
      summatory (σ 0) (b : ℝ) - summatory (σ 0) ((b / 2 : ℕ) : ℝ) := by
  rw [summatory_natCast, summatory_natCast]
  have hsplit_m : ∀ m ∈ Finset.Icc 1 b,
      σ 0 m = oddDivisorsCount m + (m.divisors.filter (fun d ↦ ¬ d % 2 = 1)).card := by
    intro m _
    rw [ArithmeticFunction.sigma_zero_apply, oddDivisorsCount]
    exact (Finset.card_filter_add_card_filter_not (fun d ↦ d % 2 = 1)).symm
  rw [Finset.sum_congr rfl hsplit_m, Finset.sum_add_distrib]
  suffices heven : ∑ m ∈ Finset.Icc 1 b, (m.divisors.filter (fun d ↦ ¬ d % 2 = 1)).card =
      ∑ j ∈ Finset.Icc 1 (b / 2), σ 0 j by omega
  have hterm : ∀ m ∈ Finset.Icc 1 b,
      (m.divisors.filter (fun d ↦ ¬ d % 2 = 1)).card =
        if 2 ∣ m then σ 0 (m / 2) else 0 := by
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    split_ifs with hdvd2
    · rw [ArithmeticFunction.sigma_zero_apply]
      refine Finset.card_bij (fun d _ ↦ d / 2) ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, _⟩, hnotodd⟩ := hd
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        obtain ⟨q, hq⟩ := hdvd
        obtain ⟨k, rfl⟩ := h2d
        refine ⟨q, ?_⟩
        have hassoc : 2 * k * q = 2 * (k * q) := by ring
        rw [hq, hassoc, Nat.mul_div_cancel_left (k * q) (by omega),
          Nat.mul_div_cancel_left k (by omega)]
      · intro d₁ hd₁ d₂ hd₂ heq
        have h2_1 : d₁ % 2 = 0 := by
          have := (Finset.mem_filter.mp hd₁).2; omega
        have h2_2 : d₂ % 2 = 0 := by
          have := (Finset.mem_filter.mp hd₂).2; omega
        omega
      · intro k hk
        rw [Nat.mem_divisors] at hk
        obtain ⟨⟨q, hq⟩, _⟩ := hk
        refine ⟨2 * k, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q, ?_⟩, by omega⟩, by omega⟩,
          Nat.mul_div_cancel_left k (by omega)⟩
        calc m = 2 * (m / 2) := (Nat.mul_div_cancel' hdvd2).symm
          _ = 2 * (k * q) := by rw [hq]
          _ = 2 * k * q := by ring
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hnotodd
      rw [Nat.mem_divisors] at hd
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      exact hdvd2 (dvd_trans h2d hd.1)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ |>.symm
  · intro j hj
    obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmb⟩, ⟨j, rfl⟩⟩ := hm
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
  · intro j _
    rw [Nat.mul_div_cancel_left j (by omega)]

private lemma one_le_oddDivisorsCount {m : ℕ} (hm : 1 ≤ m) : 1 ≤ oddDivisorsCount m :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), rfl⟩⟩

private lemma sum_Icc_triangularIndicator_le (b : ℕ) :
    (∑ m ∈ Finset.Icc 1 b, (triangularIndicator m : ℝ)) ≤ 2 * Real.sqrt (b : ℝ) := by
  have hcard_le : (∑ m ∈ Finset.Icc 1 b, triangularIndicator m) ≤ ⌊Real.sqrt (2 * (b : ℝ))⌋₊ := by
    have hsum_eq : ∑ m ∈ Finset.Icc 1 b, triangularIndicator m =
        ((Finset.Icc 1 b).filter
          (fun m ↦ 0 < ((Finset.Icc 1 m).filter (fun k ↦ triangular k = m)).card)).card := by
      rw [Finset.card_filter]
      rfl
    rw [hsum_eq]
    calc ((Finset.Icc 1 b).filter
            (fun m ↦ 0 < ((Finset.Icc 1 m).filter (fun k ↦ triangular k = m)).card)).card
        ≤ ((Finset.Icc 1 ⌊Real.sqrt (2 * (b : ℝ))⌋₊).image triangular).card := by
          refine Finset.card_le_card fun m hm ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc, Finset.card_pos] at hm
          obtain ⟨⟨_, hmb⟩, k, hk_filt⟩ := hm
          obtain ⟨hk_mem, htk⟩ := Finset.mem_filter.mp hk_filt
          obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_mem
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, htk⟩
          rw [Nat.le_floor_iff (Real.sqrt_nonneg _),
            Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
          have h2t : 2 * triangular k = k * (k + 1) := two_mul_triangular k
          have hsq : k * k ≤ 2 * b := by nlinarith
          exact_mod_cast (show k ^ 2 ≤ 2 * b by nlinarith)
      _ ≤ (Finset.Icc 1 ⌊Real.sqrt (2 * (b : ℝ))⌋₊).card := Finset.card_image_le
      _ = ⌊Real.sqrt (2 * (b : ℝ))⌋₊ := Nat.card_Icc _ _
  have hfloor : ((⌊Real.sqrt (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (2 * (b : ℝ)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have hsqrt2 : Real.sqrt (2 * (b : ℝ)) ≤ 2 * Real.sqrt (b : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    nlinarith [Real.sqrt_nonneg (b : ℝ)]
  have hcast : ((∑ m ∈ Finset.Icc 1 b, triangularIndicator m : ℕ) : ℝ) ≤
      ((⌊Real.sqrt (2 * (b : ℝ))⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
  push_cast at hcast
  linarith

/-- **Explicit `O(√b)` asymptotic (`\eqref{Eq7.4}`–`\eqref{Eq7.5}`)**: for every base `b ≥ 2`,
`|D(b) - b * (log(2b) / 2 + γ - 1 / 2)| ≤ 15 * √b`. -/
theorem abs_commaBoundaryDeaths_sub_le {b : ℕ} (hb : 2 ≤ b) :
    |(commaBoundaryDeaths b 1 : ℝ) -
        (b : ℝ) * (Real.log (2 * (b : ℝ)) / 2 + Real.eulerMascheroniConstant - 1 / 2)| ≤
      15 * Real.sqrt (b : ℝ) := by
  have hb_real1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hb_real2 : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb_half_ge1 : (1 : ℝ) ≤ (b : ℝ) / 2 := by linarith
  have hsum_diff :
      (∑ m ∈ Finset.Icc 1 b, triangularDiffCount m) + ∑ m ∈ Finset.Icc 1 b, triangularIndicator m =
        ∑ m ∈ Finset.Icc 1 b, oddDivisorsCount m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have h1 := triangularDiffCount_eq_oddDivisorsCount_sub hm1
    have h2 := one_le_oddDivisorsCount hm1
    have h3 : triangularIndicator m ≤ 1 := by rw [triangularIndicator]; split_ifs <;> omega
    omega
  have hdeaths_nat : commaBoundaryDeaths b 1 + 1 = ∑ m ∈ Finset.Icc 1 b, triangularDiffCount m := by
    have h := commaBoundaryDeaths_one_eq_sum_Icc_two_sub_one hb
    have hpos_sum : 1 ≤ ∑ m ∈ Finset.Icc 2 b, triangularDiffCount m := by
      have h2mem : 2 ∈ Finset.Icc 2 b := Finset.mem_Icc.mpr ⟨le_rfl, hb⟩
      have hle := Finset.single_le_sum (f := triangularDiffCount) (fun _ _ ↦ Nat.zero_le _) h2mem
      rw [triangularDiffCount_two] at hle
      exact hle
    have hsplit : Finset.Icc 1 b = insert 1 (Finset.Icc 2 b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), triangularDiffCount_one, zero_add]
    omega
  have hreal_rel :
      (commaBoundaryDeaths b 1 : ℝ) + 1 + ∑ m ∈ Finset.Icc 1 b, (triangularIndicator m : ℝ) =
        ((summatory (σ 0) (b : ℝ) : ℕ) : ℝ) - ((summatory (σ 0) ((b / 2 : ℕ) : ℝ) : ℕ) : ℝ) := by
    have hnat : commaBoundaryDeaths b 1 + 1 + ∑ m ∈ Finset.Icc 1 b, triangularIndicator m +
        summatory (σ 0) ((b / 2 : ℕ) : ℝ) = summatory (σ 0) (b : ℝ) := by
      have hodd := sum_Icc_oddDivisorsCount_eq b
      have hle_sum : summatory (σ 0) ((b / 2 : ℕ) : ℝ) ≤ summatory (σ 0) (b : ℝ) := by
        rw [summatory_natCast, summatory_natCast]
        exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self b 2))
      omega
    have hcast : ((commaBoundaryDeaths b 1 + 1 + ∑ m ∈ Finset.Icc 1 b, triangularIndicator m +
        summatory (σ 0) ((b / 2 : ℕ) : ℝ) : ℕ) : ℝ) = ((summatory (σ 0) (b : ℝ) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hfloor_half : ⌊(b : ℝ) / 2⌋₊ = b / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩
    · have : ((b / 2 : ℕ) : ℝ) * 2 ≤ (b : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self b 2
      linarith
    · have hlt_nat : b < (b / 2 + 1) * 2 := by omega
      have : (b : ℝ) < ((b / 2 + 1 : ℕ) : ℝ) * 2 := by exact_mod_cast hlt_nat
      push_cast at this
      linarith
  have hsum_half_eq :
      ((summatory (σ 0) ((b / 2 : ℕ) : ℝ) : ℕ) : ℝ) =
        ((summatory (σ 0) ((b : ℝ) / 2) : ℕ) : ℝ) := by
    rw [summatory_eq_summatory_natFloor (σ 0) ((b : ℝ) / 2), hfloor_half]
  rw [hsum_half_eq] at hreal_rel
  have hbnd1 := abs_summatory_sigma_zero_sub_le hb_real1
  have hbnd2 := abs_summatory_sigma_zero_sub_le hb_half_ge1
  have hsqrt_half : Real.sqrt ((b : ℝ) / 2) ≤ Real.sqrt (b : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlog_id :
      ((b : ℝ) * Real.log (b : ℝ) + (2 * Real.eulerMascheroniConstant - 1) * (b : ℝ)) -
        (((b : ℝ) / 2) * Real.log ((b : ℝ) / 2) +
          (2 * Real.eulerMascheroniConstant - 1) * ((b : ℝ) / 2)) =
        (b : ℝ) * (Real.log (2 * (b : ℝ)) / 2 + Real.eulerMascheroniConstant - 1 / 2) := by
    rw [Real.log_div hb_pos.ne' (by norm_num), Real.log_mul (by norm_num) hb_pos.ne']
    ring
  have htri_nonneg : 0 ≤ ∑ m ∈ Finset.Icc 1 b, (triangularIndicator m : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have htri_le := sum_Icc_triangularIndicator_le b
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt (b : ℝ) := Real.one_le_sqrt.mpr hb_real1
  rw [abs_le] at hbnd1 hbnd2 ⊢
  constructor <;> linarith

/-- Leading asymptotic of the boundary death count `\eqref{Eq7.4}`:
`D(b) / ((b / 2) * log(2b)) → 1` as `b → ∞`. -/
theorem tendsto_commaBoundaryDeaths_div_leading :
    Tendsto
      (fun b : ℕ ↦ (commaBoundaryDeaths b 1 : ℝ) / ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2))
      atTop (nhds 1) := by
  have hlog_top : Tendsto (fun b : ℕ ↦ Real.log (2 * (b : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hsqrt_top : Tendsto (fun b : ℕ ↦ Real.sqrt (b : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have herr1 : Tendsto
      (fun b : ℕ ↦
        ((commaBoundaryDeaths b 1 : ℝ) -
          (b : ℝ) * (Real.log (2 * (b : ℝ)) / 2 + Real.eulerMascheroniConstant - 1 / 2)) /
        ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2))
      atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun b : ℕ ↦ 30 / (Real.sqrt (b : ℝ) * Real.log (2 * (b : ℝ)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2b_gt1 : (1 : ℝ) < 2 * (b : ℝ) := by
        have : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
        linarith
      have hlog_pos : 0 < Real.log (2 * (b : ℝ)) := Real.log_pos h2b_gt1
      have hden_pos : 0 < (b : ℝ) * Real.log (2 * (b : ℝ)) / 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
      calc |(commaBoundaryDeaths b 1 : ℝ) -
              (b : ℝ) * (Real.log (2 * (b : ℝ)) / 2 + Real.eulerMascheroniConstant - 1 / 2)| /
            ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2)
          ≤ (15 * Real.sqrt (b : ℝ)) / ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2) :=
            div_le_div_of_nonneg_right (abs_commaBoundaryDeaths_sub_le hb) hden_pos.le
        _ = 30 / (Real.sqrt (b : ℝ) * Real.log (2 * (b : ℝ))) := by
            have hsq : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) :=
              Real.mul_self_sqrt hb_pos.le
            have hsqr_ne : Real.sqrt (b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
            calc (15 * Real.sqrt (b : ℝ)) / ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2)
                = (30 * Real.sqrt (b : ℝ)) /
                    ((Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) * Real.log (2 * (b : ℝ))) := by
                  rw [hsq]; ring
              _ = 30 / (Real.sqrt (b : ℝ) * Real.log (2 * (b : ℝ))) := by
                  field_simp
    · exact tendsto_const_nhds.div_atTop (hsqrt_top.atTop_mul_atTop₀ hlog_top)
  have herr2 : Tendsto
      (fun b : ℕ ↦ (Real.eulerMascheroniConstant - 1 / 2) / (Real.log (2 * (b : ℝ)) / 2))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hlog_top.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hsum_lim : Tendsto
      (fun b : ℕ ↦
        1 + (((commaBoundaryDeaths b 1 : ℝ) -
          (b : ℝ) * (Real.log (2 * (b : ℝ)) / 2 + Real.eulerMascheroniConstant - 1 / 2)) /
          ((b : ℝ) * Real.log (2 * (b : ℝ)) / 2)) +
        (Real.eulerMascheroniConstant - 1 / 2) / (Real.log (2 * (b : ℝ)) / 2))
      atTop (nhds (1 + 0 + 0)) :=
    (tendsto_const_nhds.add herr1).add herr2
  rw [add_zero, add_zero] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with b hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2b_gt1 : (1 : ℝ) < 2 * (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
    linarith
  have hlog_ne : Real.log (2 * (b : ℝ)) ≠ 0 := (Real.log_pos h2b_gt1).ne'
  have hlog_ne' : Real.log ((b : ℝ) * 2) ≠ 0 := by rwa [mul_comm]
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  field_simp
  ring

end Papers.arxiv_2401_14346
