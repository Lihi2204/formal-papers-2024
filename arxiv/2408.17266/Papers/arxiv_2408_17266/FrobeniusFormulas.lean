module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2408_17266.Defs
public import Papers.arxiv_2408_17266.CoprimeAndScaling

import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Explicit Frobenius Number Formulas and Scaling Laws

This module formalizes the explicit Frobenius number formulas and scaling laws for linear
Diophantine equations from Section 2 of
`Sufficient_conditions_for_solvability.tex` (`arXiv:2408.17266`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.17266».minOddEntry`, `Papers.«arxiv-2408.17266».frobeniusNumber_two_cons`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_two_head`: the Frobenius number
  $g(2, a_2, \dots, a_n) = c - 2$, where $c$ is the smallest odd entry among $a_2, \dots, a_n$.
- `Papers.«arxiv-2408.17266».frobeniusNumber_snoc_mul`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_two_mul_prefix`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_two_mul_three`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_two_mul_three_of_odd`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_two_mul_three_of_even_k`: Johnson–Brauer–Shockley
  scaling and its specializations to $(2k, a_2 k, \dots, a_{n-1} k, a_n)$ and $(2k, a k, b)$.
- `Papers.«arxiv-2408.17266».frobeniusNumber_example_2_12_a`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_example_2_12_b`: explicit evaluations
  $g(40, 80, 100, 101) = 1979$ and $g(22, 110, 115) = 2393$.
- `Papers.«arxiv-2408.17266».frobeniusNumber_pair_succ`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_Icc_pair`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_Icc_pair_append`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_eq_first_sub_one_of_interval_subset`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_eq_first_sub_one_of_monotone`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_example_2_16`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_range_ge`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_range_ge_via_selmer`: interval-coverage theorems
  yielding $g(a_1, \dots, a_n) = a_1 - 1$.
- `Papers.«arxiv-2408.17266».frobeniusNumber_selmer_ap`: Selmer's generalized
  arithmetic-progression formula
  $g(a, ha + d, \dots, ha + nd) = h a \lfloor (a - 2) / n \rfloor + (h - 1) a + d (a - 1)$.

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Section 2):

- Proposition 2.10: `minOddEntry`, `frobeniusNumber_two_cons`, `frobeniusNumber_two_head`.
- Johnson–Brauer–Shockley scaling and Proposition 2.11: `frobeniusNumber_snoc_mul`,
  `frobeniusNumber_two_mul_prefix`, `frobeniusNumber_two_mul_three`,
  `frobeniusNumber_two_mul_three_of_odd`, `frobeniusNumber_two_mul_three_of_even_k`.
- Example 2.12: `frobeniusNumber_example_2_12_a`, `frobeniusNumber_example_2_12_b`.
- Proposition 2.13: `frobeniusNumber_pair_succ`, `frobeniusNumber_Icc_pair`.
- Proposition 2.14: `frobeniusNumber_Icc_pair_append`.
- Theorem 2.15: `frobeniusNumber_eq_first_sub_one_of_interval_subset`,
  `frobeniusNumber_eq_first_sub_one_of_monotone`.
- Example 2.16: `frobeniusNumber_example_2_16`.
- Proposition 2.17 and Selmer remark: `frobeniusNumber_range_ge`, `frobeniusNumber_selmer_ap`,
  `frobeniusNumber_range_ge_via_selmer`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-! ### 1. Tuples containing `2` -/

/-- The smallest odd entry of a tuple `b : Fin m → ℕ` (taking default `0` if none is odd). -/
noncomputable def minOddEntry {m : ℕ} (b : Fin m → ℕ) : ℕ :=
  sInf {x : ℕ | ∃ j, b j = x ∧ Odd x}

/-- Definitional expansion of `minOddEntry`. -/
theorem minOddEntry_def {m : ℕ} (b : Fin m → ℕ) :
    minOddEntry b = sInf {x : ℕ | ∃ j, b j = x ∧ Odd x} :=
  rfl

/-- If `b` has at least one odd entry, then `minOddEntry b` occurs as an odd entry of `b`. -/
theorem minOddEntry_mem {m : ℕ} {b : Fin m → ℕ} (h : ∃ j, Odd (b j)) :
    ∃ j, b j = minOddEntry b ∧ Odd (minOddEntry b) := by
  rcases h with ⟨j, hj⟩
  exact Nat.sInf_mem (s := {x : ℕ | ∃ i, b i = x ∧ Odd x}) ⟨b j, j, rfl, hj⟩

/-- If `b` has at least one odd entry, then `minOddEntry b` is odd. -/
theorem odd_minOddEntry {m : ℕ} {b : Fin m → ℕ} (h : ∃ j, Odd (b j)) :
    Odd (minOddEntry b) :=
  (minOddEntry_mem h).choose_spec.2

/-- Every odd entry `b j` bounds `minOddEntry b` from above. -/
theorem minOddEntry_le {m : ℕ} {b : Fin m → ℕ} {j : Fin m} (hj : Odd (b j)) :
    minOddEntry b ≤ b j :=
  Nat.sInf_le ⟨j, rfl, hj⟩

/-- If `tupleGcd (Fin.cons 2 b) = 1`, then at least one entry of `b` is odd. -/
theorem exists_odd_of_tupleGcd_two_cons {m : ℕ} {b : Fin m → ℕ}
    (hcop : tupleGcd (Fin.cons 2 b) = 1) :
    ∃ j, Odd (b j) := by
  by_contra hnone
  have htwo_dvd : 2 ∣ tupleGcd (Fin.cons 2 b) := by
    rw [dvd_tupleGcd_iff]
    intro i
    refine Fin.cases (dvd_refl 2) (fun j ↦ ?_) i
    rw [Fin.cons_succ]
    exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp fun hj ↦ hnone ⟨j, hj⟩)
  rw [hcop] at htwo_dvd
  omega

/-- Frobenius number for a tuple headed by `2` (cons form): if all entries of `b : Fin m → ℕ` are
positive and `tupleGcd (Fin.cons 2 b) = 1`, then
`frobeniusNumber (Fin.cons 2 b) = (minOddEntry b : ℤ) - 2`. -/
theorem frobeniusNumber_two_cons {m : ℕ} {b : Fin m → ℕ}
    (hb : ∀ j, 0 < b j) (hcop : tupleGcd (Fin.cons 2 b) = 1) :
    frobeniusNumber (Fin.cons 2 b) = (minOddEntry b : ℤ) - 2 := by
  have hex_odd : ∃ j, Odd (b j) := exists_odd_of_tupleGcd_two_cons hcop
  obtain ⟨j₀, hj₀_eq, hc_odd⟩ := minOddEntry_mem hex_odd
  set c : ℕ := minOddEntry b
  let a : Fin (m + 1) → ℕ := Fin.cons 2 b
  have hall_pos : ∀ i : Fin (m + 1), 0 < a i := by
    intro i
    cases i using Fin.cases with
    | zero => simp [a]
    | succ j => simp [a, hb j]
  have hcop_2c : Nat.Coprime 2 c := by
    rw [Nat.coprime_comm]
    exact hc_odd.coprime_two_right
  rw [frobeniusNumber_eq_iff hcop]
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge ((c : ℤ) - 2) 0 with hneg | hnonneg
    · exact not_isSolvable_of_neg hneg
    · rw [isSolvable_iff]
      rintro ⟨x, hx⟩
      have hc2 : 2 ≤ c := by omega
      have hx_nat : ∑ i : Fin (m + 1), a i * x i = c - 2 := by
        have hcast : ((c - 2 : ℕ) : ℤ) = (c : ℤ) - 2 := by zify [hc2]
        exact_mod_cast hx.trans hcast.symm
      have heven_term : ∀ i : Fin (m + 1), Even (a i * x i) := by
        intro i
        cases i using Fin.cases with
        | zero => exact even_two.mul_right _
        | succ j =>
          by_cases hj : Odd (b j)
          · have hle_c : c ≤ b j := minOddEntry_le hj
            have hterm_le : a j.succ * x j.succ ≤ c - 2 := by
              rw [← hx_nat]
              exact Finset.single_le_sum (f := fun i ↦ a i * x i)
                (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j.succ)
            have hx_zero : x j.succ = 0 := by
              by_contra hne
              have hx_pos : 0 < x j.succ := Nat.pos_of_ne_zero hne
              have hmul_ge : b j ≤ b j * x j.succ := Nat.le_mul_of_pos_right _ hx_pos
              simp only [a, Fin.cons_succ] at hterm_le
              omega
            simp [hx_zero]
          · exact (Nat.not_odd_iff_even.mp hj).mul_right _
      have heven_sum : Even (c - 2) := by
        rw [← hx_nat]
        exact even_iff_two_dvd.mpr (Finset.dvd_sum fun i _ ↦ even_iff_two_dvd.mp (heven_term i))
      have hodd_sub : Odd (c - 2) := by
        rcases hc_odd with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by omega
        refine ⟨t - 1, ?_⟩
        omega
      exact (Nat.not_odd_iff_even.mpr heven_sum) hodd_sub
  · intro n hn
    have hcop_idx : Nat.Coprime (a 0) (a j₀.succ) := by
      simpa [a, hj₀_eq] using hcop_2c
    refine isSolvable_of_exists_coprime_pair hall_pos hcop_idx ?_
    simp only [a, Fin.cons_zero, Fin.cons_succ, hj₀_eq]
    push_cast
    linarith

/-- Frobenius number for a tuple headed by `2` (indexed `Fin n` form): for `2 ≤ n`, positive
`a : Fin n → ℕ` with `a ⟨0, _⟩ = 2` and `tupleGcd a = 1`, `frobeniusNumber a` equals `minOddEntry`
of the tail minus `2`. -/
theorem frobeniusNumber_two_head {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha0 : a ⟨0, by omega⟩ = 2) (ha : ∀ i, 0 < a i) (hcop : tupleGcd a = 1) :
    frobeniusNumber a =
      (minOddEntry (fun j : Fin (n - 1) ↦ a ⟨j.1 + 1, by omega⟩) : ℤ) - 2 := by
  let b : Fin (n - 1) → ℕ := fun j ↦ a ⟨j.1 + 1, by omega⟩
  have hrange : Set.range a = Set.range (Fin.cons 2 b) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i.1 0 with h0 | hne
      · refine ⟨0, ?_⟩
        have hi : i = ⟨0, by omega⟩ := Fin.ext h0
        simp [hi, ha0]
      · refine ⟨Fin.succ ⟨i.1 - 1, by omega⟩, ?_⟩
        simp only [Fin.cons_succ, b]
        congr 1
        ext
        dsimp
        omega
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j ↦ ⟨⟨j.1 + 1, by omega⟩, rfl⟩) i
      exact ⟨⟨0, by omega⟩, ha0⟩
  have hcop' : tupleGcd (Fin.cons 2 b) = 1 :=
    tupleGcd_eq_one_of_range_subset hcop hrange.le
  rw [frobeniusNumber_eq_of_range_eq hrange]
  exact frobeniusNumber_two_cons (fun j ↦ ha _) hcop'

/-! ### 2. Johnson–Brauer–Shockley scaling and scaled-prefix formulas -/

/-- **Johnson–Brauer–Shockley scaling identity**: for `k ≥ 1`, `a : Fin m → ℕ`, and positive `a_n`
with `tupleGcd (Fin.snoc (fun i ↦ k * a i) a_n) = 1`,
`frobeniusNumber (Fin.snoc (fun i ↦ k * a i) a_n)` equals
`k * frobeniusNumber (Fin.snoc a a_n) + a_n * (k - 1)`. -/
theorem frobeniusNumber_snoc_mul {m k : ℕ} (hk : 1 ≤ k) {a : Fin m → ℕ}
    {a_n : ℕ} (han : 0 < a_n)
    (hcop : tupleGcd (Fin.snoc (fun i ↦ k * a i) a_n) = 1) :
    frobeniusNumber (Fin.snoc (fun i ↦ k * a i) a_n) =
      (k : ℤ) * frobeniusNumber (Fin.snoc a a_n) + (a_n : ℤ) * ((k : ℤ) - 1) := by
  have hcop' : tupleGcd (Fin.snoc a a_n) = 1 := by
    have hdvd : tupleGcd (Fin.snoc a a_n) ∣ tupleGcd (Fin.snoc (fun i ↦ k * a i) a_n) := by
      rw [dvd_tupleGcd_iff]
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa using tupleGcd_dvd (Fin.snoc a a_n) (Fin.last m)
      · rw [Fin.snoc_castSucc]
        exact dvd_mul_of_dvd_right (by simpa using tupleGcd_dvd (Fin.snoc a a_n) i.castSucc) k
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcop_k : Nat.Coprime k a_n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd k a_n ∣ tupleGcd (Fin.snoc (fun i ↦ k * a i) a_n) := by
      rw [dvd_tupleGcd_iff]
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · rw [Fin.snoc_last]
        exact Nat.gcd_dvd_right k a_n
      · rw [Fin.snoc_castSucc]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left k a_n) (a i)
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd
  set G : ℤ := frobeniusNumber (Fin.snoc a a_n)
  rw [frobeniusNumber_eq_iff hcop]
  refine ⟨?_, ?_⟩
  · rw [isSolvable_iff]
    rintro ⟨x, hx⟩
    rw [Fin.sum_univ_castSucc] at hx
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx
    set S : ℤ := ∑ i : Fin m, (a i : ℤ) * (x i.castSucc : ℤ)
    set y : ℕ := x (Fin.last m)
    have hx' : (k : ℤ) * S + (a_n : ℤ) * (y : ℤ) =
        (k : ℤ) * G + (a_n : ℤ) * ((k : ℤ) - 1) := by
      have hmul : ∑ i : Fin m, ((k * a i : ℕ) : ℤ) * (x i.castSucc : ℤ) = (k : ℤ) * S := by
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      linarith [hx, hmul]
    have hdvd_prod : (k : ℤ) ∣ (a_n : ℤ) * ((y : ℤ) - ((k : ℤ) - 1)) :=
      ⟨G - S, by linarith⟩
    have hiscop : IsCoprime (k : ℤ) (a_n : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_k.gcd_eq_one)
    obtain ⟨y', hy'⟩ := hiscop.dvd_of_dvd_mul_left hdvd_prod
    have hy'_nonneg : 0 ≤ y' := by
      have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith
    lift y' to ℕ using hy'_nonneg
    have hS_eq : S + (a_n : ℤ) * (y' : ℤ) = G := by
      have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith
    have hsolv : IsSolvable (Fin.snoc a a_n) G := by
      rw [isSolvable_iff]
      refine ⟨Fin.snoc (fun i ↦ x i.castSucc) y', ?_⟩
      rw [Fin.sum_univ_castSucc]
      simpa [S] using hS_eq
    exact not_isSolvable_frobeniusNumber hcop' hsolv
  · intro z hz
    have hbez : (1 : ℤ) = (k : ℤ) * Int.gcdA k a_n + (a_n : ℤ) * Int.gcdB k a_n := by
      have h := Int.gcd_eq_gcd_ab k a_n
      have hg : Int.gcd k a_n = 1 := by simpa [Int.gcd] using hcop_k.gcd_eq_one
      rw [hg] at h
      exact_mod_cast h
    set v : ℤ := Int.gcdB k a_n
    have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
    have hr_nonneg : 0 ≤ (v * z) % (k : ℤ) := Int.emod_nonneg _ hk_pos.ne'
    have hr_lt : (v * z) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hk_pos
    let r : ℕ := ((v * z) % (k : ℤ)).toNat
    have hr_cast : (r : ℤ) = (v * z) % (k : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hr_lt_nat : (r : ℤ) < k := hr_cast ▸ hr_lt
    have hdvd_vr : (k : ℤ) ∣ v * z - (r : ℤ) := by
      rw [hr_cast]
      exact ⟨(v * z) / (k : ℤ), by linarith [Int.mul_ediv_add_emod (v * z) (k : ℤ)]⟩
    have hdvd_z : (k : ℤ) ∣ z - (a_n : ℤ) * (r : ℤ) := by
      obtain ⟨t, ht⟩ := hdvd_vr
      refine ⟨Int.gcdA k a_n * z + (a_n : ℤ) * t, ?_⟩
      calc
        z - (a_n : ℤ) * (r : ℤ)
            = ((k : ℤ) * Int.gcdA k a_n + (a_n : ℤ) * v) * z - (a_n : ℤ) * (r : ℤ) := by
                rw [← hbez, one_mul]
        _ = (k : ℤ) * (Int.gcdA k a_n * z) + (a_n : ℤ) * (v * z - (r : ℤ)) := by ring
        _ = (k : ℤ) * (Int.gcdA k a_n * z + (a_n : ℤ) * t) := by rw [ht]; ring
    obtain ⟨q, hq⟩ := hdvd_z
    have hq_gt : G < q := by
      have han_pos : (0 : ℤ) < a_n := by exact_mod_cast han
      nlinarith
    obtain ⟨x, hx⟩ := isSolvable_of_frobeniusNumber_lt hcop' hq_gt
    rw [mem_solutionSet_iff, Fin.sum_univ_castSucc] at hx
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hx
    rw [isSolvable_iff]
    refine ⟨Fin.snoc (fun i ↦ x i.castSucc) (k * x (Fin.last m) + r), ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hmul : ∑ i : Fin m, ((k * a i : ℕ) : ℤ) * (x i.castSucc : ℤ) =
        (k : ℤ) * ∑ i : Fin m, (a i : ℤ) * (x i.castSucc : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hmul]
    push_cast
    nlinarith

/-- Scaled prefix with head `2 * k`: for `0 < k`, positive `a : Fin (m + 1) → ℕ`, and
`tupleGcd (Fin.snoc (Fin.cons (2 * k) (fun i ↦ a i.castSucc * k)) (a (Fin.last m))) = 1`,
the Frobenius number equals `k * (minOddEntry a - 2) + a (Fin.last m) * (k - 1)`. -/
theorem frobeniusNumber_two_mul_prefix {m k : ℕ} (hk : 0 < k)
    {a : Fin (m + 1) → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd (Fin.snoc (Fin.cons (2 * k) (fun i : Fin m ↦ a i.castSucc * k))
      (a (Fin.last m))) = 1) :
    frobeniusNumber (Fin.snoc (Fin.cons (2 * k) (fun i : Fin m ↦ a i.castSucc * k))
      (a (Fin.last m))) =
      (k : ℤ) * ((minOddEntry a : ℤ) - 2) + (a (Fin.last m) : ℤ) * ((k : ℤ) - 1) := by
  let b_pre : Fin (m + 1) → ℕ := Fin.cons 2 (fun i : Fin m ↦ a i.castSucc)
  have hfun_eq :
      (Fin.snoc (Fin.cons (2 * k) (fun i : Fin m ↦ a i.castSucc * k)) (a (Fin.last m)) :
        Fin (m + 2) → ℕ) =
      Fin.snoc (fun j : Fin (m + 1) ↦ k * b_pre j) (a (Fin.last m)) := by
    congr 1
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [b_pre, Nat.mul_comm]
    · simp [b_pre, Nat.mul_comm]
  rw [hfun_eq] at hcop ⊢
  rw [frobeniusNumber_snoc_mul hk (ha (Fin.last m)) hcop]
  have hrange : Set.range (Fin.snoc b_pre (a (Fin.last m))) = Set.range (Fin.cons 2 a) := by
    ext x
    constructor
    · rintro ⟨idx, rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · rw [Fin.snoc_last]
        exact ⟨(Fin.last m).succ, rfl⟩
      · rw [Fin.snoc_castSucc]
        refine Fin.cases ⟨0, rfl⟩ (fun i ↦ ⟨i.castSucc.succ, rfl⟩) j
    · rintro ⟨idx, rfl⟩
      refine Fin.cases ?_ (fun i ↦ ?_) idx
      · exact ⟨(0 : Fin (m + 1)).castSucc, rfl⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact ⟨Fin.last (m + 1), Fin.snoc_last _ _⟩
        · refine ⟨j.succ.castSucc, ?_⟩
          rw [Fin.snoc_castSucc]
          simp [b_pre]
  have hcop_snoc : tupleGcd (Fin.snoc b_pre (a (Fin.last m))) = 1 := by
    have hdvd : tupleGcd (Fin.snoc b_pre (a (Fin.last m))) ∣
        tupleGcd (Fin.snoc (fun j : Fin (m + 1) ↦ k * b_pre j) (a (Fin.last m))) := by
      rw [dvd_tupleGcd_iff]
      refine Fin.lastCases ?_ (fun j ↦ ?_)
      · simpa using tupleGcd_dvd (Fin.snoc b_pre (a (Fin.last m))) (Fin.last (m + 1))
      · rw [Fin.snoc_castSucc]
        exact dvd_mul_of_dvd_right
          (by simpa using tupleGcd_dvd (Fin.snoc b_pre (a (Fin.last m))) j.castSucc) k
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcop_cons : tupleGcd (Fin.cons 2 a) = 1 :=
    tupleGcd_eq_one_of_range_subset hcop_snoc hrange.le
  rw [frobeniusNumber_eq_of_range_eq hrange, frobeniusNumber_two_cons ha hcop_cons]

/-- Unconditional three-variable scaled formula: for positive `k, a, b` with
`tupleGcd ![2 * k, a * k, b] = 1`, `frobeniusNumber ![2 * k, a * k, b] = k * (c - 2) + b * (k - 1)`
where `c = b` if `a` is even, `c = a` if `a` is odd and `b` is even, and `c = min a b` otherwise.
-/
theorem frobeniusNumber_two_mul_three {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hcop : tupleGcd ![2 * k, a * k, b] = 1) :
    frobeniusNumber ![2 * k, a * k, b] =
      (k : ℤ) * (((if Even a then b else if Even b then a else min a b : ℕ) : ℤ) - 2) +
        (b : ℤ) * ((k : ℤ) - 1) := by
  have htuple :
      Fin.snoc (Fin.cons (2 * k) (fun i : Fin 1 ↦ ![a, b] i.castSucc * k)) (![a, b] (Fin.last 1)) =
        ![2 * k, a * k, b] := by
    ext i
    fin_cases i <;> rfl
  have hpos : ∀ i : Fin 2, 0 < ![a, b] i := by
    intro i
    fin_cases i <;> assumption
  have hprop := frobeniusNumber_two_mul_prefix (m := 1) hk hpos (htuple.symm ▸ hcop)
  rw [htuple] at hprop
  have hlast : (![a, b] (Fin.last 1)) = b := rfl
  rw [hlast] at hprop
  have hmin : minOddEntry ![a, b] = if Even a then b else if Even b then a else min a b := by
    have hcop_cons : tupleGcd (Fin.cons 2 ![a, b]) = 1 := by
      have hdvd : tupleGcd (Fin.cons 2 ![a, b]) ∣ tupleGcd ![2 * k, a * k, b] := by
        rw [dvd_tupleGcd_iff]
        intro i
        fin_cases i
        · exact dvd_mul_of_dvd_left (tupleGcd_dvd (Fin.cons 2 ![a, b]) 0) k
        · exact dvd_mul_of_dvd_left (tupleGcd_dvd (Fin.cons 2 ![a, b]) 1) k
        · exact tupleGcd_dvd (Fin.cons 2 ![a, b]) 2
      rw [hcop] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hex_odd := exists_odd_of_tupleGcd_two_cons hcop_cons
    by_cases ha_ev : Even a
    · have hb_odd : Odd b := by
        rcases hex_odd with ⟨j, hj⟩
        fin_cases j
        · exact absurd hj (Nat.not_odd_iff_even.mpr ha_ev)
        · exact hj
      simp only [ha_ev, ↓reduceIte]
      apply le_antisymm
      · exact minOddEntry_le (j := 1) hb_odd
      · obtain ⟨j, hj_eq, hj_odd⟩ := minOddEntry_mem hex_odd
        fin_cases j
        · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hj_eq
          rw [← hj_eq] at hj_odd
          exact absurd hj_odd (Nat.not_odd_iff_even.mpr ha_ev)
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hj_eq
          exact hj_eq.le
    · have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_ev
      simp only [ha_ev, ↓reduceIte]
      by_cases hb_ev : Even b
      · simp only [hb_ev, ↓reduceIte]
        apply le_antisymm
        · exact minOddEntry_le (j := 0) ha_odd
        · obtain ⟨j, hj_eq, hj_odd⟩ := minOddEntry_mem hex_odd
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hj_eq
            exact hj_eq.le
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hj_eq
            rw [← hj_eq] at hj_odd
            exact absurd hj_odd (Nat.not_odd_iff_even.mpr hb_ev)
      · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb_ev
        simp only [hb_ev, ↓reduceIte]
        apply le_antisymm
        · exact le_min (minOddEntry_le (j := 0) ha_odd) (minOddEntry_le (j := 1) hb_odd)
        · obtain ⟨j, hj_eq, _⟩ := minOddEntry_mem hex_odd
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hj_eq
            rw [← hj_eq]; exact min_le_left a b
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hj_eq
            rw [← hj_eq]; exact min_le_right a b
  simpa [hmin] using hprop

/-- Three-variable scaled formula under `Odd b`: when `b` is odd,
`frobeniusNumber ![2 * k, a * k, b] = k * (c - 2) + b * (k - 1)` with
`c = if Even a then b else min a b`. -/
theorem frobeniusNumber_two_mul_three_of_odd {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hcop : tupleGcd ![2 * k, a * k, b] = 1) (hb_odd : Odd b) :
    frobeniusNumber ![2 * k, a * k, b] =
      (k : ℤ) * (((if Even a then b else min a b : ℕ) : ℤ) - 2) +
        (b : ℤ) * ((k : ℤ) - 1) := by
  have hb_not_even : ¬ Even b := Nat.not_even_iff_odd.mpr hb_odd
  simpa [hb_not_even] using frobeniusNumber_two_mul_three hk ha hb hcop

/-- Three-variable scaled formula when `Even k`: even `k` forces `Odd b` from
`tupleGcd ![2 * k, a * k, b] = 1`, so `c = if Even a then b else min a b`. -/
theorem frobeniusNumber_two_mul_three_of_even_k {k a b : ℕ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (hcop : tupleGcd ![2 * k, a * k, b] = 1) (hk_ev : Even k) :
    frobeniusNumber ![2 * k, a * k, b] =
      (k : ℤ) * (((if Even a then b else min a b : ℕ) : ℤ) - 2) +
        (b : ℤ) * ((k : ℤ) - 1) := by
  have hb_odd : Odd b := by
    by_contra hb_not_odd
    have hb_ev : Even b := Nat.not_odd_iff_even.mp hb_not_odd
    have h2 : 2 ∣ tupleGcd ![2 * k, a * k, b] := by
      rw [dvd_tupleGcd_iff]
      intro i
      fin_cases i
      · exact dvd_mul_right 2 k
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hk_ev) a
      · exact even_iff_two_dvd.mp hb_ev
    rw [hcop] at h2
    omega
  exact frobeniusNumber_two_mul_three_of_odd hk ha hb hcop hb_odd

/-! ### 3. Explicit numerical evaluations from the scaling law -/

/-- Explicit four-variable evaluation `frobeniusNumber ![40, 80, 100, 101] = 1979`. -/
theorem frobeniusNumber_example_2_12_a : frobeniusNumber ![40, 80, 100, 101] = 1979 := by
  have htuple :
      Fin.snoc (Fin.cons (2 * 20) (fun i : Fin 2 ↦ ![4, 5, 101] i.castSucc * 20))
        (![4, 5, 101] (Fin.last 2)) = ![40, 80, 100, 101] := by
    ext i
    fin_cases i <;> rfl
  have hcop : tupleGcd ![40, 80, 100, 101] = 1 := by
    apply Nat.dvd_one.mp
    have h2 := tupleGcd_dvd ![40, 80, 100, 101] 2
    have h3 := tupleGcd_dvd ![40, 80, 100, 101] 3
    exact (Nat.dvd_add_iff_right h2).mpr h3
  have hprop := frobeniusNumber_two_mul_prefix (m := 2) (k := 20) (a := ![4, 5, 101])
    (by decide)
    (fun i ↦ by fin_cases i <;> decide)
    (htuple.symm ▸ hcop)
  rw [htuple] at hprop
  have hmin : minOddEntry ![4, 5, 101] = 5 := by
    apply le_antisymm
    · exact minOddEntry_le (j := 1) (by decide)
    · obtain ⟨j, hj_eq, hj_odd⟩ := minOddEntry_mem (b := ![4, 5, 101]) ⟨1, by decide⟩
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hj_eq
        rw [← hj_eq] at hj_odd
        exact absurd hj_odd (by decide)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hj_eq
        exact hj_eq.le
      · simp only [Fin.reduceFinMk, Matrix.cons_val] at hj_eq
        rw [← hj_eq]; decide
  rw [hmin] at hprop
  simpa using hprop

/-- Explicit three-variable evaluation `frobeniusNumber ![22, 110, 115] = 2393`. -/
theorem frobeniusNumber_example_2_12_b : frobeniusNumber ![22, 110, 115] = 2393 := by
  have htuple : ![2 * 11, 10 * 11, 115] = ![22, 110, 115] := by
    ext i
    fin_cases i <;> rfl
  have hcop : tupleGcd ![2 * 11, 10 * 11, 115] = 1 := by
    rw [htuple]
    apply Nat.dvd_one.mp
    have h0 := tupleGcd_dvd ![22, 110, 115] 0
    have h2 := tupleGcd_dvd ![22, 110, 115] 2
    have h5 : tupleGcd ![22, 110, 115] ∣ 5 :=
      Nat.dvd_sub h2 (dvd_mul_of_dvd_left h0 5)
    have h2' : tupleGcd ![22, 110, 115] ∣ 2 :=
      Nat.dvd_sub h0 (dvd_mul_of_dvd_right h5 4)
    exact Nat.dvd_sub h5 (dvd_mul_of_dvd_right h2' 2)
  have h := frobeniusNumber_two_mul_three_of_odd (k := 11) (a := 10) (b := 115)
    (by decide) (by decide) (by decide) hcop (by decide)
  rw [htuple] at h
  have h10 : Even 10 := by decide
  simp only [h10, ↓reduceIte] at h
  norm_num at h
  exact h

/-! ### 4. Interval-coverage Frobenius formulas -/

/-- Auxiliary lemma: if every coefficient `a i` satisfies `b < a i` and `0 < b`, then `b` is not
solvable. -/
private theorem not_isSolvable_of_pos_of_lt_forall {n : ℕ} {a : Fin n → ℕ} {b : ℕ}
    (hb_pos : 0 < b) (hba : ∀ i, b < a i) :
    ¬ IsSolvable a (b : ℤ) := by
  rw [isSolvable_natCast_iff_exists_nat]
  rintro ⟨x, hx⟩
  by_cases hzero : ∀ i, x i = 0
  · have hsum0 : ∑ i, a i * x i = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hzero i]
    omega
  · push Not at hzero
    rcases hzero with ⟨i, hxi⟩
    have hxi_pos : 0 < x i := Nat.pos_of_ne_zero hxi
    have hle : a i ≤ ∑ j, a j * x j :=
      (Nat.le_mul_of_pos_right (a i) hxi_pos).trans
        (Finset.single_le_sum (f := fun j ↦ a j * x j) (fun j _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    have hlt := hba i
    omega

/-- Consecutive-pair Frobenius number: for `0 < a`, `frobeniusNumber ![a, a + 1] = a^2 - a - 1`. -/
theorem frobeniusNumber_pair_succ {a : ℕ} (ha : 0 < a) :
    frobeniusNumber ![a, a + 1] = (a : ℤ) ^ 2 - a - 1 := by
  have hcop : Nat.Coprime a (a + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  rw [frobeniusNumber_pair ha (Nat.succ_pos a) hcop]
  push_cast
  ring

/-- For `a ≥ 3`, the consecutive interval `{a, a + 1, ..., g(a, a + 1)}` (of length `a^2 - 2 * a`,
ending at `a^2 - a - 1 = frobeniusNumber ![a, a + 1]`) has Frobenius number `a - 1`. -/
theorem frobeniusNumber_Icc_pair {a : ℕ} (ha : 3 ≤ a) :
    frobeniusNumber (fun i : Fin (a ^ 2 - 2 * a) ↦ a + i.1) = (a : ℤ) - 1 := by
  let t : Fin (a ^ 2 - 2 * a) → ℕ := fun i ↦ a + i.1
  have hlen : 2 ≤ a ^ 2 - 2 * a := by
    have hsq : 2 * a + 2 ≤ a ^ 2 := by nlinarith
    omega
  have ht_pos : ∀ i, 0 < t i := fun i ↦ by dsimp [t]; omega
  have hcop01 : Nat.Coprime (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
    change Nat.Coprime (a + 0) (a + 1)
    rw [add_zero]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  have hcop : tupleGcd t = 1 := by
    apply Nat.dvd_one.mp
    rw [← hcop01.gcd_eq_one]
    exact Nat.dvd_gcd (tupleGcd_dvd t ⟨0, by omega⟩) (tupleGcd_dvd t ⟨1, by omega⟩)
  rw [frobeniusNumber_eq_iff hcop]
  refine ⟨?_, ?_⟩
  · have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by zify [show 1 ≤ a by omega]
    rw [← hcast]
    exact not_isSolvable_of_pos_of_lt_forall (by omega) fun i ↦ by dsimp [t]; omega
  · intro b hb
    have hb_ge : (a : ℤ) ≤ b := by omega
    have hb_nonneg : 0 ≤ b := by omega
    lift b to ℕ using hb_nonneg
    have hba : a ≤ b := by exact_mod_cast hb_ge
    by_cases hle : b ≤ a ^ 2 - a - 1
    · have hsub_lt : b - a < a ^ 2 - 2 * a := by
        have hsq : 2 * a ≤ a ^ 2 := by nlinarith
        omega
      have hmem : b ∈ Set.range t := ⟨⟨b - a, hsub_lt⟩, by dsimp [t]; omega⟩
      exact isSolvable_of_mem_range_set hmem
    · have hgt : (t ⟨0, by omega⟩ : ℤ) * t ⟨1, by omega⟩ -
          (t ⟨0, by omega⟩ + t ⟨1, by omega⟩) < (b : ℤ) := by
        have hlt_nat : a ^ 2 - a - 1 < b := Nat.lt_of_not_ge hle
        have hlt_int : (a ^ 2 - a - 1 : ℤ) < b := by
          have h1 : a ≤ a ^ 2 := by nlinarith
          have h2 : 1 ≤ a ^ 2 - a := by
            have hsq : a + 1 ≤ a ^ 2 := by nlinarith
            omega
          have hcast : ((a ^ 2 - a - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 - a - 1 := by
            rw [Nat.cast_sub h2, Nat.cast_sub h1]
            push_cast
            ring
          linarith [show ((a ^ 2 - a - 1 : ℕ) : ℤ) < (b : ℤ) from by exact_mod_cast hlt_nat]
        dsimp [t]
        linarith
      exact isSolvable_of_exists_coprime_pair ht_pos hcop01 hgt

/-- Adjoining any coefficients `c j ≥ a` to the consecutive interval `{a, a + 1, ..., g(a, a + 1)}`
for `a ≥ 3` leaves the Frobenius number equal to `a - 1`. -/
theorem frobeniusNumber_Icc_pair_append {a : ℕ} (ha : 3 ≤ a) {k : ℕ} (c : Fin k → ℕ)
    (hc : ∀ j, a ≤ c j) :
    frobeniusNumber (Fin.append (fun i : Fin (a ^ 2 - 2 * a) ↦ a + i.1) c) = (a : ℤ) - 1 := by
  let t : Fin (a ^ 2 - 2 * a) → ℕ := fun i ↦ a + i.1
  have hlen : 2 ≤ a ^ 2 - 2 * a := by
    have hsq : 2 * a + 2 ≤ a ^ 2 := by nlinarith
    omega
  have hcop_t : tupleGcd t = 1 := by
    apply Nat.dvd_one.mp
    have hcop01 : Nat.Coprime (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
      change Nat.Coprime (a + 0) (a + 1)
      rw [add_zero]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
    rw [← hcop01.gcd_eq_one]
    exact Nat.dvd_gcd (tupleGcd_dvd t ⟨0, by omega⟩) (tupleGcd_dvd t ⟨1, by omega⟩)
  have hsub : Set.range t ⊆ Set.range (Fin.append t c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd k i, Fin.append_left t c i⟩
  have hcop_all : tupleGcd (Fin.append t c) = 1 :=
    tupleGcd_eq_one_of_range_subset hcop_t hsub
  rw [frobeniusNumber_eq_iff hcop_all]
  refine ⟨?_, ?_⟩
  · have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by zify [show 1 ≤ a by omega]
    rw [← hcast]
    refine not_isSolvable_of_pos_of_lt_forall (by omega) ?_
    intro idx
    refine Fin.addCases (fun i ↦ by rw [Fin.append_left]; dsimp [t]; omega)
      (fun j ↦ by rw [Fin.append_right]; have := hc j; omega) idx
  · intro b hb
    have hsolv_t : IsSolvable t b := by
      apply isSolvable_of_frobeniusNumber_lt hcop_t
      rwa [frobeniusNumber_Icc_pair ha]
    exact hsolv_t.mono_range hsub

/-- Interval-coverage Frobenius formula (lower-bound form): if `1 ≤ n`, `3 ≤ a 0`, every
`a i ≥ a 0`, and every integer in `{a 0, ..., (a 0)^2 - a 0 - 1}` occurs in `Set.range a`, then
`frobeniusNumber a = (a 0 : ℤ) - 1`. -/
theorem frobeniusNumber_eq_first_sub_one_of_interval_subset {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (h3 : 3 ≤ a ⟨0, by omega⟩) (hge : ∀ i, a ⟨0, by omega⟩ ≤ a i)
    (hcov : ∀ m, a ⟨0, by omega⟩ ≤ m → m ≤ a ⟨0, by omega⟩ ^ 2 - a ⟨0, by omega⟩ - 1 →
      m ∈ Set.range a) :
    frobeniusNumber a = (a ⟨0, by omega⟩ : ℤ) - 1 := by
  let a₀ : ℕ := a ⟨0, by omega⟩
  let t : Fin (a₀ ^ 2 - 2 * a₀) → ℕ := fun i ↦ a₀ + i.1
  have hlen : 2 ≤ a₀ ^ 2 - 2 * a₀ := by
    have hsq : 2 * a₀ + 2 ≤ a₀ ^ 2 := by nlinarith
    omega
  have hcop_t : tupleGcd t = 1 := by
    apply Nat.dvd_one.mp
    have hcop01 : Nat.Coprime (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
      change Nat.Coprime (a₀ + 0) (a₀ + 1)
      rw [add_zero]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a₀)
    rw [← hcop01.gcd_eq_one]
    exact Nat.dvd_gcd (tupleGcd_dvd t ⟨0, by omega⟩) (tupleGcd_dvd t ⟨1, by omega⟩)
  have hsub : Set.range t ⊆ Set.range a := by
    rintro _ ⟨i, rfl⟩
    apply hcov (a₀ + i.1) (Nat.le_add_right _ _)
    change a₀ + i.1 ≤ a₀ ^ 2 - a₀ - 1
    have hsq : 2 * a₀ ≤ a₀ ^ 2 := by nlinarith
    have hi : i.1 < a₀ ^ 2 - 2 * a₀ := i.2
    omega
  have hcop_a : tupleGcd a = 1 :=
    tupleGcd_eq_one_of_range_subset hcop_t hsub
  rw [frobeniusNumber_eq_iff hcop_a]
  refine ⟨?_, ?_⟩
  · have hcast : ((a₀ - 1 : ℕ) : ℤ) = (a₀ : ℤ) - 1 := by zify [show 1 ≤ a₀ by omega]
    rw [← hcast]
    exact not_isSolvable_of_pos_of_lt_forall (by omega) fun i ↦ by have := hge i; omega
  · intro b hb
    have hsolv_t : IsSolvable t b := by
      apply isSolvable_of_frobeniusNumber_lt hcop_t
      rwa [frobeniusNumber_Icc_pair h3]
    exact hsolv_t.mono_range hsub

/-- Interval-coverage Frobenius formula (monotone sequence form): when `a : Fin n → ℕ` is monotone
with `1 ≤ n`, `3 ≤ a 0`, and covers `{a 0, ..., (a 0)^2 - a 0 - 1}`,
`frobeniusNumber a = (a 0 : ℤ) - 1`. -/
theorem frobeniusNumber_eq_first_sub_one_of_monotone {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (h3 : 3 ≤ a ⟨0, by omega⟩) (hmono : Monotone a)
    (hcov : ∀ m, a ⟨0, by omega⟩ ≤ m → m ≤ a ⟨0, by omega⟩ ^ 2 - a ⟨0, by omega⟩ - 1 →
      m ∈ Set.range a) :
    frobeniusNumber a = (a ⟨0, by omega⟩ : ℤ) - 1 :=
  frobeniusNumber_eq_first_sub_one_of_interval_subset hn h3
    (fun i ↦ hmono (show (⟨0, by omega⟩ : Fin n) ≤ i from Nat.zero_le i.1)) hcov

/-- Explicit evaluation `frobeniusNumber ![4, 5, 6, 6, 7, 8, 9, 10, 11, 12] = 3`. -/
theorem frobeniusNumber_example_2_16 :
    frobeniusNumber ![4, 5, 6, 6, 7, 8, 9, 10, 11, 12] = 3 := by
  let a : Fin 10 → ℕ := ![4, 5, 6, 6, 7, 8, 9, 10, 11, 12]
  have hge : ∀ i : Fin 10, a ⟨0, by omega⟩ ≤ a i := by
    intro i; fin_cases i <;> decide
  have hcov : ∀ m, a ⟨0, by omega⟩ ≤ m → m ≤ a ⟨0, by omega⟩ ^ 2 - a ⟨0, by omega⟩ - 1 →
      m ∈ Set.range a := by
    intro m hm1 hm2
    change 4 ≤ m at hm1
    change m ≤ 11 at hm2
    have hcases :
        m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  simpa [a] using frobeniusNumber_eq_first_sub_one_of_interval_subset
    (by decide) (by decide) hge hcov

/-- Long consecutive-block Frobenius formula: for `3 ≤ a` and `a^2 - 2 * a - 1 ≤ n`,
`frobeniusNumber (fun i : Fin (n + 1) ↦ a + i.1) = (a : ℤ) - 1`. -/
theorem frobeniusNumber_range_ge {a n : ℕ} (ha : 3 ≤ a) (hn : a ^ 2 - 2 * a - 1 ≤ n) :
    frobeniusNumber (fun i : Fin (n + 1) ↦ a + i.1) = (a : ℤ) - 1 := by
  have hmono : Monotone (fun i : Fin (n + 1) ↦ a + i.1) := fun _ _ hij ↦ Nat.add_le_add_left hij a
  have hcov : ∀ m, a + 0 ≤ m → m ≤ (a + 0) ^ 2 - (a + 0) - 1 →
      m ∈ Set.range (fun i : Fin (n + 1) ↦ a + i.1) := by
    intro m hm1 hm2
    simp only [add_zero] at hm1 hm2
    have hsq : 2 * a + 1 ≤ a ^ 2 := by nlinarith
    have hsub_lt : m - a < n + 1 := by omega
    exact ⟨⟨m - a, hsub_lt⟩, by dsimp; omega⟩
  simpa using frobeniusNumber_eq_first_sub_one_of_monotone (Nat.succ_pos n)
    (by simpa using ha) hmono hcov

/-! ### 5. Selmer's arithmetic-progression formula -/

/-- **Selmer's formula** for generalized arithmetic progressions: for `1 ≤ a`, `1 ≤ d`, `1 ≤ h`,
`1 ≤ n`, and `Nat.Coprime a d`,
`frobeniusNumber (Fin.cons a (fun i : Fin n ↦ h * a + (i.1 + 1) * d)) =
  h * a * ⌊(a - 2 : ℚ) / n⌋ + (h - 1) * a + d * (a - 1)`. -/
theorem frobeniusNumber_selmer_ap {a d h n : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hh : 1 ≤ h)
    (hn : 1 ≤ n) (hcop : Nat.Coprime a d) :
    frobeniusNumber (Fin.cons a (fun i : Fin n ↦ h * a + (i.1 + 1) * d)) =
      (h : ℤ) * a * ⌊((a : ℤ) - 2 : ℚ) / (n : ℚ)⌋ + ((h : ℤ) - 1) * a +
        (d : ℤ) * ((a : ℤ) - 1) := by
  let s : Fin (n + 1) → ℕ := Fin.cons a (fun i : Fin n ↦ h * a + (i.1 + 1) * d)
  have hs0 : s 0 = a := rfl
  have hs1 : s (Fin.succ ⟨0, by omega⟩) = h * a + d := by
    dsimp only [s]
    rw [Fin.cons_succ]
    simp
  have hcop_pair : Nat.Coprime (s 0) (s (Fin.succ ⟨0, by omega⟩)) := by
    rw [hs0, hs1, add_comm (h * a) d]
    exact (Nat.coprime_add_mul_right_right a d h).mpr hcop
  have hcop_s : tupleGcd s = 1 := by
    have hdvd : tupleGcd s ∣ Nat.gcd (s 0) (s (Fin.succ ⟨0, by omega⟩)) :=
      Nat.dvd_gcd (tupleGcd_dvd s 0) (tupleGcd_dvd s (Fin.succ ⟨0, by omega⟩))
    rw [hcop_pair.gcd_eq_one] at hdvd
    exact Nat.dvd_one.mp hdvd
  rcases eq_or_lt_of_le ha with rfl | ha2
  · have hrange_1 : 1 ∈ Set.range s := ⟨0, rfl⟩
    have hs_pos : ∀ i : Fin (n + 1), 0 < s i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [s]
      · intro j
        simp only [s, Fin.cons_succ]
        have : 0 < h * 1 := by omega
        omega
    have hfrob_neg1 : frobeniusNumber s = -1 :=
      (frobeniusNumber_eq_neg_one_iff hcop_s hs_pos).mpr hrange_1
    have hfloor : ⌊(((1 : ℕ) : ℤ) - 2 : ℚ) / (n : ℚ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
      have hn_ge1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
      constructor
      · rw [le_div_iff₀ hn_pos]
        push_cast
        linarith
      · rw [div_lt_iff₀ hn_pos]
        push_cast
        linarith
    rw [hfrob_neg1, hfloor]
    push_cast
    ring
  · set q : ℕ := (a - 2) / n
    have hfloor : ⌊((a : ℤ) - 2 : ℚ) / (n : ℚ)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
      have ha2' : 2 ≤ a := ha2
      have hcast_num : (((a : ℤ) - 2 : ℚ)) = ((a - 2 : ℕ) : ℚ) := by
        have hnat : ((a - 2 : ℕ) : ℤ) = (a : ℤ) - 2 := by zify [ha2']
        exact_mod_cast hnat.symm
      rw [hcast_num, le_div_iff₀ hn_pos, div_lt_iff₀ hn_pos]
      have hdiv_le : q * n ≤ a - 2 := Nat.div_mul_le_self (a - 2) n
      have hlt_div : a - 2 < (q + 1) * n := by
        simpa [q, Nat.succ_mul] using Nat.lt_div_mul_add (a := a - 2) (b := n) hn
      constructor
      · exact_mod_cast hdiv_le
      · exact_mod_cast hlt_div
    rw [hfloor]
    set G : ℤ := (h : ℤ) * a * (q : ℤ) + ((h : ℤ) - 1) * a + (d : ℤ) * ((a : ℤ) - 1)
    rw [frobeniusNumber_eq_iff hcop_s]
    refine ⟨?_, ?_⟩
    · rw [isSolvable_iff]
      rintro ⟨x, hx⟩
      rw [Fin.sum_univ_succ] at hx
      set x₀ : ℕ := x 0
      set y : Fin n → ℕ := fun i ↦ x i.succ
      set SX : ℕ := ∑ i : Fin n, y i
      set SJ : ℕ := ∑ i : Fin n, (i.1 + 1) * y i
      have hx_nat : a * x₀ + h * a * SX + d * SJ + a =
          h * a * (q + 1) + d * (a - 1) := by
        have hsum_y : ∑ i : Fin n, ((s i.succ : ℕ) : ℤ) * (y i : ℤ) =
            (h : ℤ) * a * SX + (d : ℤ) * SJ := by
          simp only [s, Fin.cons_succ, SX, SJ, Nat.cast_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast
          ring
        have hx' : (a : ℤ) * x₀ + (h : ℤ) * a * SX + (d : ℤ) * SJ = G := by
          have hx0 : (s 0 : ℤ) * (x 0 : ℤ) + ∑ i : Fin n, (s i.succ : ℤ) * (y i : ℤ) = G := hx
          rw [hs0, hsum_y] at hx0
          linarith
        have hG_add : G + a = (h : ℤ) * a * (q + 1) + (d : ℤ) * ((a - 1 : ℕ) : ℤ) := by
          have ha1 : 1 ≤ a := ha
          have hsub : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by zify [ha1]
          rw [hsub]
          dsimp [G]
          ring
        have h_int : (a : ℤ) * x₀ + (h : ℤ) * a * SX + (d : ℤ) * SJ + a =
            (h : ℤ) * a * (q + 1) + (d : ℤ) * ((a - 1 : ℕ) : ℤ) := by
          linarith
        exact_mod_cast h_int
      have hdvd_SJ : a ∣ d * (SJ + 1) := by
        refine ⟨h * (q + 1) + d - (x₀ + h * SX + 1), ?_⟩
        have hLHS : d * (SJ + 1) + a * (x₀ + h * SX + 1) =
            h * a * (q + 1) + d * a := by
          have ha1 : 1 ≤ a := ha
          zify [ha1] at hx_nat ⊢
          linarith
        have hsub_ge : x₀ + h * SX + 1 ≤ h * (q + 1) + d := by
          have ha_pos : 0 < a := by omega
          nlinarith
        zify [hsub_ge]
        nlinarith
      have ha_dvd : a ∣ SJ + 1 := hcop.dvd_of_dvd_mul_left hdvd_SJ
      have ha_le_SJ1 : a ≤ SJ + 1 := Nat.le_of_dvd (Nat.succ_pos SJ) ha_dvd
      have hSJ_le_nSX : SJ ≤ n * SX := by
        calc
          SJ = ∑ i : Fin n, (i.1 + 1) * y i := rfl
          _ ≤ ∑ i : Fin n, n * y i :=
              Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (y i) i.2
          _ = n * SX := by rw [← Finset.mul_sum]
      have hq_lt_SX : q < SX := by
        have hdiv_lt : (a - 2) / n < SX := by
          rw [Nat.div_lt_iff_lt_mul hn, mul_comm SX n]
          omega
        exact hdiv_lt
      have hSX_ge : q + 1 ≤ SX := hq_lt_SX
      have h1 : h * a * (q + 1) ≤ h * a * SX := Nat.mul_le_mul_left (h * a) hSX_ge
      have h2 : d * (a - 1) ≤ d * SJ := Nat.mul_le_mul_left d (by omega)
      have h3 : 1 ≤ x₀ + 1 := Nat.succ_pos x₀
      have h4 : a ≤ a * (x₀ + 1) := Nat.le_mul_of_pos_right a h3
      omega
    · intro z hz
      have hG_ge : (1 : ℤ) ≤ G := by
        have ha2_int : (2 : ℤ) ≤ a := by exact_mod_cast ha2
        have hh_int : (1 : ℤ) ≤ h := by exact_mod_cast hh
        have hd_int : (1 : ℤ) ≤ d := by exact_mod_cast hd
        have h1 : 0 ≤ (h : ℤ) * a * q := by positivity
        have h2 : 0 ≤ ((h : ℤ) - 1) * a := mul_nonneg (by linarith) (by linarith)
        have h3 : 1 ≤ (d : ℤ) * ((a : ℤ) - 1) := by nlinarith
        dsimp [G]
        linarith
      have hz_nonneg : 0 ≤ z := by omega
      lift z to ℕ using hz_nonneg
      have hbez : (1 : ℤ) = (a : ℤ) * Int.gcdA a d + (d : ℤ) * Int.gcdB a d := by
        have hg := Int.gcd_eq_gcd_ab a d
        have hgcd1 : Int.gcd a d = 1 := by simpa [Int.gcd] using hcop.gcd_eq_one
        rw [hgcd1] at hg
        exact_mod_cast hg
      set v : ℤ := Int.gcdB a d
      have ha_pos : (0 : ℤ) < a := by exact_mod_cast ha
      have ht_nonneg : 0 ≤ (v * z) % (a : ℤ) := Int.emod_nonneg _ ha_pos.ne'
      have ht_lt : (v * z) % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos _ ha_pos
      let t : ℕ := ((v * z) % (a : ℤ)).toNat
      have ht_cast : (t : ℤ) = (v * z) % (a : ℤ) := Int.toNat_of_nonneg ht_nonneg
      have ht_lt_nat : t < a := by exact_mod_cast ht_cast ▸ ht_lt
      have hdvd_z : (a : ℤ) ∣ (z : ℤ) - (d : ℤ) * (t : ℤ) := by
        have hdvd_vt : (a : ℤ) ∣ v * z - (t : ℤ) := by
          rw [ht_cast]
          exact ⟨(v * z) / (a : ℤ), by linarith [Int.mul_ediv_add_emod (v * z) (a : ℤ)]⟩
        obtain ⟨w, hw⟩ := hdvd_vt
        refine ⟨Int.gcdA a d * z + (d : ℤ) * w, ?_⟩
        calc
          (z : ℤ) - (d : ℤ) * (t : ℤ)
              = ((a : ℤ) * Int.gcdA a d + (d : ℤ) * v) * z - (d : ℤ) * (t : ℤ) := by
                  rw [← hbez, one_mul]
          _ = (a : ℤ) * (Int.gcdA a d * z) + (d : ℤ) * (v * z - (t : ℤ)) := by ring
          _ = (a : ℤ) * (Int.gcdA a d * z + (d : ℤ) * w) := by rw [hw]; ring
      rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0] at hdvd_z
        simp only [Nat.cast_zero, mul_zero, sub_zero] at hdvd_z
        have ha_dvd_z : a ∣ z := Int.natCast_dvd_natCast.mp hdvd_z
        obtain ⟨x₀, rfl⟩ := ha_dvd_z
        rw [isSolvable_iff]
        refine ⟨Fin.cons x₀ (fun _ ↦ 0), ?_⟩
        rw [Fin.sum_univ_succ]
        simp [s]
      · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
        let kt : ℕ := (t + n - 1) / n
        have hkt_le : kt ≤ q + 1 := by
          have ht_le : t ≤ a - 1 := by omega
          have hnum : t + n - 1 ≤ a - 2 + n := by omega
          have hdiv_le : (t + n - 1) / n ≤ (a - 2 + n) / n := Nat.div_le_div_right hnum
          have hadd : (a - 2 + n) / n = q + 1 := by
            rw [Nat.add_div_right (a - 2) hn]
          exact hdiv_le.trans_eq hadd
        let M : ℕ := h * a * kt + d * t
        have hM_le : (M : ℤ) ≤ G + a := by
          have h1 : (h : ℤ) * a * kt ≤ (h : ℤ) * a * (q + 1) := by
            gcongr
            exact_mod_cast hkt_le
          have h2 : (d : ℤ) * t ≤ (d : ℤ) * ((a : ℤ) - 1) := by
            gcongr
            have : t ≤ a - 1 := by omega
            have ha1 : 1 ≤ a := ha
            have : ((t : ℕ) : ℤ) ≤ ((a - 1 : ℕ) : ℤ) := by exact_mod_cast this
            rwa [show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 from by zify [ha1]] at this
          have hGa : G + a = (h : ℤ) * a * (q + 1) + (d : ℤ) * ((a : ℤ) - 1) := by
            dsimp [G]; ring
          push_cast [M]
          linarith
        have hM_lt_za : (M : ℤ) < (z : ℤ) + a := by linarith
        have hdvd_zM : (a : ℤ) ∣ (z : ℤ) - (M : ℤ) := by
          obtain ⟨u, hu⟩ := hdvd_z
          refine ⟨u - (h : ℤ) * kt, ?_⟩
          push_cast [M]
          linarith
        obtain ⟨x₀_int, hx₀_int⟩ := hdvd_zM
        have hx₀_nonneg : 0 ≤ x₀_int := by
          have : -(a : ℤ) < (a : ℤ) * x₀_int := by linarith
          have ha_pos' : (0 : ℤ) < a := by exact_mod_cast ha
          nlinarith
        lift x₀_int to ℕ using hx₀_nonneg
        have hz_eq : z = a * x₀_int + M := by
          have : (z : ℤ) = (a : ℤ) * x₀_int + M := by linarith
          exact_mod_cast this
        have hex_y : ∃ y : Fin n → ℕ, (∑ i : Fin n, y i = kt) ∧
            (∑ i : Fin n, (i.1 + 1) * y i = t) := by
          classical
          by_cases hdiv : t % n = 0
          · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hdiv
            have hc_pos : 1 ≤ c := by
              rcases eq_or_ne c 0 with rfl | hne
              · simp at hc; omega
              · exact Nat.pos_of_ne_zero hne
            have hkt_eq : kt = c := by
              have hnum : t + n - 1 = c * n + (n - 1) := by
                rw [hc, mul_comm n c]
                omega
              have hlt : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
              dsimp [kt]
              rw [hnum, add_comm (c * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hlt,
                zero_add]
            let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
            refine ⟨fun i ↦ if i = last then c else 0, ?_, ?_⟩
            · simp [hkt_eq]
            · simp [last, Nat.sub_add_cancel hn, hc]
          · set r : ℕ := t % n
            set q' : ℕ := t / n
            have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hdiv
            have hr_lt : r < n := Nat.mod_lt t hn
            have hkt_eq : kt = q' + 1 := by
              have hdiv_add : n * q' + r = t := Nat.div_add_mod t n
              have hnum : t + n - 1 = (q' + 1) * n + (r - 1) := by
                have h1 : 1 ≤ t + n := by omega
                zify [h1, hr_pos]
                have hdiv_z : (n : ℤ) * q' + r = t := by exact_mod_cast hdiv_add
                linarith
              dsimp [kt]
              rw [hnum, add_comm ((q' + 1) * n), Nat.add_mul_div_right _ _ hn,
                Nat.div_eq_of_lt (by omega : r - 1 < n), zero_add]
            let i_r : Fin n := ⟨r - 1, by omega⟩
            let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
            have hne : i_r ≠ last := by
              intro h
              have hv := congrArg Fin.val h
              dsimp [i_r, last] at hv
              omega
            let y : Fin n → ℕ := fun i ↦ if i = last then q' else if i = i_r then 1 else 0
            have hy_sum : ∑ i : Fin n, y i = q' + 1 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
              have hir_mem : i_r ∈ Finset.univ.erase last :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i_r⟩
              rw [← Finset.add_sum_erase _ _ hir_mem]
              have hrest : ∑ i ∈ (Finset.univ.erase last).erase i_r, y i = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                have hne1 : i ≠ i_r := (Finset.mem_erase.mp hi).1
                have hne2 : i ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [y, hne1, hne2]
              rw [hrest, add_zero]
              simp [y, hne]
            have hy_wt : ∑ i : Fin n, (i.1 + 1) * y i = t := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
              have hir_mem : i_r ∈ Finset.univ.erase last :=
                Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i_r⟩
              rw [← Finset.add_sum_erase _ _ hir_mem]
              have hrest : ∑ i ∈ (Finset.univ.erase last).erase i_r, (i.1 + 1) * y i = 0 := by
                refine Finset.sum_eq_zero fun i hi ↦ ?_
                have hne1 : i ≠ i_r := (Finset.mem_erase.mp hi).1
                have hne2 : i ≠ last := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [y, hne1, hne2]
              rw [hrest, add_zero]
              simp only [y, ↓reduceIte, hne, last, i_r]
              rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr_pos, mul_one]
              exact Nat.div_add_mod t n
            exact ⟨y, hy_sum.trans hkt_eq.symm, hy_wt⟩
        rcases hex_y with ⟨y, hy_sum, hy_wt⟩
        rw [isSolvable_iff]
        refine ⟨Fin.cons x₀_int y, ?_⟩
        rw [Fin.sum_univ_succ]
        have hsum_y : ∑ i : Fin n, ((s i.succ : ℕ) : ℤ) * (y i : ℤ) = (M : ℤ) := by
          have hterm : ∑ i : Fin n, (h * a + (i.1 + 1) * d) * y i =
              h * a * (∑ i : Fin n, y i) + d * (∑ i : Fin n, (i.1 + 1) * y i) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          have hnat : ∑ i : Fin n, s i.succ * y i = M := by
            calc
              ∑ i : Fin n, s i.succ * y i
                  = ∑ i : Fin n, (h * a + (i.1 + 1) * d) * y i := rfl
              _ = h * a * (∑ i : Fin n, y i) + d * (∑ i : Fin n, (i.1 + 1) * y i) := hterm
              _ = h * a * kt + d * t := by rw [hy_sum, hy_wt]
              _ = M := rfl
          exact_mod_cast hnat
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hs0, hsum_y]
        exact_mod_cast hz_eq.symm

/-- Derivation of `frobeniusNumber (fun i : Fin (n + 1) ↦ a + i.1) = a - 1` for `a ≥ 3` and
`n ≥ a^2 - 2 * a - 1` via Selmer's formula at `h = d = 1`. -/
theorem frobeniusNumber_range_ge_via_selmer {a n : ℕ} (ha : 3 ≤ a)
    (hn : a ^ 2 - 2 * a - 1 ≤ n) :
    frobeniusNumber (fun i : Fin (n + 1) ↦ a + i.1) = (a : ℤ) - 1 := by
  have hn1 : 1 ≤ n := by
    have hsq : 2 * a + 2 ≤ a ^ 2 := by nlinarith
    omega
  have hfun : (fun i : Fin (n + 1) ↦ a + i.1) =
      Fin.cons a (fun i : Fin n ↦ 1 * a + (i.1 + 1) * 1) := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  rw [hfun, frobeniusNumber_selmer_ap (by omega) le_rfl le_rfl hn1 (Nat.coprime_one_right a)]
  have hfloor : ⌊((a : ℤ) - 2 : ℚ) / (n : ℚ)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn1
    have hlt_nat : a - 2 < n := by
      have hsq : 3 * a ≤ a ^ 2 := by nlinarith
      omega
    have hlt_rat : (a : ℚ) - 2 < n := by
      have hcast : ((a - 2 : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast hlt_nat
      have hsub : ((a - 2 : ℕ) : ℚ) = (a : ℚ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ a by omega)]
        norm_num
      linarith
    have hnonneg : (0 : ℚ) ≤ (a : ℚ) - 2 := by
      have : (2 : ℚ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      linarith
    push_cast
    exact ⟨div_nonneg hnonneg hn_pos.le, by rw [div_lt_iff₀ hn_pos]; linarith⟩
  rw [hfloor]
  ring

end Papers.arxiv_2408_17266
