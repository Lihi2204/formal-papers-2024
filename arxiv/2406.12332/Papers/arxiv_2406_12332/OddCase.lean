module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Tactic
import Papers.arxiv_2406_12332.PrepIdentities

/-!
# Odd-Order Root-of-Unity Sum Identities (`arXiv:2406.12332`, Section 5)

This module formalizes Section 5 (`\label{oddcase}`, lines 374--470) of Tewodros Amdeberhan and
Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials* (`arXiv:2406.12332`),
proving the odd-order ($n = 2N - 1$) primitive $(3(2N - 1))$-th root-of-unity sum identity
`\label{odd}` together with its intermediate partial-fraction reductions `\label{odd2}`, and
`\label{odd4}`, as well as divisor-filtered and greatest-common-divisor-filtered
generalizations of `\label{odd4}` over arbitrary fields.

## Main declarations

- `Papers.arxiv_2406_12332.odd_case_odd4_filter_not_dvd`: divisor-filtered vanishing identity
  $\sum_{1 \le k \le N - 1,\, d \nmid k} \frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}}
  = 0$ for any divisor $d \mid (2N - 1)$ over an arbitrary field.
- `Papers.arxiv_2406_12332.odd_case_odd4_filter_dvd`: complementary divisor-restricted vanishing
  identity over
  $1 \le k \le N - 1$ with $d \mid k$ for $d \mid (2N - 1)$.
- `Papers.arxiv_2406_12332.odd_case_odd4_filter_gcd_eq`: stratum-wise vanishing identity
  restricted to indices
  $1 \le k \le N - 1$ with $\gcd(k, 2N - 1) = d$.
- `Papers.arxiv_2406_12332.odd_case_odd4_field`: rational cyclotomic sum identity
  over any field.
- `Papers.arxiv_2406_12332.odd_case_odd3_field`: cubic-denominator partial-fraction sum identity
  over any field.
- `Papers.arxiv_2406_12332.odd_case_odd2_field`: linear-denominator relation $A_1 + A_3 - A_4 - 2
  A_5 + A_6 = 0$ over any field.
- `Papers.arxiv_2406_12332.odd_case_step_one`, `Papers.arxiv_2406_12332.odd_case_step_two`,
  `Papers.arxiv_2406_12332.odd_case_step_three`:
  expansions `(i)`, `(ii)`, and `(iii)` of the three constituent sums of `\label{odd}` in terms of
  $A_1, \dots, A_6$.
- `Papers.arxiv_2406_12332.odd_case_lemma_field`: characteristic-not-$2$ field proof of
  `\label{secondLemma}`.
- `Papers.arxiv_2406_12332.odd_case_lemma_complex`: complex specialization of
  `\label{secondLemma}`.

## Source correspondence

- Lemma 5.1, `\label{secondLemma}` and `\label{odd}`
  (`main.tex:379--383`):
  `Papers.arxiv_2406_12332.odd_case_lemma_field`,
  `Papers.arxiv_2406_12332.odd_case_lemma_complex`.
- Proof steps `(i)`, `(ii)`, `(iii)` (`main.tex:389--422`):
  `Papers.arxiv_2406_12332.odd_case_step_one`,
  `Papers.arxiv_2406_12332.odd_case_step_two`, `Papers.arxiv_2406_12332.odd_case_step_three`.
- Equation `\label{odd2}` (`main.tex:424--426`): `Papers.arxiv_2406_12332.odd_case_odd2_field`.
- Equation `\label{odd3}` (`main.tex:437--440`): `Papers.arxiv_2406_12332.odd_case_odd3_field`.
- Equation `\label{odd4}` and set-bijection argument (`main.tex:445--469`):
  `Papers.arxiv_2406_12332.odd_case_odd4_field`,
  `Papers.arxiv_2406_12332.odd_case_odd4_filter_not_dvd`,
  `Papers.arxiv_2406_12332.odd_case_odd4_filter_dvd`,
  `Papers.arxiv_2406_12332.odd_case_odd4_filter_gcd_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

section OddRootPrelims

private lemma three_ne_zero_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {q : K}
    (hq : IsPrimitiveRoot q (3 * n)) : (3 : K) ≠ 0 := by
  have hu : q ^ n ≠ 1 := hq.pow_ne_one_of_pos_of_lt hn.ne' (by omega)
  have hu3 : (q ^ n) ^ 3 = 1 := by rw [← pow_mul, mul_comm, hq.pow_eq_one]
  intro h3
  have hcube : (q ^ n - 1) ^ 3 = 0 := by
    linear_combination hu3 - (q ^ n) ^ 2 * h3 + q ^ n * h3
  exact hu (sub_eq_zero.mp ((pow_eq_zero_iff (by omega : 3 ≠ 0)).mp hcube))

private lemma odd_omega_props {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ω ^ 2 = q ^ (2 * N - 1) ∧ ω ^ 3 = -1 ∧ 1 + ω ≠ 0 ∧ 1 - ω + ω ^ 2 = 0 ∧ 1 - ω ^ 2 ≠ 0 := by
  dsimp only
  set m : ℕ := 2 * N - 1
  set ω : K := -q ^ (2 * m)
  have hm : 0 < m := by omega
  have hq3m : q ^ (3 * m) = 1 := hq.pow_eq_one
  have hω_sq : ω ^ 2 = q ^ m := by
    have hexp : (-q ^ (2 * m)) ^ 2 = q ^ (3 * m + m) := by
      rw [neg_sq, ← pow_mul]
      congr 1; omega
    rw [show ω ^ 2 = (-q ^ (2 * m)) ^ 2 from rfl, hexp, pow_add, hq3m, one_mul]
  have hω_cube : ω ^ 3 = -1 := by
    have hexp : (-q ^ (2 * m)) ^ 3 = -((q ^ (3 * m)) ^ 2) := by
      rw [Odd.neg_pow ⟨1, by ring⟩, ← pow_mul, ← pow_mul]
      congr 2; ring
    rw [show ω ^ 3 = (-q ^ (2 * m)) ^ 3 from rfl, hexp, hq3m, one_pow]
  have hω_add_one : 1 + ω ≠ 0 := by
    intro h0
    have hq2m : q ^ (2 * m) = 1 := by linear_combination -h0
    exact hq.pow_ne_one_of_pos_of_lt (by omega : 2 * m ≠ 0) (by omega) hq2m
  have hω_cyclo : 1 - ω + ω ^ 2 = 0 := by
    have hfac : (1 + ω) * (1 - ω + ω ^ 2) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left hω_add_one
  have hω_sq_ne : 1 - ω ^ 2 ≠ 0 := by
    rw [hω_sq]
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt hm.ne' (by omega)).symm
  exact ⟨hω_sq, hω_cube, hω_add_one, hω_cyclo, hω_sq_ne⟩

private lemma one_sub_pow_six_eq_factors {K : Type*} [CommRing K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) :
    ((1 - ω * x) * (1 + ω ^ 2 * x) = 1 - x + x ^ 2) ∧
      ((1 + ω * x) * (1 - ω ^ 2 * x) = 1 + x + x ^ 2) ∧
      ((1 - ω ^ 2 * x) * (1 + ω ^ 2 * x) = 1 + ω * x ^ 2) ∧
      ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - ω * x) * (1 + ω * x) = 1 - x ^ 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination x * hω - x ^ 2 * (1 + ω) * hω
  · linear_combination -x * hω - x ^ 2 * (1 + ω) * hω
  · linear_combination -ω * (1 + ω) * x ^ 2 * hω
  · linear_combination (-x ^ 2 + x ^ 6 - ω * x ^ 4 + ω * x ^ 6) * hω

private lemma six_linear_factors_ne_zero {K : Type*} [Field K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx6 : 1 - x ^ 6 ≠ 0) :
    1 - x ≠ 0 ∧ 1 + x ≠ 0 ∧ 1 - ω * x ≠ 0 ∧ 1 + ω * x ≠ 0 ∧
      1 - ω ^ 2 * x ≠ 0 ∧ 1 + ω ^ 2 * x ≠ 0 ∧
      1 - x ^ 2 ≠ 0 ∧ 1 + ω * x ^ 2 ≠ 0 ∧ 1 - x ^ 3 ≠ 0 ∧ 1 + x ^ 3 ≠ 0 := by
  obtain ⟨hf1, hf2, hf3, hf6⟩ := one_sub_pow_six_eq_factors (x := x) hω
  have hprod : (1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - ω * x) * (1 + ω * x) ≠ 0 := by
    rwa [hf6]
  have h123 : (1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - ω * x) ≠ 0 := left_ne_zero_of_mul hprod
  have h12 : (1 - x ^ 2) * (1 + ω * x ^ 2) ≠ 0 := left_ne_zero_of_mul h123
  have hx2 : 1 - x ^ 2 ≠ 0 := left_ne_zero_of_mul h12
  have hwx2 : 1 + ω * x ^ 2 ≠ 0 := right_ne_zero_of_mul h12
  have hwm : 1 - ω * x ≠ 0 := right_ne_zero_of_mul h123
  have hwp : 1 + ω * x ≠ 0 := right_ne_zero_of_mul hprod
  have hx2_fac : (1 - x) * (1 + x) ≠ 0 := by
    rwa [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
  have hwx2_fac : (1 - ω ^ 2 * x) * (1 + ω ^ 2 * x) ≠ 0 := by rwa [hf3]
  have hx3_fac : (1 - x ^ 3) * (1 + x ^ 3) ≠ 0 := by
    rwa [show (1 - x ^ 3) * (1 + x ^ 3) = 1 - x ^ 6 by ring]
  exact ⟨left_ne_zero_of_mul hx2_fac, right_ne_zero_of_mul hx2_fac, hwm, hwp,
    left_ne_zero_of_mul hwx2_fac, right_ne_zero_of_mul hwx2_fac, hx2, hwx2,
    left_ne_zero_of_mul hx3_fac, right_ne_zero_of_mul hx3_fac⟩

private lemma pow_six_mul_ne_one {K : Type*} [Field K] {N : ℕ} {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N - 1)) :
    1 - (q ^ k) ^ 6 ≠ 0 := by
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  rw [← pow_mul, mul_comm k 6]
  exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm

end OddRootPrelims

section Odd4Identities

private lemma eq_of_clear_three {K : Type*} [Field K] {lhs a₁ a₂ a₃ d₁ d₂ d₃ : K}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0)
    (hlhs : lhs * (d₁ * d₂ * d₃) = a₁ * (d₂ * d₃) + a₂ * (d₁ * d₃) + a₃ * (d₁ * d₂)) :
    lhs = a₁ / d₁ + a₂ / d₂ + a₃ / d₃ := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
  rw [hlhs, add_mul, add_mul,
    show a₁ / d₁ * (d₁ * d₂ * d₃) = (a₁ / d₁ * d₁) * (d₂ * d₃) by ring, div_mul_cancel₀ _ hd1,
    show a₂ / d₂ * (d₁ * d₂ * d₃) = (a₂ / d₂ * d₂) * (d₁ * d₃) by ring, div_mul_cancel₀ _ hd2,
    show a₃ / d₃ * (d₁ * d₂ * d₃) = (a₃ / d₃ * d₃) * (d₁ * d₂) by ring, div_mul_cancel₀ _ hd3]

private lemma eq_of_clear_four {K : Type*} [Field K] {lhs c a₁ a₂ a₃ a₄ d₁ d₂ d₃ d₄ : K}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hd3 : d₃ ≠ 0) (hd4 : d₄ ≠ 0)
    (hlhs : lhs * (d₁ * d₂ * d₃ * d₄) =
      c * (a₁ * (d₂ * d₃ * d₄) + a₂ * (d₁ * d₃ * d₄) +
        a₃ * (d₁ * d₂ * d₄) + a₄ * (d₁ * d₂ * d₃))) :
    lhs = c * (a₁ / d₁ + a₂ / d₂ + a₃ / d₃ + a₄ / d₄) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4)
  rw [hlhs, mul_assoc c, add_mul, add_mul, add_mul,
    show a₁ / d₁ * (d₁ * d₂ * d₃ * d₄) = (a₁ / d₁ * d₁) * (d₂ * d₃ * d₄) by ring,
    div_mul_cancel₀ _ hd1,
    show a₂ / d₂ * (d₁ * d₂ * d₃ * d₄) = (a₂ / d₂ * d₂) * (d₁ * d₃ * d₄) by ring,
    div_mul_cancel₀ _ hd2,
    show a₃ / d₃ * (d₁ * d₂ * d₃ * d₄) = (a₃ / d₃ * d₃) * (d₁ * d₂ * d₄) by ring,
    div_mul_cancel₀ _ hd3,
    show a₄ / d₄ * (d₁ * d₂ * d₃ * d₄) = (a₄ / d₄ * d₄) * (d₁ * d₂ * d₃) by ring,
    div_mul_cancel₀ _ hd4]

private lemma one_div_one_sub_inv {K : Type*} [Field K] {y : K} (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0) :
    1 / (1 - y⁻¹) = -y / (1 - y) := by
  have hden : 1 - y⁻¹ ≠ 0 := by
    intro h0
    apply hy1
    have hm : y * (1 - y⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hy0] at hm
    linear_combination -hm
  rw [div_eq_div_iff hden hy1, one_mul, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hy0]
  ring

private lemma odd4_summand_pfd {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx0 : x ≠ 0) (hx6 : 1 - x ^ 6 ≠ 0) :
    x * (1 + ω * x ^ 3) * (1 - ω * x) / (1 - x ^ 6) =
      (1 - ω ^ 2) / 3 *
        (1 / (1 - (x⁻¹) ^ 2) + 1 / (1 + ω * x ^ 2) - 1 / (1 - x⁻¹) - 1 / (1 + ω * x)) := by
  obtain ⟨hx1, _, hwm, hwp, _, _, hx2, hwx2, _, _⟩ := six_linear_factors_ne_zero hω hx6
  obtain ⟨_, _, _, hf6⟩ := one_sub_pow_six_eq_factors (x := x) hω
  have hinv1 : 1 / (1 - x⁻¹) = -x / (1 - x) := one_div_one_sub_inv hx0 hx1
  have hinv2 : 1 / (1 - (x⁻¹) ^ 2) = -x ^ 2 / (1 - x ^ 2) := by
    rw [inv_pow]
    exact one_div_one_sub_inv (pow_ne_zero 2 hx0) hx2
  rw [hinv1, hinv2,
    show -x ^ 2 / (1 - x ^ 2) + 1 / (1 + ω * x ^ 2) - (-x / (1 - x)) - 1 / (1 + ω * x) =
      (-x ^ 2) / (1 - x ^ 2) + 1 / (1 + ω * x ^ 2) + x / (1 - x) + (-1) / (1 + ω * x) by ring]
  refine eq_of_clear_four hx2 hwx2 hx1 hwp ?_
  have hlhs : x * (1 + ω * x ^ 3) * (1 - ω * x) / (1 - x ^ 6) *
      ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - x) * (1 + ω * x)) =
      x * (1 + ω * x ^ 3) * (1 - x) := by
    have h6 : 1 - x ^ 6 = ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 + ω * x)) * (1 - ω * x) := by
      rw [← hf6]; ring
    rw [h6, mul_div_mul_right _ _ hwm,
      show (1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - x) * (1 + ω * x) =
        ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 + ω * x)) * (1 - x) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hx2 hwx2) hwp)]
  rw [hlhs]
  apply mul_left_cancel₀ h3
  have hrhs3 : 3 * ((1 - ω ^ 2) / 3 *
      ((-x ^ 2) * ((1 + ω * x ^ 2) * (1 - x) * (1 + ω * x)) +
        1 * ((1 - x ^ 2) * (1 - x) * (1 + ω * x)) +
        x * ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 + ω * x)) +
        (-1) * ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - x)))) =
      (1 - ω ^ 2) *
        ((-x ^ 2) * ((1 + ω * x ^ 2) * (1 - x) * (1 + ω * x)) +
          1 * ((1 - x ^ 2) * (1 - x) * (1 + ω * x)) +
          x * ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 + ω * x)) +
          (-1) * ((1 - x ^ 2) * (1 + ω * x ^ 2) * (1 - x))) := by
    rw [← mul_assoc, mul_div_cancel₀ _ h3]
  rw [hrhs3]
  linear_combination (1 - x) * (2 * x + ω * x + 2 * ω * x ^ 4 + ω ^ 2 * x ^ 4) * hω

private lemma sum_filter_odd_bijection {M : Type*} [AddCommGroup M] (g : ℕ → M) (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hP_refl : ∀ x ∈ Finset.Icc 1 (2 * N - 2), P x ↔ P (2 * N - 1 - x))
    (hP_mul2 : ∀ k ∈ Finset.Icc 1 (N - 1), P k ↔ P (2 * k)) :
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter P,
      (g (2 * k) + g (2 * N - 1 - 2 * k) - g k - g (2 * N - 1 - k)) = 0 := by
  set S := (Finset.Icc 1 (N - 1)).filter P
  set T := (Finset.Icc 1 (2 * N - 2)).filter P
  have hpart1 : ∑ x ∈ T, g x = (∑ k ∈ S, g k) + ∑ k ∈ S, g (2 * N - 1 - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ x ≤ N - 1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x
      simp only [T, S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨⟨h1, _⟩, hP⟩, hle⟩ ↦ ⟨⟨h1, hle⟩, hP⟩,
        fun ⟨⟨h1, hle⟩, hP⟩ ↦ ⟨⟨⟨h1, by omega⟩, hP⟩, hle⟩⟩
    · symm
      refine Finset.sum_bij (fun k _ ↦ 2 * N - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_refl k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).mp hkP⟩, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨_, haN⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbN⟩
        omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hygt⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        refine ⟨2 * N - 1 - y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (hP_refl y hyI).mp hyP⟩, by omega⟩
      · intro _ _; rfl
  have hpart2 : ∑ x ∈ T, g x = (∑ k ∈ S, g (2 * k)) + ∑ k ∈ S, g (2 * N - 1 - 2 * k) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun x ↦ x % 2 = 0)]
    congr 1
    · symm
      refine Finset.sum_bij (fun k _ ↦ 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_mul2 k hkI).mp hkP⟩, by omega⟩
      · intro a _ b _ hab; omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hyeven⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        have hkI : y / 2 ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy_eq : 2 * (y / 2) = y := by omega
        exact ⟨y / 2, Finset.mem_filter.mpr ⟨hkI, (hP_mul2 (y / 2) hkI).mpr (hy_eq.symm ▸ hyP)⟩,
          hy_eq⟩
      · intro _ _; rfl
    · symm
      refine Finset.sum_bij (fun k _ ↦ 2 * N - 1 - 2 * k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkP⟩
        rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
        have h2kI : 2 * k ∈ Finset.Icc 1 (2 * N - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          by omega⟩, (hP_refl (2 * k) h2kI).mp ((hP_mul2 k hkI).mp hkP)⟩, by omega⟩
      · intro a ha b hb hab
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1 with ⟨_, haN⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1 with ⟨_, hbN⟩
        omega
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyT, hyodd⟩
        rcases Finset.mem_filter.mp hyT with ⟨hyI, hyP⟩
        rcases Finset.mem_Icc.mp hyI with ⟨hy1, hy2N⟩
        set k := (2 * N - 1 - y) / 2
        have hkI : k ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk2_eq : 2 * k = 2 * N - 1 - y := by omega
        have hP2k : P (2 * k) := hk2_eq.symm ▸ (hP_refl y hyI).mp hyP
        exact ⟨k, Finset.mem_filter.mpr ⟨hkI, (hP_mul2 k hkI).mpr hP2k⟩, by omega⟩
      · intro _ _; rfl
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hpart2, hpart1]
  abel

private lemma odd_case_odd4_filter_pred {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) (P : ℕ → Prop) [DecidablePred P]
    (hP_refl : ∀ x ∈ Finset.Icc 1 (2 * N - 2), P x ↔ P (2 * N - 1 - x))
    (hP_mul2 : ∀ k ∈ Finset.Icc 1 (N - 1), P k ↔ P (2 * k)) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter P,
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  dsimp only
  set m : ℕ := 2 * N - 1
  set ω : K := -q ^ (2 * m)
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_isPrimitiveRoot (by omega : 0 < m) hq
  obtain ⟨hω_sq, hω_cube, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hω_pow_compl (t : ℕ) (ht : t ≤ m) : 1 + ω * q ^ t = 1 - q⁻¹ ^ (m - t) := by
    have hmul : (ω * q ^ t + q⁻¹ ^ (m - t)) * q ^ (m - t) = 0 := by
      rw [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq0), mul_assoc, ← pow_add,
        Nat.add_sub_of_le ht, ← hω_sq]
      linear_combination hω_cube
    have heq : ω * q ^ t + q⁻¹ ^ (m - t) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hq0)
    linear_combination heq
  set g : ℕ → K := fun r ↦ 1 / (1 - q⁻¹ ^ r)
  have hterm (k : ℕ) (hk : k ∈ (Finset.Icc 1 (N - 1)).filter P) :
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
        (1 - ω ^ 2) / 3 * (g (2 * k) + g (m - 2 * k) - g k - g (m - k)) := by
    have hkI : k ∈ Finset.Icc 1 (N - 1) := (Finset.mem_filter.mp hk).1
    rcases Finset.mem_Icc.mp hkI with ⟨hk1, hkN⟩
    have hx6 : 1 - (q ^ k) ^ 6 ≠ 0 := pow_six_mul_ne_one hq hkI
    have hpfd := odd4_summand_pfd h3 hω_cyclo (pow_ne_zero k hq0) hx6
    rw [show q ^ (3 * k) = (q ^ k) ^ 3 by rw [← pow_mul, mul_comm],
      show q ^ (6 * k) = (q ^ k) ^ 6 by rw [← pow_mul, mul_comm], hpfd,
      show ((q ^ k)⁻¹) ^ 2 = q⁻¹ ^ (2 * k) by rw [← inv_pow, ← pow_mul, mul_comm, inv_pow],
      show (q ^ k)⁻¹ = q⁻¹ ^ k by rw [inv_pow],
      show (q ^ k) ^ 2 = q ^ (2 * k) by rw [← pow_mul, mul_comm],
      hω_pow_compl (2 * k) (by omega), hω_pow_compl k (by omega)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_filter_odd_bijection g N P hP_refl hP_mul2, mul_zero]

private lemma dvd_odd_iff_sub_and_mul_two {N d : ℕ} (hN : 0 < N) (hd : d ∣ 2 * N - 1) :
    (∀ x ∈ Finset.Icc 1 (2 * N - 2), d ∣ x ↔ d ∣ 2 * N - 1 - x) ∧
      (∀ k ∈ Finset.Icc 1 (N - 1), d ∣ k ↔ d ∣ 2 * k) := by
  have hd_sub (y : ℕ) (hy : d ∣ y) : d ∣ 2 * N - 1 - y := by
    rcases hd with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    exact ⟨a - b, by rw [Nat.mul_sub, ← ha, ← hb]⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    have hxle : x ≤ 2 * N - 1 := by
      have := (Finset.mem_Icc.mp hx).2
      omega
    refine ⟨hd_sub x, fun hsub ↦ ?_⟩
    have hrev : 2 * N - 1 - (2 * N - 1 - x) = x := by omega
    exact hrev ▸ hd_sub (2 * N - 1 - x) hsub
  · intro k _
    have hnot2 : ¬ 2 ∣ d := fun h2d ↦ (by omega : ¬ 2 ∣ 2 * N - 1) (dvd_trans h2d hd)
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm
    exact ⟨fun hk ↦ dvd_mul_of_dvd_right hk 2, hcop.dvd_of_dvd_mul_left⟩

/-- For any positive integer $N$, primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`,
$\omega = -q^{2(2N - 1)}$, and divisor $d \mid (2N - 1)$, the divisor-filtered rational sum over
$1 \le k \le N - 1$ with $d \nmid k$ vanishes:
$\sum_{1 \le k \le N - 1,\, d \nmid k} \frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}}
= 0$. -/
theorem odd_case_odd4_filter_not_dvd {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) {d : ℕ} (hd : d ∣ 2 * N - 1) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ d ∣ k),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  obtain ⟨hrefl, hmul2⟩ := dvd_odd_iff_sub_and_mul_two hN hd
  exact odd_case_odd4_filter_pred hN hq (fun k ↦ ¬ d ∣ k)
    (fun x hx ↦ not_congr (hrefl x hx)) (fun k hk ↦ not_congr (hmul2 k hk))

/-- For any positive integer $N$, primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`,
$\omega = -q^{2(2N - 1)}$, and divisor $d \mid (2N - 1)$, the complementary sum restricted to
multiples of $d$ in $1 \le k \le N - 1$ vanishes:
$\sum_{1 \le k \le N - 1,\, d \mid k} \frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}}
= 0$. -/
theorem odd_case_odd4_filter_dvd {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) {d : ℕ} (hd : d ∣ 2 * N - 1) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ d ∣ k),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  obtain ⟨hrefl, hmul2⟩ := dvd_odd_iff_sub_and_mul_two hN hd
  exact odd_case_odd4_filter_pred hN hq (fun k ↦ d ∣ k) hrefl hmul2

/-- For any positive integer $N$, primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`,
$\omega = -q^{2(2N - 1)}$, and $d \in \mathbb{N}$, the rational sum restricted to the single
greatest-common-divisor stratum $\gcd(k, 2N - 1) = d$ vanishes:
$\sum_{1 \le k \le N - 1,\, \gcd(k, 2N - 1) = d}
\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} = 0$. -/
theorem odd_case_odd4_filter_gcd_eq {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) (d : ℕ) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ (Finset.Icc 1 (N - 1)).filter (fun k ↦ Nat.gcd k (2 * N - 1) = d),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  have hcop2 : Nat.Coprime 2 (2 * N - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  refine odd_case_odd4_filter_pred hN hq (fun k ↦ Nat.gcd k (2 * N - 1) = d) ?_ ?_
  · intro x hx
    have hg1 := (dvd_odd_iff_sub_and_mul_two (d := Nat.gcd x (2 * N - 1)) hN
      (Nat.gcd_dvd_right x (2 * N - 1))).1 x hx
    have hg2 := (dvd_odd_iff_sub_and_mul_two (d := Nat.gcd (2 * N - 1 - x) (2 * N - 1)) hN
      (Nat.gcd_dvd_right (2 * N - 1 - x) (2 * N - 1))).1 x hx
    have hge : Nat.gcd x (2 * N - 1) = Nat.gcd (2 * N - 1 - x) (2 * N - 1) :=
      Nat.dvd_antisymm
        (Nat.dvd_gcd (hg1.mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
        (Nat.dvd_gcd (hg2.mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    rw [hge]
  · intro k _
    rw [hcop2.gcd_mul_left_cancel k]

/-- For any positive integer $N$ and primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`
with $\omega = -q^{2(2N - 1)}$, we have
$\sum_{k=1}^{N-1} \frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} = 0$. -/
theorem odd_case_odd4_field {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ Finset.Icc 1 (N - 1),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 := by
  have hspec := odd_case_odd4_filter_not_dvd hN hq (dvd_refl (2 * N - 1))
  dsimp only at hspec ⊢
  have hfilt : (Finset.Icc 1 (N - 1)).filter (fun k ↦ ¬ (2 * N - 1) ∣ k) =
      Finset.Icc 1 (N - 1) := by
    refine Finset.filter_true_of_mem fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rwa [hfilt] at hspec

end Odd4Identities

section Odd3AndOdd2

/-- For any positive integer $N$ and primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`
with $\omega = -q^{2(2N - 1)}$, we have
$\sum_{k=1}^{N-1} \left(\frac{q^k(1 - q^k)}{1 + q^{3k}} +
3 \frac{\omega q^k(1 - \omega q^k)}{1 + (\omega q^k)^3} -
\frac{\omega^2 q^k(1 - \omega^2 q^k)}{1 + (\omega^2 q^k)^3}\right) = 0$. -/
theorem odd_case_odd3_field {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ∑ k ∈ Finset.Icc 1 (N - 1),
      (q ^ k * (1 - q ^ k) / (1 + q ^ (3 * k)) +
        3 * ω * q ^ k * (1 - ω * q ^ k) / (1 + (ω * q ^ k) ^ 3) -
        ω ^ 2 * q ^ k * (1 - ω ^ 2 * q ^ k) / (1 + (ω ^ 2 * q ^ k) ^ 3)) = 0 := by
  dsimp only
  set ω : K := -q ^ (2 * (2 * N - 1))
  obtain ⟨_, hω_cube, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have hodd4 : ∑ k ∈ Finset.Icc 1 (N - 1),
      q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) = 0 :=
    odd_case_odd4_field hN hq
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
      q ^ k * (1 - q ^ k) / (1 + q ^ (3 * k)) +
        3 * ω * q ^ k * (1 - ω * q ^ k) / (1 + (ω * q ^ k) ^ 3) -
        ω ^ 2 * q ^ k * (1 - ω ^ 2 * q ^ k) / (1 + (ω ^ 2 * q ^ k) ^ 3) =
      2 * (1 + ω) *
        (q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k))) := by
    set x : K := q ^ k
    have hx6 : 1 - x ^ 6 ≠ 0 := pow_six_mul_ne_one hq hk
    obtain ⟨_, _, _, _, _, _, _, _, hx3m, hx3p⟩ := six_linear_factors_ne_zero hω_cyclo hx6
    have hw3x : 1 + (ω * x) ^ 3 = 1 - x ^ 3 := by
      rw [mul_pow, hω_cube]; ring
    have hw6x : 1 + (ω ^ 2 * x) ^ 3 = 1 + x ^ 3 := by
      rw [mul_pow, show (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 by ring, hω_cube]; ring
    have hq3 : q ^ (3 * k) = x ^ 3 := by simp only [x, ← pow_mul, mul_comm]
    rw [hq3, hw3x, hw6x,
      show 1 - q ^ (6 * k) = (1 - x ^ 3) * (1 + x ^ 3) by
        rw [show q ^ (6 * k) = x ^ 6 by simp only [x, ← pow_mul, mul_comm]]; ring]
    field_simp [hx3m, hx3p]
    linear_combination
      (-x - x ^ 2 - x ^ 4 + x ^ 5 + ω * x ^ 2 + ω * x ^ 5 + ω ^ 2 * x ^ 2 - ω ^ 2 * x ^ 5) *
        hω_cyclo
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hodd4, mul_zero]

private lemma three_mul_sub_div_one_add_cube {K : Type*} [Field K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx6 : 1 - x ^ 6 ≠ 0) :
    3 * (x * (1 - x) / (1 + x ^ 3)) =
      -2 / (1 + x) + 1 / (1 - ω * x) + 1 / (1 + ω ^ 2 * x) := by
  obtain ⟨_, hx1p, hwm, _, _, hw2p, _, _, _, hx3p⟩ := six_linear_factors_ne_zero hω hx6
  obtain ⟨hf1, _, _, _⟩ := one_sub_pow_six_eq_factors (x := x) hω
  refine eq_of_clear_three hx1p hwm hw2p ?_
  have hx3_eq : (1 + x) * (1 - ω * x) * (1 + ω ^ 2 * x) = 1 + x ^ 3 := by
    rw [mul_assoc, hf1]; ring
  rw [hx3_eq, ← mul_div_assoc, div_mul_cancel₀ _ hx3p]
  linear_combination (x - 3 * x ^ 2 - 2 * ω * x ^ 2) * hω

/-- For any positive integer $N$ and primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`
with $\omega = -q^{2(2N - 1)}$, the partial-fraction sums
$A_1 = \sum_{k=1}^{N-1} (1 - q^k)^{-1}$, $A_3 = \sum_{k=1}^{N-1} (1 - \omega^2 q^k)^{-1}$,
$A_4 = \sum_{k=1}^{N-1} (1 + q^k)^{-1}$, $A_5 = \sum_{k=1}^{N-1} (1 + \omega q^k)^{-1}$, and
$A_6 = \sum_{k=1}^{N-1} (1 + \omega^2 q^k)^{-1}$ satisfy $A_1 + A_3 - A_4 - 2 A_5 + A_6 = 0$. -/
theorem odd_case_odd2_field {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    let A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
    let A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
    let A₄ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)
    let A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
    let A₆ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)
    A₁ + A₃ - A₄ - 2 * A₅ + A₆ = 0 := by
  dsimp only
  set ω : K := -q ^ (2 * (2 * N - 1))
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_isPrimitiveRoot (by omega : 0 < 2 * N - 1) hq
  obtain ⟨_, hω_cube, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have hω4 : ω ^ 4 = -ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, hω_cube]; ring
  have hω6 : ω ^ 6 = 1 := by rw [show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω_cube]; ring
  have hodd3 := odd_case_odd3_field hN hq
  dsimp only at hodd3
  set A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
  set A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
  set A₄ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)
  set A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
  set A₆ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)
  have h3mul : 3 * (A₁ + A₃ - A₄ - 2 * A₅ + A₆) =
      3 * ∑ k ∈ Finset.Icc 1 (N - 1),
        (q ^ k * (1 - q ^ k) / (1 + q ^ (3 * k)) +
          3 * ω * q ^ k * (1 - ω * q ^ k) / (1 + (ω * q ^ k) ^ 3) -
          ω ^ 2 * q ^ k * (1 - ω ^ 2 * q ^ k) / (1 + (ω ^ 2 * q ^ k) ^ 3)) := by
    have hcomb : 3 * (A₁ + A₃ - A₄ - 2 * A₅ + A₆) =
        ∑ k ∈ Finset.Icc 1 (N - 1),
          ((-2 / (1 + q ^ k) + 1 / (1 - ω * q ^ k) + 1 / (1 + ω ^ 2 * q ^ k)) +
            3 * (-2 / (1 + ω * q ^ k) + 1 / (1 - ω ^ 2 * q ^ k) + 1 / (1 - q ^ k)) -
            (-2 / (1 + ω ^ 2 * q ^ k) + 1 / (1 + q ^ k) + 1 / (1 - ω * q ^ k))) := by
      dsimp only [A₁, A₃, A₄, A₅, A₆]
      simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    set x : K := q ^ k
    have hx6 : 1 - x ^ 6 ≠ 0 := pow_six_mul_ne_one hq hk
    have hwx6 : 1 - (ω * x) ^ 6 ≠ 0 := by rwa [mul_pow, hω6, one_mul]
    have hw2x6 : 1 - (ω ^ 2 * x) ^ 6 ≠ 0 := by
      rwa [mul_pow, show (ω ^ 2) ^ 6 = (ω ^ 6) ^ 2 by ring, hω6, one_pow, one_mul]
    have hp1 := three_mul_sub_div_one_add_cube hω_cyclo hx6
    have hp2 := three_mul_sub_div_one_add_cube hω_cyclo hwx6
    have hp3 := three_mul_sub_div_one_add_cube hω_cyclo hw2x6
    rw [show ω * (ω * x) = ω ^ 2 * x by ring,
      show ω ^ 2 * (ω * x) = -x by rw [show ω ^ 2 * (ω * x) = ω ^ 3 * x by ring, hω_cube]; ring,
      ← sub_eq_add_neg] at hp2
    rw [show ω * (ω ^ 2 * x) = -x by
        rw [show ω * (ω ^ 2 * x) = ω ^ 3 * x by ring, hω_cube]; ring,
      sub_neg_eq_add,
      show ω ^ 2 * (ω ^ 2 * x) = -(ω * x) by
        rw [show ω ^ 2 * (ω ^ 2 * x) = ω ^ 4 * x by ring, hω4]; ring,
      ← sub_eq_add_neg] at hp3
    have hq3 : q ^ (3 * k) = x ^ 3 := by simp only [x, ← pow_mul, mul_comm]
    rw [hq3, show 3 * ω * x * (1 - ω * x) / (1 + (ω * x) ^ 3) =
      3 * (ω * x * (1 - ω * x) / (1 + (ω * x) ^ 3)) by ring]
    linear_combination -hp1 - 3 * hp2 + hp3
  rw [hodd3, mul_zero] at h3mul
  exact (mul_eq_zero.mp h3mul).resolve_left h3

end Odd3AndOdd2

section OddStepsAndMainLemma

private lemma three_factors_of_one_sub_cube {K : Type*} [Field K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx3 : 1 - x ^ 3 ≠ 0) :
    1 - x ≠ 0 ∧ 1 + ω * x ≠ 0 ∧ 1 - ω ^ 2 * x ≠ 0 ∧
      1 - x ^ 3 = (1 - x) * ((1 + ω * x) * (1 - ω ^ 2 * x)) := by
  obtain ⟨_, hf2, _, _⟩ := one_sub_pow_six_eq_factors (x := x) hω
  have hfac : 1 - x ^ 3 = (1 - x) * ((1 + ω * x) * (1 - ω ^ 2 * x)) := by
    rw [hf2]; ring
  have hprod : (1 - x) * ((1 + ω * x) * (1 - ω ^ 2 * x)) ≠ 0 := hfac ▸ hx3
  have h23 : (1 + ω * x) * (1 - ω ^ 2 * x) ≠ 0 := right_ne_zero_of_mul hprod
  exact ⟨left_ne_zero_of_mul hprod, left_ne_zero_of_mul h23, right_ne_zero_of_mul h23, hfac⟩

private lemma pfd3_eq {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx3 : 1 - x ^ 3 ≠ 0) :
    3 * x / (1 - x ^ 3) = 1 / (1 - x) - ω / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) := by
  obtain ⟨hx1, hwp, hw2m, hx3_eq⟩ := three_factors_of_one_sub_cube hω hx3
  rw [show 1 / (1 - x) - ω / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) =
    1 / (1 - x) + (-ω) / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) by ring]
  refine eq_of_clear_three hx1 hw2m hwp ?_
  have h3_eq : (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) = 1 - x ^ 3 := by
    rw [hx3_eq]; ring
  rw [h3_eq, div_mul_cancel₀ _ hx3]
  linear_combination (-1 + 3 * x + ω * x + ω ^ 2 * x - ω ^ 2 * x ^ 2) * hω

private lemma pfd6_eq {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx6 : 1 - x ^ 6 ≠ 0) :
    6 * x / (1 - x ^ 6) =
      1 / (1 - x) - ω / (1 - ω ^ 2 * x) + ω ^ 2 / (1 + ω * x) -
        1 / (1 + x) + ω / (1 + ω ^ 2 * x) - ω ^ 2 / (1 - ω * x) := by
  obtain ⟨_, _, _, _, _, _, _, _, hx3m, hx3p⟩ := six_linear_factors_ne_zero hω hx6
  have hpow : (-x) ^ 3 = -(x ^ 3) := Odd.neg_pow ⟨1, by ring⟩ x
  have hneg3 : 1 - (-x) ^ 3 ≠ 0 := by rwa [hpow, sub_neg_eq_add]
  have hp_pos := pfd3_eq hω hx3m
  have hp_neg := pfd3_eq hω hneg3
  rw [hpow, sub_neg_eq_add, show 1 - -x = 1 + x by ring,
    show 1 - ω ^ 2 * -x = 1 + ω ^ 2 * x by ring,
    show 1 + ω * -x = 1 - ω * x by ring] at hp_neg
  have hsum : 6 * x / (1 - x ^ 6) = 3 * x / (1 - x ^ 3) - (3 * (-x)) / (1 + x ^ 3) := by
    apply mul_right_cancel₀ hx6
    have h6 : 1 - x ^ 6 = (1 - x ^ 3) * (1 + x ^ 3) := by ring
    rw [div_mul_cancel₀ _ hx6, h6, sub_mul,
      show 3 * x / (1 - x ^ 3) * ((1 - x ^ 3) * (1 + x ^ 3)) =
        (3 * x / (1 - x ^ 3) * (1 - x ^ 3)) * (1 + x ^ 3) by ring,
      div_mul_cancel₀ _ hx3m,
      show 3 * -x / (1 + x ^ 3) * ((1 - x ^ 3) * (1 + x ^ 3)) =
        (3 * -x / (1 + x ^ 3) * (1 + x ^ 3)) * (1 - x ^ 3) by ring,
      div_mul_cancel₀ _ hx3p]
    ring
  rw [hsum, hp_pos, hp_neg]
  ring

private lemma three_div_one_sub_cube {K : Type*} [Field K] {ω x : K} (hω : 1 - ω + ω ^ 2 = 0)
    (hx3 : 1 - x ^ 3 ≠ 0) :
    3 / (1 - x ^ 3) = 1 / (1 - x) + 1 / (1 - ω ^ 2 * x) + 1 / (1 + ω * x) := by
  obtain ⟨hx1, hwp, hw2m, hx3_eq⟩ := three_factors_of_one_sub_cube hω hx3
  refine eq_of_clear_three hx1 hw2m hwp ?_
  have h3_eq : (1 - x) * (1 - ω ^ 2 * x) * (1 + ω * x) = 1 - x ^ 3 := by
    rw [hx3_eq]; ring
  rw [h3_eq, div_mul_cancel₀ _ hx3]
  linear_combination (2 * x + ω * x ^ 2) * hω

/-- Step `(i)` of the odd-order reduction: for $N > 0$, a primitive $(3(2N - 1))$-th root of
unity $q$ in a field `K`, and $\omega = -q^{2(2N - 1)}$,
$6 q^{2N - 1} \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} =
\omega^2 (A_1 - A_4 - \omega (A_3 - A_6) + \omega^2 (A_5 - A_2))$. -/
theorem odd_case_step_one {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    let A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
    let A₂ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k)
    let A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
    let A₄ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)
    let A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
    let A₆ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)
    6 * q ^ (2 * N - 1) * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) =
      ω ^ 2 * (A₁ - A₄ - ω * (A₃ - A₆) + ω ^ 2 * (A₅ - A₂)) := by
  dsimp only
  set ω : K := -q ^ (2 * (2 * N - 1))
  obtain ⟨hω_sq, _, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have hsum : 6 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) =
      (∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)) -
        (∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)) -
        ω * ((∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)) -
          ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)) +
        ω ^ 2 * ((∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)) -
          ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k)) := by
    rw [Finset.mul_sum]
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
        6 * (q ^ k / (1 - q ^ (6 * k))) =
          1 / (1 - q ^ k) - ω * (1 / (1 - ω ^ 2 * q ^ k)) +
            ω ^ 2 * (1 / (1 + ω * q ^ k)) - 1 / (1 + q ^ k) +
            ω * (1 / (1 + ω ^ 2 * q ^ k)) - ω ^ 2 * (1 / (1 - ω * q ^ k)) := by
      have hp := pfd6_eq hω_cyclo (pow_six_mul_ne_one hq hk)
      rw [show q ^ (6 * k) = (q ^ k) ^ 6 by rw [← pow_mul, mul_comm], ← mul_div_assoc, hp]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [← hω_sq, show 6 * ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) =
    ω ^ 2 * (6 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k))) by ring, hsum]

/-- Step `(ii)` of the odd-order reduction: for $N > 0$, a primitive $(3(2N - 1))$-th root of
unity $q$ in a field `K`, and $\omega = -q^{2(2N - 1)}$,
$6 \sum_{k=1}^{N-1} \frac{q^{2k}}{1 - q^{6k}} =
A_1 + A_4 - \omega (A_2 + A_5) + \omega^2 (A_3 + A_6)$. -/
theorem odd_case_step_two {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    let A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
    let A₂ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k)
    let A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
    let A₄ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)
    let A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
    let A₆ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)
    6 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) =
      A₁ + A₄ - ω * (A₂ + A₅) + ω ^ 2 * (A₃ + A₆) := by
  dsimp only
  set ω : K := -q ^ (2 * (2 * N - 1))
  obtain ⟨_, _, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have htwo_sq {y : K} (h1 : 1 - y ≠ 0) (h2 : 1 + y ≠ 0) :
      2 * (1 / (1 - y ^ 2)) = 1 / (1 - y) + 1 / (1 + y) := by
    rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
    field_simp
    ring
  rw [Finset.mul_sum]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
      6 * (q ^ (2 * k) / (1 - q ^ (6 * k))) =
        (1 / (1 - q ^ k) + 1 / (1 + q ^ k)) -
          ω * (1 / (1 - ω * q ^ k) + 1 / (1 + ω * q ^ k)) +
          ω ^ 2 * (1 / (1 - ω ^ 2 * q ^ k) + 1 / (1 + ω ^ 2 * q ^ k)) := by
    set x : K := q ^ k
    have hx6 : 1 - x ^ 6 ≠ 0 := pow_six_mul_ne_one hq hk
    obtain ⟨hx1, hx1p, hwm, hwp, hw2m, hw2p, _, _, _, _⟩ := six_linear_factors_ne_zero hω_cyclo hx6
    obtain ⟨_, _, hf3, _⟩ := one_sub_pow_six_eq_factors (x := x) hω_cyclo
    have hx2_cube : 1 - (x ^ 2) ^ 3 ≠ 0 := by rwa [show (x ^ 2) ^ 3 = x ^ 6 by ring]
    have hp := pfd3_eq hω_cyclo hx2_cube
    have h6eq : 6 * (q ^ (2 * k) / (1 - q ^ (6 * k))) = 2 * (3 * x ^ 2 / (1 - (x ^ 2) ^ 3)) := by
      rw [show q ^ (2 * k) = x ^ 2 by simp only [x, ← pow_mul, mul_comm],
        show q ^ (6 * k) = (x ^ 2) ^ 3 by
          rw [show (x ^ 2) ^ 3 = x ^ 6 by ring]
          simp only [x, ← pow_mul, mul_comm]]
      ring
    have hw_sq_x : 1 - ω ^ 2 * x ^ 2 = 1 - (ω * x) ^ 2 := by ring
    have hw2_sq_x : 1 + ω * x ^ 2 = 1 - (ω ^ 2 * x) ^ 2 := by rw [← hf3]; ring
    rw [h6eq, hp, hw_sq_x, hw2_sq_x,
      show 2 * (1 / (1 - x ^ 2) - ω / (1 - (ω * x) ^ 2) + ω ^ 2 / (1 - (ω ^ 2 * x) ^ 2)) =
        2 * (1 / (1 - x ^ 2)) - ω * (2 * (1 / (1 - (ω * x) ^ 2))) +
          ω ^ 2 * (2 * (1 / (1 - (ω ^ 2 * x) ^ 2))) by ring,
      htwo_sq hx1 hx1p, htwo_sq hwm hwp, htwo_sq hw2m hw2p]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma sum_Icc_three_mul_sub_two_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ j ∈ Finset.Icc 1 (3 * N - 2), f j =
      (∑ k ∈ Finset.Icc 1 N, f (3 * k - 2)) +
        (∑ k ∈ Finset.Icc 1 (N - 1), f (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (N - 1), f (3 * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction d with
  | zero => simp
  | succ d ih =>
    replace ih := ih (by omega : 0 < d + 1)
    have hL1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 3 + 1) f
    have hL2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 2 + 1) f
    have hL3 := Finset.sum_Icc_succ_top (by omega : 1 ≤ 3 * d + 1 + 1) f
    have hR1 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1) (fun k ↦ f (3 * k - 2))
    have hR2 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun k ↦ f (3 * k - 1))
    have hR3 := Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1) (fun k ↦ f (3 * k))
    have hf1 : f (3 * d + 1 + 1) = f (3 * (d + 1) - 1) := congr_arg f (by omega)
    have hf2 : f (3 * d + 2 + 1) = f (3 * (d + 1)) := congr_arg f (by omega)
    have hf3 : f (3 * d + 3 + 1) = f (3 * (d + 1 + 1) - 2) := congr_arg f (by omega)
    have hd_eq : Nat.succ d = d + 1 := rfl
    rw [show 3 * (d + 1 + 1) - 2 = 3 * d + 3 + 1 by omega, hL1, hL2, hL3, hf1, hf2, hf3,
      show 3 * d + 1 = 3 * (d + 1) - 2 by omega, ih, hd_eq,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega, hR1, hR2, hR3]
    abel

private lemma sum_Icc_three_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N : ℕ}
    (hN : 0 < N) :
    ∑ j ∈ Finset.Icc 1 (3 * N - 2), f j =
      (∑ k ∈ Finset.Icc 1 (N - 1), f k) + f (2 * N - 1) +
        (∑ k ∈ Finset.Icc 1 (N - 1), f (2 * N - 1 - k)) +
        ∑ k ∈ Finset.Icc 1 (N - 1), f (2 * N - 1 + k) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (3 * N - 2)) (fun j ↦ j ≤ 2 * N - 1)]
  have hleft_eq : (Finset.Icc 1 (3 * N - 2)).filter (fun j ↦ j ≤ 2 * N - 1) =
      Finset.Icc 1 (2 * N - 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hright : ∑ j ∈ (Finset.Icc 1 (3 * N - 2)).filter (fun j ↦ ¬ j ≤ 2 * N - 1), f j =
      ∑ k ∈ Finset.Icc 1 (N - 1), f (2 * N - 1 + k) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ 2 * N - 1 + k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a _ b _ hab; omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      rcases Finset.mem_Icc.mp hjI with ⟨_, hj3N⟩
      exact ⟨j - (2 * N - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hleft_eq, hright]
  have htop : ∑ j ∈ Finset.Icc 1 (2 * N - 1), f j =
      (∑ j ∈ Finset.Icc 1 (2 * N - 2), f j) + f (2 * N - 1) := by
    simpa [show 2 * N - 2 + 1 = 2 * N - 1 by omega] using
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * N - 2 + 1) f
  have hmid : ∑ j ∈ Finset.Icc 1 (2 * N - 2), f j =
      (∑ k ∈ Finset.Icc 1 (N - 1), f k) + ∑ k ∈ Finset.Icc 1 (N - 1), f (2 * N - 1 - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * N - 2)) (fun j ↦ j ≤ N - 1)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · symm
      refine Finset.sum_bij (fun k _ ↦ 2 * N - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro a ha b hb hab
        have := (Finset.mem_Icc.mp ha).2
        have := (Finset.mem_Icc.mp hb).2
        omega
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
        rcases Finset.mem_Icc.mp hjI with ⟨_, hj2N⟩
        exact ⟨2 * N - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
  rw [htop, hmid]
  abel

private lemma sum_Icc_two_mul_sub_one_reflect_upper {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {N : ℕ} (hN : 0 < N) :
    ∑ j ∈ Finset.Icc 1 (2 * N - 1), f j =
      (∑ k ∈ Finset.Icc 1 (N - 1), f k) + ∑ k ∈ Finset.Icc 1 N, f (2 * N - k) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * N - 1)) (fun j ↦ j ≤ N - 1)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · symm
    refine Finset.sum_bij (fun k _ ↦ 2 * N - k) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha b hb hab
      have := (Finset.mem_Icc.mp ha).2
      have := (Finset.mem_Icc.mp hb).2
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      rcases Finset.mem_Icc.mp hjI with ⟨_, hj2N⟩
      exact ⟨2 * N - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl

/-- Step `(iii)` of the odd-order reduction: for $N > 0$, a primitive $(3(2N - 1))$-th root of
unity $q$ in a field `K`, and $\omega = -q^{2(2N - 1)}$,
$6 \sum_{k=1}^N \frac{1}{1 - q^{3k - 2}} =
2 A_1 + 2 A_3 - 4 A_5 + 6 N + \omega - 2 + (2N - 1)(\omega^2 - 1)$. -/
theorem odd_case_step_three {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    let A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
    let A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
    let A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
    6 * ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
      2 * A₁ + 2 * A₃ - 4 * A₅ + 6 * (N : K) + ω - 2 + (2 * (N : K) - 1) * (ω ^ 2 - 1) := by
  dsimp only
  set m : ℕ := 2 * N - 1
  set ω : K := -q ^ (2 * m)
  have hm : 0 < m := by omega
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_isPrimitiveRoot hm hq
  obtain ⟨hω_sq, hω_cube, hω_add_one, hω_cyclo, hω_sq_ne⟩ := odd_omega_props hN hq
  set A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
  set A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
  set A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
  set S₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (3 * k - 1))
  set S₂ : K := ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2))
  set S₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (3 * k))
  have hpart_mod3 := sum_Icc_three_mul_sub_two_split (fun j ↦ (1 : K) / (1 - q ^ j)) hN
  have hpart_blk := sum_Icc_three_blocks (fun j ↦ (1 : K) / (1 - q ^ j)) hN
  have hinv_add_one {u v : K} (hu : 1 - u ≠ 0) (hv : 1 + v ≠ 0) (huv : u * v = -1) :
      1 / (1 - u) = 1 - 1 / (1 + v) := by
    field_simp [hu, hv]
    linear_combination huv
  have hmid_zero : 1 / (1 - q ^ m) = 1 - 1 / (1 + ω) := by
    refine hinv_add_one (by rwa [← hω_sq]) hω_add_one ?_
    rw [← hω_sq, ← pow_succ, hω_cube]
  have hmid_sum : ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (m - k)) = (N - 1 : ℕ) - A₅ := by
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (N - 1)) :
        1 / (1 - q ^ (m - k)) = 1 - 1 / (1 + ω * q ^ k) := by
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      have hu : 1 - q ^ (m - k) ≠ 0 :=
        sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      obtain ⟨_, _, _, hwp, _, _, _, _, _, _⟩ :=
        six_linear_factors_ne_zero hω_cyclo (pow_six_mul_ne_one hq hk)
      refine hinv_add_one hu hwp ?_
      calc
        q ^ (m - k) * (ω * q ^ k) = (q ^ (m - k) * q ^ k) * ω := by ring
        _ = q ^ m * ω := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ = -1 := by rw [← hω_sq, ← pow_succ, hω_cube]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, show N - 1 + 1 - 1 = N - 1 by omega, nsmul_one]
  have hupper_sum : ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (m + k)) = A₃ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, ← hω_sq]
  have hS3 : 3 * S₃ = A₁ + A₃ + A₅ := by
    dsimp only [S₃, A₁, A₃, A₅]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, hx3m, _⟩ :=
      six_linear_factors_ne_zero hω_cyclo (pow_six_mul_ne_one hq hk)
    rw [show q ^ (3 * k) = (q ^ k) ^ 3 by rw [← pow_mul, mul_comm],
      show 3 * (1 / (1 - (q ^ k) ^ 3)) = 3 / (1 - (q ^ k) ^ 3) by ring,
      three_div_one_sub_cube hω_cyclo hx3m]
  have h3_inv_ω : 3 * (1 / (1 + ω)) = 2 - ω := by
    rw [mul_one_div, div_eq_iff hω_add_one]
    linear_combination hω_cyclo
  have hcast_N1 : ((N - 1 : ℕ) : K) = (N : K) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hrel1 : 3 * (S₁ + S₂) = 2 * A₁ + 2 * A₃ - 4 * A₅ + 3 * (N : K) - (2 - ω) := by
    have hblk_eq : S₂ + S₁ + S₃ =
        A₁ + (1 - 1 / (1 + ω)) + (((N : K) - 1) - A₅) + A₃ := by
      have := hpart_mod3.symm.trans hpart_blk
      change S₂ + S₁ + S₃ = A₁ + 1 / (1 - q ^ m) +
        (∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (m - k))) +
        ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ (m + k)) at this
      rw [hmid_zero, hmid_sum, hcast_N1, hupper_sum] at this
      exact this
    linear_combination 3 * hblk_eq - hS3 - h3_inv_ω
  have hexplicit : 3 * ∑ j ∈ Finset.Icc 1 m, 1 / (1 - q ^ (3 * j - 1)) =
      (2 * (N : K) - 1) * (1 - ω ^ 2) := by
    have hex := sum_inv_one_sub_pow_three_mul_sub_one h3 hm hq
    have hex' : ∑ j ∈ Finset.Icc 1 m, 1 / (1 - q ^ (3 * j - 1)) =
        (m : K) / 3 * (1 - q ^ m) := by
      simpa only [one_div] using hex.1.trans hex.2
    have hcast_m : (m : K) = 2 * (N : K) - 1 := by
      rw [show m = 2 * N - 1 from rfl, Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
    rw [hex', hcast_m, ← hω_sq,
      show 3 * ((2 * (N : K) - 1) / 3 * (1 - ω ^ 2)) =
        3 * ((2 * (N : K) - 1) / 3) * (1 - ω ^ 2) by ring,
      mul_div_cancel₀ _ h3]
  have hsplit_m : ∑ j ∈ Finset.Icc 1 m, 1 / (1 - q ^ (3 * j - 1)) = S₁ + (N : K) - S₂ := by
    rw [sum_Icc_two_mul_sub_one_reflect_upper (fun j ↦ (1 : K) / (1 - q ^ (3 * j - 1))) hN]
    have htail : ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * (2 * N - k) - 1)) = (N : K) - S₂ := by
      have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
          1 / (1 - q ^ (3 * (2 * N - k) - 1)) = 1 - 1 / (1 - q ^ (3 * k - 2)) := by
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
        have hu : 1 - q ^ (3 * (2 * N - k) - 1) ≠ 0 :=
          sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
        have hv : 1 - q ^ (3 * k - 2) ≠ 0 :=
          sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
        have huv : q ^ (3 * (2 * N - k) - 1) * q ^ (3 * k - 2) = 1 := by
          rw [← pow_add, show 3 * (2 * N - k) - 1 + (3 * k - 2) = 3 * m by omega, hq.pow_eq_one]
        field_simp [hu, hv]
        linear_combination -huv
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_one]
    rw [htail]
    ring
  rw [hsplit_m] at hexplicit
  linear_combination hrel1 - hexplicit

/-- For any positive integer $N$ and primitive $(3(2N - 1))$-th root of unity $q$ in a field `K`
of characteristic not $2$, setting $\omega = -q^{2(2N - 1)}$,
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^{N-1} \frac{q^{2k}}{1 - q^{6k}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k - 2}} = -\frac{N}{3}(1 + \omega)$. -/
theorem odd_case_lemma_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {N : ℕ} (hN : 0 < N)
    {q : K} (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
        ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) -
        ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
      -(N : K) / 3 * (1 + ω) := by
  dsimp only
  set ω : K := -q ^ (2 * (2 * N - 1))
  have h3 : (3 : K) ≠ 0 := three_ne_zero_of_isPrimitiveRoot (by omega : 0 < 2 * N - 1) hq
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  obtain ⟨hω_sq, _, _, hω_cyclo, _⟩ := odd_omega_props hN hq
  have hs1 := odd_case_step_one hN hq
  have hs2 := odd_case_step_two hN hq
  have hs3 := odd_case_step_three hN hq
  have hodd2 := odd_case_odd2_field hN hq
  dsimp only at hs1 hs2 hs3 hodd2
  rw [← hω_sq] at hs1
  set A₁ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - q ^ k)
  set A₂ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω * q ^ k)
  set A₃ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 - ω ^ 2 * q ^ k)
  set A₄ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + q ^ k)
  set A₅ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω * q ^ k)
  set A₆ : K := ∑ k ∈ Finset.Icc 1 (N - 1), 1 / (1 + ω ^ 2 * q ^ k)
  set L : K := ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
    ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) -
    ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2))
  have h6_rel : 6 * (L - (-(N : K) / 3 * (1 + ω))) = 0 := by
    have hdiv3 : 6 * (-(N : K) / 3 * (1 + ω)) = -2 * (N : K) * (1 + ω) := by
      field_simp [h3]
      ring
    have hexp : 6 * L - 6 * (-(N : K) / 3 * (1 + ω)) =
        6 * ω ^ 2 * (∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k))) +
          6 * (∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k))) -
          6 * (∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2))) +
          2 * (N : K) * (1 + ω) := by
      rw [hdiv3]; dsimp only [L]; ring
    rw [mul_sub, hexp, hs1, hs2, hs3]
    linear_combination (ω - 2) * hodd2 +
      (1 - 2 * (N : K) + A₁ - (ω + ω ^ 2) * A₂ - ω * A₃ - A₄ + (ω + ω ^ 2) * A₅ +
        (2 + ω) * A₆) * hω_cyclo
  exact sub_eq_zero.mp ((mul_eq_zero.mp h6_rel).resolve_left h6)

/-- Complex specialization of the odd-order root-of-unity sum identity: for $N > 0$, a complex
primitive $(3(2N - 1))$-th root of unity $q$, and $\omega = -q^{2(2N - 1)}$,
$\omega^2 \sum_{k=1}^{N-1} \frac{q^k}{1 - q^{6k}} + \sum_{k=1}^{N-1} \frac{q^{2k}}{1 - q^{6k}} -
\sum_{k=1}^N \frac{1}{1 - q^{3k - 2}} = -\frac{N}{3}(1 + \omega)$. -/
theorem odd_case_lemma_complex {N : ℕ} (hN : 0 < N) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) :
    let ω : ℂ := -q ^ (2 * (2 * N - 1))
    ω ^ 2 * ∑ k ∈ Finset.Icc 1 (N - 1), q ^ k / (1 - q ^ (6 * k)) +
        ∑ k ∈ Finset.Icc 1 (N - 1), q ^ (2 * k) / (1 - q ^ (6 * k)) -
        ∑ k ∈ Finset.Icc 1 N, 1 / (1 - q ^ (3 * k - 2)) =
      -(N : ℂ) / 3 * (1 + ω) :=
  odd_case_lemma_field two_ne_zero hN hq

end OddStepsAndMainLemma

end Papers.arxiv_2406_12332
