module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07509.Foundations
public import Papers.arxiv_2401_07509.Operators

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral Representations for the First Discrete Appell Function `ℱ₃⁽¹⁾`

This module formalizes Section 2.2 (Theorem 2.2, eqs. (2.13)–(2.19) / `\label{1.18}`) of Dwivedi
and Sahai (`arXiv:2401.07509`, 2024-01-15), establishing
all seven integral representations of `ℱ₃⁽¹⁾`:

1. **Simplex double Beta integral (`\label{1.18}`, eq. (2.13))**:
   `ℱ₃⁽¹⁾ = (Γ(c) / (Γ(b₁) Γ(b₂) Γ(c - b₁ - b₂))) *`
   `∫∫_{simplex2D} u^{b₁-1} v^{b₂-1} (1-u-v)^{c-b₁-b₂-1} ₁ℱ₀(a₁; -; t₁, k₁, u x)`
   `₁ℱ₀(a₂; -; t₂, k₂, v y) du dv`
   for `0 < b₁.re`, `0 < b₂.re`, `0 < (c - b₁ - b₂).re` in the terminating discrete regime.
2. **Four Gamma–Laplace integrals in `a₁, a₂, b₁, b₂` (`\label{3.9}`, eqs.
   (2.14)–(2.17))**: using Gauss's Pochhammer multiplication identity (eq. (1.6))
   and Euler's Gamma integral `Γ(a + m) = ∫₀^∞ e^{-u} u^{a + m - 1} du`, expressing `ℱ₃⁽¹⁾` as
   Laplace-type integrals of Kampé de Fériet functions `F^{0: k₁+1, k₂+2}_{1:0,0}` and
   `F^{0: k₁+2, k₂+1}_{1:0,0}` (note: the compiled TeX has two typographical superscripts `1`
   instead of `0` in the `b₂` and `-t₂` display formulas, while the actual upper joint parameter
   list is empty `-`; our Kampé de Fériet arguments match the empty `-` list).
3. **Two Gamma–Laplace integrals in `-t₁, -t₂` (eqs. (2.18)–(2.19))**: for `0 < (-t₁).re`
   (resp. `0 < (-t₂).re`), holding when the `m`-series (resp. `n`-series) terminates via a
   nonpositive-integer parameter `a₁ = -M₁ : ℕ` (resp. `a₂ = -M₂ : ℕ`).

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `discreteF3First_eq_simplex_integral`: Theorem 2.2, eq. (2.13).
* `discreteF3First_eq_laplace_a1`: Theorem 2.2, eq. (2.14).
* `discreteF3First_eq_laplace_a2`: Theorem 2.2, eq. (2.15).
* `discreteF3First_eq_laplace_b1`: Theorem 2.2, eq. (2.16) (`b₁`-integral).
* `discreteF3First_eq_laplace_b2`: Theorem 2.2, eq. (2.17) (`b₂`-integral).
* `discreteF3First_eq_laplace_neg_t1`: Theorem 2.2, eq. (2.18) (`-t₁`-integral).
* `discreteF3First_eq_laplace_neg_t2`: Theorem 2.2, eq. (2.19) (`-t₂`-integral).

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 2.2, Theorem 2.2 (`\label{t7}`, eqs. (2.13)–(2.19)): all seven integral representations
    (`discreteF3First_eq_simplex_integral`, `discreteF3First_eq_laplace_a1`,
    `discreteF3First_eq_laplace_a2`, `discreteF3First_eq_laplace_b1`,
    `discreteF3First_eq_laplace_b2`, `discreteF3First_eq_laplace_neg_t1`,
    `discreteF3First_eq_laplace_neg_t2`).

## Formalization Notes

None (the terminating parameters `t₁, t₂ ∈ ℕ` or `a₁, a₂ ∈ -ℕ` reflect the Section 2 convergence
erratum documented in `Foundations.lean` and `README.md#formalization-notes`, and
`Re(b₁), Re(b₂), Re(c-b₁-b₂) > 0`
and `Re(a₁), Re(a₂), Re(-t₁), Re(-t₂) > 0` are the standard convergence conditions for Euler's
Beta and Gamma integrals).
-/

public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2401_07509

/-! ### Helper: Parameter Lists for Kampé de Fériet Integrands -/

/-- The `k`-tuple `[(-t + 0)/k, (-t + 1)/k, ..., (-t + k - 1)/k]` appearing in Gauss's
Pochhammer multiplication identity and the Laplace integral representations. -/
def shiftedDivList (t : ℂ) (k : ℕ) : List ℂ :=
  (List.range k).map fun (i : ℕ) ↦ (-t + (i : ℂ)) / (k : ℂ)

private lemma prod_map_list_range (f : ℕ → ℂ) (k : ℕ) :
    ((List.range k).map f).prod = ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Finset.prod_range_succ, ih]

theorem prod_map_poch_shiftedDivList (t : ℂ) (k m : ℕ) :
    ((shiftedDivList t k).map fun a ↦ poch a m).prod =
      ∏ i ∈ Finset.range k, poch ((-t + (i : ℂ)) / (k : ℂ)) m := by
  rw [shiftedDivList, List.map_map]
  exact prod_map_list_range _ k

/-- Relating `(k : ℂ)^{m k} * ∏_{i < k} ((-t + i) / k)_m` to `(-t)_{m k}` in `(-k)^k` form:
`((-k)^k)^m * ((shiftedDivList t k).map (poch · m)).prod = (-1)^{m k} * (-t)_{m k}` for `k ≠ 0`. -/
theorem neg_nat_pow_mul_prod_shiftedDivList (t : ℂ) (k m : ℕ) (hk : k ≠ 0) :
    ((-(k : ℂ)) ^ k) ^ m * ((shiftedDivList t k).map fun a ↦ poch a m).prod =
      (-1 : ℂ) ^ (m * k) * poch (-t) (m * k) := by
  rw [prod_map_poch_shiftedDivList, poch_mul_eq_prod (-t) m k hk]
  rw [show (-(k : ℂ)) = (-1 : ℂ) * (k : ℂ) by ring, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm k m]
  ring

/-- When `t = N : ℕ` and `k ≠ 0`, `((shiftedDivList N k).map (poch · m)).prod = 0`
for `N < m * k`. -/
theorem prod_shiftedDivList_eq_zero_of_lt (N k m : ℕ) (hk : k ≠ 0) (h : N < m * k) :
    ((shiftedDivList (N : ℂ) k).map fun a ↦ poch a m).prod = 0 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hpow : (k : ℂ) ^ (m * k) ≠ 0 := pow_ne_zero _ hkC
  have hmul := poch_mul_eq_prod (-(N : ℂ)) m k hk
  rw [poch_neg_nat_mul_eq_zero h, ← prod_map_poch_shiftedDivList] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_left hpow

/-! ### 1. Simplex Double Beta Integral Representation -/

/-- Double Beta integral representation of `ℱ₃⁽¹⁾` over the unit simplex `simplex2D`
(`u > 0, v > 0, u + v < 1`) for `0 < b₁.re`, `0 < b₂.re`, `0 < (c - b₁ - b₂).re`, in the
terminating discrete regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_eq_simplex_integral
    {a₁ a₂ b₁ b₂ c x y : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂)) *
        ∫ p : ℝ × ℝ in simplex2D,
          (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
            ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
            discrete1F0 a₁ (N₁ : ℂ) k₁ ((p.1 : ℂ) * x) *
            discrete1F0 a₂ (N₂ : ℂ) k₂ ((p.2 : ℂ) * y) := by
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  have hint_expand : ∀ p ∈ simplex2D,
      (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
        ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
        discrete1F0 a₁ (N₁ : ℂ) k₁ ((p.1 : ℂ) * x) *
        discrete1F0 a₂ (N₂ : ℂ) k₂ ((p.2 : ℂ) * y) =
      ∑ q ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (poch a₁ q.1 * poch a₂ q.2 * (-1 : ℂ) ^ (q.1 * k₁) * poch (-(N₁ : ℂ)) (q.1 * k₁) *
          (-1 : ℂ) ^ (q.2 * k₂) * poch (-(N₂ : ℂ)) (q.2 * k₂) /
            ((q.1 ! : ℂ) * (q.2 ! : ℂ)) * x ^ q.1 * y ^ q.2) *
          ((p.1 : ℂ) ^ (b₁ + (q.1 : ℂ) - 1) * (p.2 : ℂ) ^ (b₂ + (q.2 : ℂ) - 1) *
            ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1)) := by
    intro p hp
    rw [discrete1F0_eq_sum_of_nat a₁ N₁ k₁ hk₁, discrete1F0_eq_sum_of_nat a₂ N₂ k₂ hk₂,
      Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
    have hp2 : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.2.1.ne'
    have hpow1 : (p.1 : ℂ) ^ (b₁ - 1) * (p.1 : ℂ) ^ m = (p.1 : ℂ) ^ (b₁ + (m : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hp1]
      congr 1; ring
    have hpow2 : (p.2 : ℂ) ^ (b₂ - 1) * (p.2 : ℂ) ^ n = (p.2 : ℂ) ^ (b₂ + (n : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hp2]
      congr 1; ring
    simp only [discrete1F0Term_def, mul_pow]
    calc
      (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
          ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) *
          (poch a₁ m * (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) / (m ! : ℂ) *
            ((p.1 : ℂ) ^ m * x ^ m)) *
          (poch a₂ n * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) / (n ! : ℂ) *
            ((p.2 : ℂ) ^ n * y ^ n))
          = (poch a₁ m * poch a₂ n * (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) / ((m ! : ℂ) * (n ! : ℂ)) *
              x ^ m * y ^ n) *
            (((p.1 : ℂ) ^ (b₁ - 1) * (p.1 : ℂ) ^ m) * ((p.2 : ℂ) ^ (b₂ - 1) * (p.2 : ℂ) ^ n) *
              ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1)) := by ring
      _ = _ := by rw [hpow1, hpow2]
  rw [setIntegral_congr_fun measurableSet_simplex2D hint_expand]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc,
      mul_comm (Complex.Gamma c / _), mul_assoc,
      simplexBeta_poch_ratio hb₁ hb₂ hcb m n]
    simp only [discreteF3FirstTerm_def]
    ring
  · intro ⟨m, n⟩ _
    have hb₁m : 0 < (b₁ + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hb₂n : 0 < (b₂ + (n : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (integrableOn_simplex2D_beta hb₁m hb₂n hcb).const_mul _

/-! ### 2. Laplace–Gamma Integrals in `a₁, a₂, b₁, b₂` -/

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `a₁` for `0 < a₁.re`, in the
terminating discrete regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_eq_laplace_a1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (ha₁ : 0 < a₁.re)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma a₁)⁻¹ *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
            kampeDeFeriet [] (b₁ :: shiftedDivList (N₁ : ℂ) k₁)
              (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  have hΓa₁ : Complex.Gamma a₁ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha₁
  rw [discreteF3First_eq_sum_of_nat _ _ _ _ _ N₁ N₂ k₁ k₂ hk₁ hk₂]
  have hkampe : ∀ u : ℝ,
      kampeDeFeriet [] (b₁ :: shiftedDivList (N₁ : ℂ) k₁)
        (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
        ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
            (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) *
          (u : ℂ) ^ p.1 := by
    intro u
    rw [kampeDeFeriet_def]
    rw [tsum_eq_sum (s := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1))]
    · refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      simp only [kampeDeFerietTerm_def, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        one_mul, mul_one]
      have hm1 := neg_nat_pow_mul_prod_shiftedDivList (N₁ : ℂ) k₁ m hk₁
      have hn2 := neg_nat_pow_mul_prod_shiftedDivList (N₂ : ℂ) k₂ n hk₂
      rw [show ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ^ m =
            ((-(k₁ : ℂ)) ^ k₁) ^ m * (u : ℂ) ^ m * x ^ m by rw [mul_pow, mul_pow],
          show ((-(k₂ : ℂ)) ^ k₂ * y) ^ n =
            ((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n by rw [mul_pow]]
      calc
        poch b₁ m * ((shiftedDivList (N₁ : ℂ) k₁).map fun a ↦ poch a m).prod *
            (poch a₂ n * (poch b₂ n * ((shiftedDivList (N₂ : ℂ) k₂).map fun a ↦ poch a n).prod)) /
            poch c (m + n) *
            (((-(k₁ : ℂ)) ^ k₁) ^ m * (u : ℂ) ^ m * x ^ m * (((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n) /
              ((m ! : ℂ) * (n ! : ℂ)))
            = poch a₂ n * poch b₁ m * poch b₂ n *
                (((-(k₁ : ℂ)) ^ k₁) ^ m *
                  ((shiftedDivList (N₁ : ℂ) k₁).map fun a ↦ poch a m).prod) *
                (((-(k₂ : ℂ)) ^ k₂) ^ n *
                  ((shiftedDivList (N₂ : ℂ) k₂).map fun a ↦ poch a n).prod) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n * (u : ℂ) ^ m := by ring
        _ = _ := by rw [hm1, hn2]; ring
    · rintro ⟨m, n⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      simp only [kampeDeFerietTerm_def, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        one_mul, mul_one]
      rcases hp with hm | hn
      · have hlt : N₁ < m * k₁ := by nlinarith [Nat.pos_of_ne_zero hk₁]
        simp [prod_shiftedDivList_eq_zero_of_lt N₁ k₁ m hk₁ hlt]
      · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
        simp [prod_shiftedDivList_eq_zero_of_lt N₂ k₂ n hk₂ hlt]
  have hint_expand : ∀ u ∈ Set.Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
        kampeDeFeriet [] (b₁ :: shiftedDivList (N₁ : ℂ) k₁)
          (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
          ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * poch (-(N₁ : ℂ)) (p.1 * k₁) *
          (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
            (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) *
          ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ + (p.1 : ℂ) - 1)) := by
    intro u hu
    rw [hkampe u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
    have hpow : (u : ℂ) ^ (a₁ - 1) * (u : ℂ) ^ m = (u : ℂ) ^ (a₁ + (m : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ huC]
      congr 1; ring
    calc
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a₁ - 1) *
          (poch a₂ n * poch b₁ m * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
            (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n * (u : ℂ) ^ m)
          = (poch a₂ n * poch b₁ m * poch b₂ n *
              (-1 : ℂ) ^ (m * k₁) * poch (-(N₁ : ℂ)) (m * k₁) *
              (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) *
            ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ (a₁ - 1) * (u : ℂ) ^ m)) := by ring
      _ = _ := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hint_expand, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [integral_const_mul, gammaIntegral_add_nat ha₁ m]
    simp only [discreteF3FirstTerm_def]
    field_simp [hΓa₁]
  · intro ⟨m, n⟩ _
    have ham : 0 < (a₁ + (m : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (integrableOn_gammaIntegrand ham).const_mul _

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `a₂` for `0 < a₂.re`, in the
terminating discrete regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_eq_laplace_a2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (ha₂ : 0 < a₂.re)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma a₂)⁻¹ *
        ∫ v : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a₂ - 1) *
            kampeDeFeriet [] (a₁ :: b₁ :: shiftedDivList (N₁ : ℂ) k₁)
              (b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  have h1 := discreteF3First_eq_laplace_a1 (a₁ := a₂) (a₂ := a₁) (b₁ := b₂) (b₂ := b₁)
    (c := c) (x := y) (y := x) ha₂ N₂ N₁ k₂ k₁ hk₂ hk₁
  have hswap_F : discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₂ a₁ b₂ b₁ c (N₂ : ℂ) (N₁ : ℂ) k₂ k₁ y x := by
    rw [discreteF3First_def, discreteF3First_def]
    refine ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteF3FirstTerm_def, Nat.add_comm]
    ring
  rw [hswap_F, h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  congr 1
  rw [kampeDeFeriet_def, kampeDeFeriet_def]
  refine ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kampeDeFerietTerm_def, List.map_nil,
    List.prod_nil, List.map_cons, List.prod_cons, Nat.add_comm]
  ring

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `b₁` for `0 < b₁.re`, in the
terminating discrete regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_eq_laplace_b1
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hb₁ : 0 < b₁.re)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma b₁)⁻¹ *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet [] (a₁ :: shiftedDivList (N₁ : ℂ) k₁)
              (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  have hsymm : discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First b₁ a₂ a₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
    rw [discreteF3First_def, discreteF3First_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    simp only [discreteF3FirstTerm_def]; ring
  rw [hsymm]
  exact discreteF3First_eq_laplace_a1 hb₁ N₁ N₂ k₁ k₂ hk₁ hk₂

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `b₂` for `0 < b₂.re`, in the
terminating discrete regime `t₁ = N₁ : ℕ`, `t₂ = N₂ : ℕ`, `k₁, k₂ ≠ 0`. -/
theorem discreteF3First_eq_laplace_b2
    {a₁ a₂ b₁ b₂ c x y : ℂ} (hb₂ : 0 < b₂.re)
    (N₁ N₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma b₂)⁻¹ *
        ∫ v : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-v) : ℂ) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet [] (a₁ :: b₁ :: shiftedDivList (N₁ : ℂ) k₁)
              (a₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  have hsymm : discreteF3First a₁ a₂ b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      discreteF3First a₁ b₂ b₁ a₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y := by
    rw [discreteF3First_def, discreteF3First_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    simp only [discreteF3FirstTerm_def]; ring
  rw [hsymm]
  exact discreteF3First_eq_laplace_a2 hb₂ N₁ N₂ k₁ k₂ hk₁ hk₂

/-! ### 3. Laplace–Gamma Integrals in `-t₁` and `-t₂` -/

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `-t₁` for `0 < (-t₁).re`, in the
terminating regime `a₁ = -M₁ : ℕ` and `t₂ = N₂ : ℕ` (`k₂ ≠ 0`). -/
theorem discreteF3First_eq_laplace_neg_t1
    {a₂ b₁ b₂ c t₁ x y : ℂ} (ht₁ : 0 < (-t₁).re)
    (M₁ N₂ k₁ k₂ : ℕ) (hk₂ : k₂ ≠ 0) :
    discreteF3First (-(M₁ : ℂ)) a₂ b₁ b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma (-t₁))⁻¹ *
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t₁ - 1) *
            kampeDeFeriet [] [-(M₁ : ℂ), b₁]
              (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
              ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  have hΓt₁ : Complex.Gamma (-t₁) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ht₁
  have hF_sum : discreteF3First (-(M₁ : ℂ)) a₂ b₁ b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteF3FirstTerm (-(M₁ : ℂ)) a₂ b₁ b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y p := by
    rw [discreteF3First_def]
    refine tsum_eq_sum fun ⟨m, n⟩ hp ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rcases hp with hm | hn
    · simp [discreteF3FirstTerm_def, poch_neg_nat_eq_zero_of_lt (by omega : M₁ < m)]
    · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
      simp [discreteF3FirstTerm_def, poch_neg_nat_mul_eq_zero hlt]
  rw [hF_sum]
  have hkampe : ∀ u : ℝ,
      kampeDeFeriet [] [-(M₁ : ℂ), b₁]
        (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
        ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (poch (-(M₁ : ℂ)) p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
            (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) *
          (u : ℂ) ^ (p.1 * k₁) := by
    intro u
    rw [kampeDeFeriet_def]
    rw [tsum_eq_sum (s := Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1))]
    · refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
      simp only [kampeDeFerietTerm_def, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        one_mul, mul_one]
      have hn2 := neg_nat_pow_mul_prod_shiftedDivList (N₂ : ℂ) k₂ n hk₂
      rw [show ((-(u : ℂ)) ^ k₁ * x) ^ m =
            (-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m by
              rw [mul_pow, neg_eq_neg_one_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
                Nat.mul_comm k₁ m],
          show ((-(k₂ : ℂ)) ^ k₂ * y) ^ n =
            ((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n by rw [mul_pow]]
      calc
        poch (-(M₁ : ℂ)) m * poch b₁ m *
            (poch a₂ n * (poch b₂ n * ((shiftedDivList (N₂ : ℂ) k₂).map fun a ↦ poch a n).prod)) /
            poch c (m + n) *
            ((-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m * (((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n) /
              ((m ! : ℂ) * (n ! : ℂ)))
            = poch (-(M₁ : ℂ)) m * poch a₂ n * poch b₁ m * poch b₂ n * (-1 : ℂ) ^ (m * k₁) *
                (((-(k₂ : ℂ)) ^ k₂) ^ n *
                  ((shiftedDivList (N₂ : ℂ) k₂).map fun a ↦ poch a n).prod) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) *
                x ^ m * y ^ n * (u : ℂ) ^ (m * k₁) := by
              ring
        _ = _ := by rw [hn2]; ring
    · rintro ⟨m, n⟩ hp
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      simp only [kampeDeFerietTerm_def, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        one_mul, mul_one]
      rcases hp with hm | hn
      · simp [poch_neg_nat_eq_zero_of_lt (by omega : M₁ < m)]
      · have hlt : N₂ < n * k₂ := by nlinarith [Nat.pos_of_ne_zero hk₂]
        simp [prod_shiftedDivList_eq_zero_of_lt N₂ k₂ n hk₂ hlt]
  have hint_expand : ∀ u ∈ Set.Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t₁ - 1) *
        kampeDeFeriet [] [-(M₁ : ℂ), b₁]
          (a₂ :: b₂ :: shiftedDivList (N₂ : ℂ) k₂) [c] [] []
          ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1),
        (poch (-(M₁ : ℂ)) p.1 * poch a₂ p.2 * poch b₁ p.1 * poch b₂ p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * poch (-(N₂ : ℂ)) (p.2 * k₂) /
            (poch c (p.1 + p.2) * (p.1 ! : ℂ) * (p.2 ! : ℂ)) * x ^ p.1 * y ^ p.2) *
          ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t₁ + ((p.1 * k₁ : ℕ) : ℂ) - 1)) := by
    intro u hu
    rw [hkampe u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
    have hpow : (u : ℂ) ^ (-t₁ - 1) * (u : ℂ) ^ (m * k₁) =
        (u : ℂ) ^ (-t₁ + ((m * k₁ : ℕ) : ℂ) - 1) := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ huC]
      congr 1; ring
    calc
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t₁ - 1) *
          (poch (-(M₁ : ℂ)) m * poch a₂ n * poch b₁ m * poch b₂ n *
            (-1 : ℂ) ^ (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
              (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n * (u : ℂ) ^ (m * k₁))
          = (poch (-(M₁ : ℂ)) m * poch a₂ n * poch b₁ m * poch b₂ n *
              (-1 : ℂ) ^ (m * k₁) * (-1 : ℂ) ^ (n * k₂) * poch (-(N₂ : ℂ)) (n * k₂) /
                (poch c (m + n) * (m ! : ℂ) * (n ! : ℂ)) * x ^ m * y ^ n) *
            ((Real.exp (-u) : ℂ) * ((u : ℂ) ^ (-t₁ - 1) * (u : ℂ) ^ (m * k₁))) := by ring
      _ = _ := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hint_expand, integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
    rw [integral_const_mul, gammaIntegral_add_nat ht₁ (m * k₁)]
    simp only [discreteF3FirstTerm_def]
    field_simp [hΓt₁]
  · intro ⟨m, n⟩ _
    have htm : 0 < (-t₁ + ((m * k₁ : ℕ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (m * k₁)]
    exact (integrableOn_gammaIntegrand htm).const_mul _

/-- Gamma–Laplace integral representation of `ℱ₃⁽¹⁾` in `-t₂` for `0 < (-t₂).re`, in the
terminating regime `t₁ = N₁ : ℕ` (`k₁ ≠ 0`) and `a₂ = -M₂ : ℕ`. -/
theorem discreteF3First_eq_laplace_neg_t2
    {a₁ b₁ b₂ c t₂ x y : ℂ} (ht₂ : 0 < (-t₂).re)
    (N₁ M₂ k₁ k₂ : ℕ) (hk₁ : k₁ ≠ 0) :
    discreteF3First a₁ (-(M₂ : ℂ)) b₁ b₂ c (N₁ : ℂ) t₂ k₁ k₂ x y =
      (Complex.Gamma (-t₂))⁻¹ *
        ∫ v : ℝ in Set.Ioi (0 : ℝ),
          (Real.exp (-v) : ℂ) * (v : ℂ) ^ (-t₂ - 1) *
            kampeDeFeriet [] (a₁ :: b₁ :: shiftedDivList (N₁ : ℂ) k₁)
              [-(M₂ : ℂ), b₂] [c] [] []
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ k₂ * y) := by
  have h1 := discreteF3First_eq_laplace_neg_t1 (a₂ := a₁) (b₁ := b₂) (b₂ := b₁)
    (c := c) (t₁ := t₂) (x := y) (y := x) ht₂ M₂ N₁ k₂ k₁ hk₁
  have hswap_F : discreteF3First a₁ (-(M₂ : ℂ)) b₁ b₂ c (N₁ : ℂ) t₂ k₁ k₂ x y =
      discreteF3First (-(M₂ : ℂ)) a₁ b₂ b₁ c t₂ (N₁ : ℂ) k₂ k₁ y x := by
    rw [discreteF3First_def, discreteF3First_def]
    refine ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, discreteF3FirstTerm_def, Nat.add_comm]
    ring
  rw [hswap_F, h1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  congr 1
  rw [kampeDeFeriet_def, kampeDeFeriet_def]
  refine ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm.trans (tsum_congr fun ⟨n, m⟩ ↦ ?_)
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, kampeDeFerietTerm_def, List.map_nil,
    List.prod_nil, List.map_cons, List.prod_cons, Nat.add_comm]
  ring

end Papers.arxiv_2401_07509
