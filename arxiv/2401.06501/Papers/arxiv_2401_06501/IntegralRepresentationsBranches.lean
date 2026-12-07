module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.IntegralRepresentations

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Papers.arxiv_2401_06501.BranchHelpers
import Papers.arxiv_2401_06501.IntegralRepresentationsHelpers

/-!
# Terminating and Analytic Integral-Representation Branches for `ℱ₂⁽¹⁾` and `ℱ₂⁽²⁾`

Extension of `IntegralRepresentations.lean` covering the remaining valid terminating branches
(`a ∈ -ℕ`, `b₁, b₂ ∈ -ℕ`, and mixed `b₁ ∈ -ℕ` / `t₂ ∈ ℕ` or `t₁ ∈ ℕ` / `b₂ ∈ -ℕ`), zero-step
branches (`kᵢ = 0` or `k = 0`), and convergent analytic branches on `‖x‖ + ‖y‖ < 1` for the Euler
Beta and Laplace-Gamma integral representations in Sections 2.2 and 6.1 (`main.tex` lines 190–284
and 660–693), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open MeasureTheory Polynomial

private lemma ascPochhammer_eval_one_eq_fac (m : ℕ) :
    (ascPochhammer ℂ m).eval (1 : ℂ) = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

private lemma ascPochhammer_eval_one_ne_zero (m : ℕ) :
    (ascPochhammer ℂ m).eval (1 : ℂ) ≠ 0 := by
  rw [ascPochhammer_eval_one_eq_fac]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

/-! ### Section 1: Beta Double Integrals on `a ∈ -ℕ` and Convergent Branches -/

/-- Euler Beta double-integral representation for `ℱ₂⁽¹⁾` on `a = -(N : ℂ)` (`main.tex`
lines 190–251) with arbitrary complex `t₁, t₂, x, y` and arbitrary `k₁, k₂ : ℕ`. -/
theorem discreteAppellF2₁_beta_integral_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re)
    (hcb₂ : b₂.re < c₂.re) (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet [-(N : ℂ)] (pochhammerSplitParams t₁ k₁)
              (pochhammerSplitParams t₂ k₂) [] [] []
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (beta_double_integral_sum_eq hb₁ hcb₁ hb₂ hcb₂ N N
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U V ↦ kampeDeFeriet [-(N : ℂ)] (pochhammerSplitParams t₁ k₁)
      (pochhammerSplitParams t₂ k₂) [] [] []
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun u v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat (List.mem_singleton.mpr rfl) (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [-(N : ℂ)] [] [] [] [] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Euler Beta double-integral representation for `ℱ₂⁽¹⁾` on `‖x‖ + ‖y‖ < 1` under the zero-step
or discrete-parameter condition (`ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁`,
`ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂`). -/
theorem discreteAppellF2₁_beta_integral_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re)
    {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet [a] (pochhammerSplitParams t₁ k₁)
              (pochhammerSplitParams t₂ k₂) [] [] []
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  let coeff : ℕ → ℕ → ℂ := fun m n ↦
    discreteAppellF2₁Term a 1 1 1 1 t₁ t₂ k₁ k₂ x y (m, n)
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p.1 p.2‖) :=
    summable_norm_discreteAppellF2₁Term a 1 1 1 1 t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
  rw [discreteAppellF2₁_def]
  symm
  refine (beta_double_integral_tsum_eq hb₁ hcb₁ hb₂ hcb₂ coeff hcoeff
    (fun U V ↦ kampeDeFeriet [a] (pochhammerSplitParams t₁ k₁)
      (pochhammerSplitParams t₂ k₂) [] [] []
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun u v _ _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [a] [] [] [] [] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def]
    dsimp only
    have hpmn : ((ascPochhammer ℂ m).eval 1 * (ascPochhammer ℂ n).eval 1) *
        (((ascPochhammer ℂ m).eval 1)⁻¹ * ((ascPochhammer ℂ n).eval 1)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero m),
        mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero n), mul_one]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      div_eq_mul_inv, mul_inv]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
        (m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
        ((u : ℂ) ^ m * x ^ m * ((v : ℂ) ^ n * y ^ n))) * hpmn
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def, discreteAppellF2₁Term_def]
    dsimp only
    have hpmn : ((ascPochhammer ℂ m).eval 1 * (ascPochhammer ℂ n).eval 1) *
        (((ascPochhammer ℂ m).eval 1)⁻¹ * ((ascPochhammer ℂ n).eval 1)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero m),
        mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero n), mul_one]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂)) *
        ((ascPochhammer ℂ m).eval c₁)⁻¹ * ((ascPochhammer ℂ n).eval c₂)⁻¹ *
        (m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ * x ^ m * y ^ n) * hpmn

/-- Euler Beta double-integral representation for `ℱ₂⁽²⁾` on `a = -(N : ℂ)` (`main.tex`
lines 660–693) with arbitrary complex `t, x, y` and arbitrary `k : ℕ`. -/
theorem discreteAppellF2₂_beta_integral_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re) (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re)
    (x y : ℂ) :
    discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [] [] [] [] []
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t k x y]
  symm
  refine (beta_double_integral_sum_eq hb₁ hcb₁ hb₂ hcb₂ N N
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
      ((m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U V ↦ kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [] [] [] [] []
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * V * y))
    (fun u v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat List.mem_cons_self (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [-(N : ℂ)] [] [] [] [] t k
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Euler Beta double-integral representation for `ℱ₂⁽²⁾` on `‖x‖ + ‖y‖ < 1` under the zero-step
or discrete-parameter condition (`ht : k = 0 ∨ ∃ n : ℕ, t = n`). -/
theorem discreteAppellF2₂_beta_integral_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (hb₁ : 0 < b₁.re) (hcb₁ : b₁.re < c₁.re)
    (hb₂ : 0 < b₂.re) (hcb₂ : b₂.re < c₂.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      (Complex.Gamma c₁ * Complex.Gamma c₂ /
          (Complex.Gamma b₁ * Complex.Gamma b₂ *
            Complex.Gamma (c₁ - b₁) * Complex.Gamma (c₂ - b₂))) *
        ∫ v : ℝ in (0 : ℝ)..1, ∫ u : ℝ in (0 : ℝ)..1,
          (u : ℂ) ^ (b₁ - 1) * (v : ℂ) ^ (b₂ - 1) *
            (1 - (u : ℂ)) ^ (c₁ - b₁ - 1) * (1 - (v : ℂ)) ^ (c₂ - b₂ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams t k) [] [] [] [] []
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  let coeff : ℕ → ℕ → ℂ := fun m n ↦ discreteAppellF2₂Term a 1 1 1 1 t k x y (m, n)
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p.1 p.2‖) :=
    summable_norm_discreteAppellF2₂Term a 1 1 1 1 t k ht hxy
  rw [discreteAppellF2₂_def]
  symm
  refine (beta_double_integral_tsum_eq hb₁ hcb₁ hb₂ hcb₂ coeff hcoeff
    (fun U V ↦ kampeDeFeriet (a :: pochhammerSplitParams t k) [] [] [] [] []
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * V * y))
    (fun u v _ _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [a] [] [] [] [] t k
      ((u : ℂ) * x) ((v : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def]
    dsimp only
    have hpmn : ((ascPochhammer ℂ m).eval 1 * (ascPochhammer ℂ n).eval 1) *
        (((ascPochhammer ℂ m).eval 1)⁻¹ * ((ascPochhammer ℂ n).eval 1)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero m),
        mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero n), mul_one]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow,
      div_eq_mul_inv, mul_inv]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)) *
        (m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ *
        ((u : ℂ) ^ m * x ^ m * ((v : ℂ) ^ n * y ^ n))) * hpmn
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def, discreteAppellF2₂Term_def]
    dsimp only
    have hpmn : ((ascPochhammer ℂ m).eval 1 * (ascPochhammer ℂ n).eval 1) *
        (((ascPochhammer ℂ m).eval 1)⁻¹ * ((ascPochhammer ℂ n).eval 1)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero m),
        mul_inv_cancel₀ (ascPochhammer_eval_one_ne_zero n), mul_one]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ *
        ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t)) *
        ((ascPochhammer ℂ m).eval c₁)⁻¹ * ((ascPochhammer ℂ n).eval c₂)⁻¹ *
        (m.factorial : ℂ)⁻¹ * (n.factorial : ℂ)⁻¹ * x ^ m * y ^ n) * hpmn

/-! ### Section 2: Laplace-Gamma Integrals for `discreteAppellF2₁` (`main.tex` lines 252–284) -/

private lemma discreteAppellF2₁_gamma_integral_a_of_box (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ M N : ℕ) (ha : 0 < a.re) (x y : ℂ)
    (hF : ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p = 0)
    (hK : ∀ u : ℝ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
      kampeDeFerietTerm [] (b₁ :: pochhammerSplitParams t₁ k₁)
        (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
        ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) p = 0) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (b₁ :: pochhammerSplitParams t₁ k₁)
              (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ M N x y hF]
  symm
  refine (gamma_integral_sum_eq ha M N (fun m n ↦ m + n)
    (fun m n ↦ ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [] (b₁ :: pochhammerSplitParams t₁ k₁)
      (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * U * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M N (hK u)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [] [b₁] [b₂] [c₁] [c₂] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow, pow_add]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- First Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `a` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_a_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁)
              (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  refine discreteAppellF2₁_gamma_integral_a_of_box a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂
    k₁ k₂ M N ha x y ?_ ?_
  · rintro p (hm | hn)
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y hm
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ a (-(M : ℂ)) N c₁ c₂ t₁ t₂ k₁ k₂ x y hn
  · rintro u p (hm | hn)
    · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat List.mem_cons_self hm
    · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat List.mem_cons_self hn

/-- Mixed Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `a` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_gamma_integral_a_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁)
              (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  refine discreteAppellF2₁_gamma_integral_a_of_box a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ)
    k₁ k₂ M t₂ ha x y ?_ ?_
  · rintro ⟨m, n⟩ (hm | hn)
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y hm
    · have hlt : t₂ < n * k₂ := lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hk₂)
      simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₂ hlt]
  · rintro u p (hm | hn)
    · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat List.mem_cons_self hm
    · exact kampeDeFerietTerm_eq_zero_of_nat_C (B := _) (C₀ := [b₂]) hk₂ hn

/-- Mixed Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `a` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_a_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁)
              (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  refine discreteAppellF2₁_gamma_integral_a_of_box a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂
    k₁ k₂ t₁ N ha x y ?_ ?_
  · rintro ⟨m, n⟩ (hm | hn)
    · have hlt : t₁ < m * k₁ := lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m hk₁)
      simp [discreteAppellF2₁Term_def, ascPochhammer_neg_natCast_mul_eq_zero hk₁ hlt]
    · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ a b₁ N c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y hn
  · rintro u p (hm | hn)
    · exact kampeDeFerietTerm_eq_zero_of_nat_B (B₀ := [b₁]) hk₁ hm
    · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat List.mem_cons_self hn

/-- First Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `a` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₁_gamma_integral_a_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (ha : 0 < a.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet [] (b₁ :: pochhammerSplitParams t₁ k₁)
              (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.1).eval b₁ * (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ (p.1 + p.2)).eval a.re) := by
    have hs := summable_norm_discreteAppellF2₁Term (a.re : ℂ) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def, ← norm_ascPochhammer_ofReal_pos ha (p.1 + p.2)]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₁_def]
  symm
  refine (gamma_integral_tsum_eq ha (fun p ↦ p.1 + p.2) coeff hcoeff
    (fun U ↦ kampeDeFeriet [] (b₁ :: pochhammerSplitParams t₁ k₁)
      (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * U * y))
    (fun u _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [] [b₁] [b₂] [c₁] [c₂] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow, pow_add]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₁Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₁` on `a = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_b₁_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hb₁ : 0 < b₁.re) (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet [-(N : ℂ)] (pochhammerSplitParams t₁ k₁)
              (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq hb₁ N N (fun m _ ↦ m)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [-(N : ℂ)] (pochhammerSplitParams t₁ k₁)
      (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat (List.mem_singleton.mpr rfl) (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁)]
    refine (kampeDeFerietTerm_split_BC [-(N : ℂ)] [] [b₂] [c₁] [c₂] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) y m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Mixed second Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₁` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_b₁_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hb₁ : 0 < b₁.re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
              (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ hk₁ x y]
  symm
  refine (gamma_integral_sum_eq hb₁ t₁ N (fun m _ ↦ m)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [a] (pochhammerSplitParams (t₁ : ℂ) k₁)
      (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box t₁ N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_nat_B (B₀ := []) hk₁ hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat List.mem_cons_self hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁)]
    refine (kampeDeFerietTerm_split_BC [a] [] [-(N : ℂ)] [c₁] [c₂] (t₁ : ℂ) t₂ k₁ k₂
      ((u : ℂ) * x) y m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₁` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₁_gamma_integral_b₁_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hb₁ : 0 < b₁.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet [a] (pochhammerSplitParams t₁ k₁)
              (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ p.1).eval b₁.re) := by
    have hs := summable_norm_discreteAppellF2₁Term a (b₁.re : ℂ) b₂ c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def, ← norm_ascPochhammer_ofReal_pos hb₁ p.1]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₁_def]
  symm
  refine (gamma_integral_tsum_eq hb₁ (fun p ↦ p.1) coeff hcoeff
    (fun U ↦ kampeDeFeriet [a] (pochhammerSplitParams t₁ k₁)
      (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * U * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁)]
    refine (kampeDeFerietTerm_split_BC [a] [] [b₂] [c₁] [c₂] t₁ t₂ k₁ k₂
      ((u : ℂ) * x) y m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₁Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₂` on `a = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_b₂_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hb₂ : 0 < b₂.re) (x y : ℂ) :
    discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet [-(N : ℂ)] (b₁ :: pochhammerSplitParams t₁ k₁)
              (pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq hb₂ N N (fun _ n ↦ n)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [-(N : ℂ)] (b₁ :: pochhammerSplitParams t₁ k₁)
      (pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat (List.mem_singleton.mpr rfl) (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [-(N : ℂ)] [b₁] [] [c₁] [c₂] t₁ t₂ k₁ k₂
      x ((v : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Mixed third Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₂` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_gamma_integral_b₂_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (hb₂ : 0 < b₂.re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet [a] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁)
              (pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂ x y]
  symm
  refine (gamma_integral_sum_eq hb₂ M t₂ (fun _ n ↦ n)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [a] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁)
      (pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M t₂ fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat List.mem_cons_self hm
      · exact kampeDeFerietTerm_eq_zero_of_nat_C (C₀ := []) hk₂ hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [a] [-(M : ℂ)] [] [c₁] [c₂] t₁ (t₂ : ℂ) k₁ k₂
      x ((v : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `b₂` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₁_gamma_integral_b₂_of_summable (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂)
    (hb₂ : 0 < b₂.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet [a] (b₁ :: pochhammerSplitParams t₁ k₁)
              (pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      ((-1 : ℂ) ^ (p.1 * k₁) * (ascPochhammer ℂ (p.1 * k₁)).eval (-t₁)) *
      ((-1 : ℂ) ^ (p.2 * k₂) * (ascPochhammer ℂ (p.2 * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ p.2).eval b₂.re) := by
    have hs := summable_norm_discreteAppellF2₁Term a b₁ (b₂.re : ℂ) c₁ c₂ t₁ t₂ k₁ k₂ ht₁ ht₂ hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def, ← norm_ascPochhammer_ofReal_pos hb₂ p.2]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₁_def]
  symm
  refine (gamma_integral_tsum_eq hb₂ (fun p ↦ p.2) coeff hcoeff
    (fun V ↦ kampeDeFeriet [a] (b₁ :: pochhammerSplitParams t₁ k₁)
      (pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * V * y))
    (fun v _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
    refine (kampeDeFerietTerm_split_BC [a] [b₁] [] [c₁] [c₂] t₁ t₂ k₁ k₂
      x ((v : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₁Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₁` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_t₁_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₁ : 0 < (-t₁).re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma (-t₁)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (-t₁ - 1) *
            kampeDeFeriet [a] [-(M : ℂ)] (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq ht₁ M N (fun m _ ↦ m * k₁)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ (m * k₁) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-t₂))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [a] [-(M : ℂ)] (-(N : ℂ) :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-U) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat (List.mem_singleton.mpr rfl) hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat List.mem_cons_self hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(u : ℂ)) ^ k₁ * x) ^ m = (-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm k₁ m, show -(u : ℂ) = (-1 : ℂ) * (u : ℂ) by ring, mul_pow]
    have hpow₂ : ((-(k₂ : ℂ)) ^ k₂ * y) ^ n = ((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n := mul_pow _ _ _
    rw [kampeDeFerietTerm_def, hpow, hpow₂]
    dsimp only
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₂ n k₂
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
        (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ (m * k₁) *
        (u : ℂ) ^ (m * k₁) * x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Mixed Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₁` on
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`. -/
theorem discreteAppellF2₁_gamma_integral_t₁_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ) (b₂ c₁ c₂ t₁ : ℂ)
    (t₂ k₁ k₂ : ℕ) (hk₂ : 1 ≤ k₂) (ht₁ : 0 < (-t₁).re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ t₁ (t₂ : ℂ) k₁ k₂ x y =
      (1 / Complex.Gamma (-t₁)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (-t₁ - 1) *
            kampeDeFeriet [a] [-(M : ℂ)] (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
              ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b₁_nat_t₂ a M b₂ c₁ c₂ t₁ t₂ k₁ k₂ hk₂ x y]
  symm
  refine (gamma_integral_sum_eq ht₁ M t₂ (fun m _ ↦ m * k₁)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval b₂ * (-1 : ℂ) ^ (m * k₁) *
      ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-(t₂ : ℂ)))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet [a] [-(M : ℂ)] (b₂ :: pochhammerSplitParams (t₂ : ℂ) k₂) [] [c₁] [c₂]
      ((-U) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M t₂ fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat (List.mem_singleton.mpr rfl) hm
      · exact kampeDeFerietTerm_eq_zero_of_nat_C (B := _) (C₀ := [b₂]) hk₂ hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(u : ℂ)) ^ k₁ * x) ^ m = (-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm k₁ m, show -(u : ℂ) = (-1 : ℂ) * (u : ℂ) by ring, mul_pow]
    have hpow₂ : ((-(k₂ : ℂ)) ^ k₂ * y) ^ n = ((-(k₂ : ℂ)) ^ k₂) ^ n * y ^ n := mul_pow _ _ _
    rw [kampeDeFerietTerm_def, hpow, hpow₂]
    dsimp only
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams (t₂ : ℂ) n k₂
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
        (ascPochhammer ℂ n).eval b₂ * (-1 : ℂ) ^ (m * k₁) * (u : ℂ) ^ (m * k₁) * x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₁` on `‖x‖ + ‖y‖ < 1` in the
zero-step branch `k₁ = 0`. -/
theorem discreteAppellF2₁_gamma_integral_t₁_of_zero_step (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₂ : ℕ)
    (ht₁ : 0 < (-t₁).re) (ht₂ : k₂ = 0 ∨ ∃ n₂ : ℕ, t₂ = n₂) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ 0 k₂ x y =
      (1 / Complex.Gamma (-t₁)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (-t₁ - 1) *
            kampeDeFeriet [a] [b₁] (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
              ((-(u : ℂ)) ^ 0 * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ 0 k₂ x y p
  have hcoeff :
      Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ 0).eval (-t₁).re) := by
    simpa only [ascPochhammer_zero, Polynomial.eval_one, mul_one] using
      summable_norm_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ 0 k₂ (Or.inl rfl) ht₂ hxy
  rw [discreteAppellF2₁_def]
  symm
  refine (gamma_integral_tsum_eq ht₁ (fun _ ↦ 0) coeff hcoeff
    (fun U ↦ kampeDeFeriet [a] [b₁] (b₂ :: pochhammerSplitParams t₂ k₂) [] [c₁] [c₂]
      ((-U) ^ 0 * x) ((-(k₂ : ℂ)) ^ k₂ * y))
    (fun u _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [kampeDeFerietTerm_def]
    dsimp only
    rw [pow_zero, one_mul, mul_pow]
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₂ n k₂
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def]
    simp only [pow_zero, one_mul, mul_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ * x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    simp [coeff]

/-- Fifth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₂` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_t₂_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (ht₂ : 0 < (-t₂).re) (x y : ℂ) :
    discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      (1 / Complex.Gamma (-t₂)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t₂ - 1) *
            kampeDeFeriet [a] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁) [-(N : ℂ)] [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_neg_nat_b a M N c₁ c₂ t₁ t₂ k₁ k₂ x y]
  symm
  refine (gamma_integral_sum_eq ht₂ M N (fun _ n ↦ n * k₂)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-t₁)) *
      (-1 : ℂ) ^ (n * k₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [a] (-(M : ℂ) :: pochhammerSplitParams t₁ k₁) [-(N : ℂ)] [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-V) ^ k₂ * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat List.mem_cons_self hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat (List.mem_singleton.mpr rfl) hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(v : ℂ)) ^ k₂ * y) ^ n = (-1 : ℂ) ^ (n * k₂) * (v : ℂ) ^ (n * k₂) * y ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm k₂ n, show -(v : ℂ) = (-1 : ℂ) * (v : ℂ) by ring, mul_pow]
    have hpow₁ : ((-(k₁ : ℂ)) ^ k₁ * x) ^ m = ((-(k₁ : ℂ)) ^ k₁) ^ m * x ^ m := mul_pow _ _ _
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₁ m k₁
    rw [kampeDeFerietTerm_def, hpow, hpow₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
        (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ (n * k₂) * (v : ℂ) ^ (n * k₂) *
        x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Mixed Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₂` on
`t₁ : ℕ` with `1 ≤ k₁` and `b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₁_gamma_integral_t₂_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ) (c₁ c₂ : ℂ)
    (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (ht₂ : 0 < (-t₂).re) (x y : ℂ) :
    discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ (t₁ : ℂ) t₂ k₁ k₂ x y =
      (1 / Complex.Gamma (-t₂)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t₂ - 1) *
            kampeDeFeriet [a] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁) [-(N : ℂ)] [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ k₂ * y) := by
  rw [discreteAppellF2₁_eq_sum_of_nat_t₁_neg_nat_b₂ a b₁ N c₁ c₂ t₁ t₂ k₁ k₂ hk₁ x y]
  symm
  refine (gamma_integral_sum_eq ht₂ t₁ N (fun _ n ↦ n * k₂)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-(t₁ : ℂ))) *
      (-1 : ℂ) ^ (n * k₂)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [a] (b₁ :: pochhammerSplitParams (t₁ : ℂ) k₁) [-(N : ℂ)] [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-V) ^ k₂ * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box t₁ N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_nat_B (B₀ := [b₁]) hk₁ hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat (List.mem_singleton.mpr rfl) hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(v : ℂ)) ^ k₂ * y) ^ n = (-1 : ℂ) ^ (n * k₂) * (v : ℂ) ^ (n * k₂) * y ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm k₂ n, show -(v : ℂ) = (-1 : ℂ) * (v : ℂ) by ring, mul_pow]
    have hpow₁ : ((-(k₁ : ℂ)) ^ k₁ * x) ^ m = ((-(k₁ : ℂ)) ^ k₁) ^ m * x ^ m := mul_pow _ _ _
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams (t₁ : ℂ) m k₁
    rw [kampeDeFerietTerm_def, hpow, hpow₁]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
        (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ (n * k₂) * (v : ℂ) ^ (n * k₂) *
        x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₁Term_def]; ring

/-- Fifth Laplace-Gamma integral representation for `ℱ₂⁽¹⁾` in `-t₂` on `‖x‖ + ‖y‖ < 1` in the
zero-step branch `k₂ = 0`. -/
theorem discreteAppellF2₁_gamma_integral_t₂_of_zero_step (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ : ℕ)
    (ht₁ : k₁ = 0 ∨ ∃ n₁ : ℕ, t₁ = n₁) (ht₂ : 0 < (-t₂).re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ 0 x y =
      (1 / Complex.Gamma (-t₂)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t₂ - 1) *
            kampeDeFeriet [a] (b₁ :: pochhammerSplitParams t₁ k₁) [b₂] [] [c₁] [c₂]
              ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ 0 * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦ discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ 0 x y p
  have hcoeff :
      Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ 0).eval (-t₂).re) := by
    simpa only [ascPochhammer_zero, Polynomial.eval_one, mul_one] using
      summable_norm_discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ 0 ht₁ (Or.inl rfl) hxy
  rw [discreteAppellF2₁_def]
  symm
  refine (gamma_integral_tsum_eq ht₂ (fun _ ↦ 0) coeff hcoeff
    (fun V ↦ kampeDeFeriet [a] (b₁ :: pochhammerSplitParams t₁ k₁) [b₂] [] [c₁] [c₂]
      ((-(k₁ : ℂ)) ^ k₁ * x) ((-V) ^ 0 * y))
    (fun v _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [kampeDeFerietTerm_def]
    dsimp only
    rw [pow_zero, one_mul, mul_pow]
    have hsplit := neg_one_pow_mul_ascPochhammer_eq_pochhammerSplitParams t₁ m k₁
    dsimp [coeff]
    rw [discreteAppellF2₁Term_def]
    simp only [pow_zero, one_mul, mul_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    linear_combination
      -((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
        (ascPochhammer ℂ n).eval b₂ * x ^ m * y ^ n /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ))) * hsplit
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    simp [coeff]

/-! ### Section 3: Laplace-Gamma Integrals for `discreteAppellF2₂` (`main.tex` lines 660–693) -/

/-- First Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `a` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_gamma_integral_a_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (ha : 0 < a.re) (x y : ℂ) :
    discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet (pochhammerSplitParams t k) [-(M : ℂ)] [-(N : ℂ)] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (u : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_b a M N c₁ c₂ t k x y]
  symm
  refine (gamma_integral_sum_eq ha M N (fun m n ↦ m + n)
    (fun m n ↦ ((ascPochhammer ℂ m).eval (-(M : ℂ)) * (ascPochhammer ℂ n).eval (-(N : ℂ)) *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet (pochhammerSplitParams t k) [-(M : ℂ)] [-(N : ℂ)] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * U * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat (List.mem_singleton.mpr rfl) hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat (List.mem_singleton.mpr rfl) hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [] [-(M : ℂ)] [-(N : ℂ)] [c₁] [c₂] t k
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow, pow_add]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- First Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `a` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₂_gamma_integral_a_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (ha : 0 < a.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma a) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (a - 1) *
            kampeDeFeriet (pochhammerSplitParams t k) [b₁] [b₂] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (u : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ p.1).eval b₁ * (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ (p.1 + p.2)).eval a.re) := by
    have hs := summable_norm_discreteAppellF2₂Term (a.re : ℂ) b₁ b₂ c₁ c₂ t k ht hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def, ← norm_ascPochhammer_ofReal_pos ha (p.1 + p.2)]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₂_def]
  symm
  refine (gamma_integral_tsum_eq ha (fun p ↦ p.1 + p.2) coeff hcoeff
    (fun U ↦ kampeDeFeriet (pochhammerSplitParams t k) [b₁] [b₂] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * U * y))
    (fun u _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [] [b₁] [b₂] [c₁] [c₂] t k
      ((u : ℂ) * x) ((u : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_pow, pow_add]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₂Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `b₁` on `a = -(N : ℂ)`. -/
theorem discreteAppellF2₂_gamma_integral_b₁_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hb₁ : 0 < b₁.re) (x y : ℂ) :
    discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [] [b₂] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t k x y]
  symm
  refine (gamma_integral_sum_eq hb₁ N N (fun m _ ↦ m)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ n).eval b₂ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun U ↦ kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [] [b₂] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * y))
    (fun u ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat List.mem_cons_self (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [-(N : ℂ)] [] [b₂] [c₁] [c₂] t k
      ((u : ℂ) * x) y m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Second Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `b₁` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₂_gamma_integral_b₁_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (hb₁ : 0 < b₁.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma b₁) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (b₁ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams t k) [] [b₂] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.2).eval b₂ *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ p.1).eval b₁.re) := by
    have hs := summable_norm_discreteAppellF2₂Term a (b₁.re : ℂ) b₂ c₁ c₂ t k ht hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def, ← norm_ascPochhammer_ofReal_pos hb₁ p.1]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₂_def]
  symm
  refine (gamma_integral_tsum_eq hb₁ (fun p ↦ p.1) coeff hcoeff
    (fun U ↦ kampeDeFeriet (a :: pochhammerSplitParams t k) [] [b₂] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * U * x) ((-(k : ℂ)) ^ k * y))
    (fun u _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [a] [] [b₂] [c₁] [c₂] t k
      ((u : ℂ) * x) y m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₂Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `b₂` on `a = -(N : ℂ)`. -/
theorem discreteAppellF2₂_gamma_integral_b₂_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hb₂ : 0 < b₂.re) (x y : ℂ) :
    discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [b₁] [] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ t k x y]
  symm
  refine (gamma_integral_sum_eq hb₂ N N (fun _ n ↦ n)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval (-(N : ℂ)) * (ascPochhammer ℂ m).eval b₁ *
      ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-t))) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet (-(N : ℂ) :: pochhammerSplitParams t k) [b₁] [] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * V * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box N N fun p hp ↦
      kampeDeFerietTerm_eq_zero_of_mem_A_neg_nat List.mem_cons_self (by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [-(N : ℂ)] [b₁] [] [c₁] [c₂] t k
      x ((v : ℂ) * y) m n).trans ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Third Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `b₂` on `‖x‖ + ‖y‖ < 1` under the
zero-step or discrete-parameter condition. -/
theorem discreteAppellF2₂_gamma_integral_b₂_of_summable (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (ht : k = 0 ∨ ∃ n : ℕ, t = n) (hb₂ : 0 < b₂.re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      (1 / Complex.Gamma b₂) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (b₂ - 1) *
            kampeDeFeriet (a :: pochhammerSplitParams t k) [b₁] [] [] [c₁] [c₂]
              ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦
    ((ascPochhammer ℂ (p.1 + p.2)).eval a * (ascPochhammer ℂ p.1).eval b₁ *
      ((-1 : ℂ) ^ ((p.1 + p.2) * k) * (ascPochhammer ℂ ((p.1 + p.2) * k)).eval (-t))) /
      ((ascPochhammer ℂ p.1).eval c₁ * (ascPochhammer ℂ p.2).eval c₂ *
        (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  have hcoeff : Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ p.2).eval b₂.re) := by
    have hs := summable_norm_discreteAppellF2₂Term a b₁ (b₂.re : ℂ) c₁ c₂ t k ht hxy
    refine hs.congr fun p ↦ ?_
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def, ← norm_ascPochhammer_ofReal_pos hb₂ p.2]
    simp only [norm_mul, norm_div, norm_pow]
    ring
  rw [discreteAppellF2₂_def]
  symm
  refine (gamma_integral_tsum_eq hb₂ (fun p ↦ p.2) coeff hcoeff
    (fun V ↦ kampeDeFeriet (a :: pochhammerSplitParams t k) [b₁] [] [] [c₁] [c₂]
      ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * V * y))
    (fun v _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [mul_assoc ((-(k : ℂ)) ^ k)]
    refine (kampeDeFerietTerm_split_A [a] [b₁] [] [c₁] [c₂] t k
      x ((v : ℂ) * y) m n).trans ?_
    dsimp [coeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_pow]
    ring
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    dsimp [coeff]; rw [discreteAppellF2₂Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `-t` on
`b₁ = -(M : ℂ), b₂ = -(N : ℂ)`. -/
theorem discreteAppellF2₂_gamma_integral_t_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (ht : 0 < (-t).re) (x y : ℂ) :
    discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k x y =
      (1 / Complex.Gamma (-t)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t - 1) *
            kampeDeFeriet [a] [-(M : ℂ)] [-(N : ℂ)] [] [c₁] [c₂]
              ((-(v : ℂ)) ^ k * x) ((-(v : ℂ)) ^ k * y) := by
  rw [discreteAppellF2₂_eq_sum_of_neg_nat_b a M N c₁ c₂ t k x y]
  symm
  refine (gamma_integral_sum_eq ht M N (fun m n ↦ (m + n) * k)
    (fun m n ↦ ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
      (ascPochhammer ℂ n).eval (-(N : ℂ)) * (-1 : ℂ) ^ ((m + n) * k)) /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n)
    (fun V ↦ kampeDeFeriet [a] [-(M : ℂ)] [-(N : ℂ)] [] [c₁] [c₂]
      ((-V) ^ k * x) ((-V) ^ k * y))
    (fun v ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_eq_sum_box M N fun p hp ↦ by
      rcases hp with hm | hn
      · exact kampeDeFerietTerm_eq_zero_of_mem_B_neg_nat (List.mem_singleton.mpr rfl) hm
      · exact kampeDeFerietTerm_eq_zero_of_mem_C_neg_nat (List.mem_singleton.mpr rfl) hn]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hpow : ((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n =
        (-1 : ℂ) ^ ((m + n) * k) * (v : ℂ) ^ ((m + n) * k) * x ^ m * y ^ n := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show -(v : ℂ) = (-1 : ℂ) * (v : ℂ) by ring, mul_pow, mul_pow]
      have h1 : (-1 : ℂ) ^ (k * m) * (-1 : ℂ) ^ (k * n) = (-1 : ℂ) ^ ((m + n) * k) := by
        rw [← pow_add, show k * m + k * n = (m + n) * k by ring]
      have h2 : (v : ℂ) ^ (k * m) * (v : ℂ) ^ (k * n) = (v : ℂ) ^ ((m + n) * k) := by
        rw [← pow_add, show k * m + k * n = (m + n) * k by ring]
      calc
        ((-1 : ℂ) ^ (k * m) * (v : ℂ) ^ (k * m) * x ^ m) *
            ((-1 : ℂ) ^ (k * n) * (v : ℂ) ^ (k * n) * y ^ n)
          = ((-1 : ℂ) ^ (k * m) * (-1 : ℂ) ^ (k * n)) *
              ((v : ℂ) ^ (k * m) * (v : ℂ) ^ (k * n)) * x ^ m * y ^ n := by ring
        _ = (-1 : ℂ) ^ ((m + n) * k) * (v : ℂ) ^ ((m + n) * k) * x ^ m * y ^ n := by rw [h1, h2]
    rw [kampeDeFerietTerm_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul]
    calc
      (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
          (ascPochhammer ℂ n).eval (-(N : ℂ)) /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ)) *
          ((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n
        = (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval (-(M : ℂ)) *
            (ascPochhammer ℂ n).eval (-(N : ℂ)) /
            ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
              (m.factorial : ℂ) * (n.factorial : ℂ)) *
            (((-(v : ℂ)) ^ k * x) ^ m * ((-(v : ℂ)) ^ k * y) ^ n) := by ring
      _ = _ := by rw [hpow]; ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [discreteAppellF2₂Term_def]; ring

/-- Fourth Laplace-Gamma integral representation for `ℱ₂⁽²⁾` in `-t` on `‖x‖ + ‖y‖ < 1` in the
zero-step branch `k = 0`. -/
theorem discreteAppellF2₂_gamma_integral_t_of_zero_step (a b₁ b₂ c₁ c₂ t : ℂ)
    (ht : 0 < (-t).re) {x y : ℂ} (hxy : ‖x‖ + ‖y‖ < 1) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t 0 x y =
      (1 / Complex.Gamma (-t)) *
        ∫ v in Set.Ioi (0 : ℝ),
          Complex.exp (-(v : ℂ)) * (v : ℂ) ^ (-t - 1) *
            kampeDeFeriet [a] [b₁] [b₂] [] [c₁] [c₂]
              ((-(v : ℂ)) ^ 0 * x) ((-(v : ℂ)) ^ 0 * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p ↦ discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t 0 x y p
  have hcoeff :
      Summable (fun p : ℕ × ℕ ↦ ‖coeff p‖ * (ascPochhammer ℝ 0).eval (-t).re) := by
    simpa only [ascPochhammer_zero, Polynomial.eval_one, mul_one] using
      summable_norm_discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t 0 (Or.inl rfl) hxy
  rw [discreteAppellF2₂_def]
  symm
  refine (gamma_integral_tsum_eq ht (fun _ ↦ 0) coeff hcoeff
    (fun V ↦ kampeDeFeriet [a] [b₁] [b₂] [] [c₁] [c₂]
      ((-V) ^ 0 * x) ((-V) ^ 0 * y))
    (fun v _ ↦ ?_)).trans ?_
  · rw [kampeDeFeriet_def]
    refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    rw [kampeDeFerietTerm_def]
    dsimp only
    rw [pow_zero, one_mul]
    dsimp [coeff]
    rw [discreteAppellF2₂Term_def]
    dsimp only
    simp only [pow_zero, one_mul, mul_zero, ascPochhammer_zero, Polynomial.eval_one, mul_one,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  · refine tsum_congr fun ⟨m, n⟩ ↦ ?_
    simp [coeff]

end Papers.arxiv_2401_06501

end
