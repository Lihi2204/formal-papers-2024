module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18931.ContiguousDifferential

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2402_18931.HornDifferential

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$:
Analytic Differential Contiguous and Recursion Relations

Analytic realizations of all 8 simple differential relations and all 28 pairwise differential
recursion relations from Sections 5 and 6.2 of Dwivedi and Sahai (`arXiv:2402.18931v2`), covering
every terminating polynomial regime (`k₁, k₂ ≠ 0` with `t₁, t₂ ∈ ℕ`, `k ≠ 0` with `t ∈ ℕ`, and
`a ∈ -ℕ` or `b ∈ -ℕ` for arbitrary steps) as well as the classical `(k₁, k₂) = (0, 0)` / `k = 0`
Appell $F_4$ regime on Horn's convergence domain `Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1`, together with
analytic literal-formula counterexamples and positive witnesses.

## Main declarations

* `Papers.arxiv_2402_18931.discreteAppellF4₁_bivEulerOp_eq`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_bivEulerOp_pair_eq_zero`, all 8 analytic simple
  differential
  relations (`discreteAppellF4₁_a_add_one` through `discreteAppellF4₁_c₂_add_one`), and all 28
  analytic pairwise differential recursions (`discreteAppellF4₁_a_add_sub` through
  `discreteAppellF4₁_c₂_sub_add`).
* `Papers.arxiv_2402_18931.discreteAppellF4₂_bivEulerOp_eq`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_bivEulerOp_pair_eq_zero`, all 8 analytic simple
  differential
  relations (`discreteAppellF4₂_a_add_one` through `discreteAppellF4₂_c₂_add_one`), and all 28
  analytic pairwise differential recursions (`discreteAppellF4₂_a_add_sub` through
  `discreteAppellF4₂_c₂_sub_add`).
* `Papers.arxiv_2402_18931.discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diff_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diff_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diff_neg_nat_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diff_neg_nat_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_diff_horn_witness`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diff_horn_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 5 (`lines 539–546`, `lines 550–577`): analytic `discreteAppellF4₁` realizations of all
    8 simple and all 28 pairwise differential relations across terminating polynomial regimes and
    `(k₁, k₂) = (0, 0)` on Horn's domain (with `(a - 1, c₂ - 1)` covering the duplicated line 559
    and repaired operators for lines 562, 573, and 574).
  - Section 6.2 (`lines 780–787`, `lines 791–818`): analytic `discreteAppellF4₂` realizations of
    all 8 simple and all 28 pairwise differential relations across terminating polynomial
    regimes and `k = 0` on Horn's domain (with `(a - 1, c₂ - 1)` covering the duplicated
    line 800 and repaired operators for lines 803, 814, and 815).

## Formalization Notes

* Analytic `(x, y) = (0, 0)` counterexamples
  `discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero` and
  `discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero` refute the unpatched `(c₁ + \phi)` term on
  `line 562` and `line 803` of `arXiv:2402.18931v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset


/-! ### 2. Analytic Differential Relations for `F₄⁽¹⁾` -/

private lemma f41Eval {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivSeriesEval (T₁ + 1) (T₂ + 1) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  discreteAppellF4₁_eq_bivSeriesEval_of_t_natCast _ _ _ _ hk₁ hk₂ ht₁ ht₂ x y

private lemma f41_eval_aNeg {L : ℕ} {a a' : ℂ} (h : a' = a ∨ a' = a - 1 ∨ (1 ≤ L ∧ a' = a + 1))
    (ha : a = -(L : ℂ)) {b' c₁' c₂' t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    discreteAppellF4₁ a' b' c₁' c₂' t₁ t₂ k₁ k₂ u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₁Series a' b' c₁' c₂' t₁ t₂ k₁ k₂) u v := by
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega)) u v
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast (L := L + 1) _ _ _ _ _
        (by push_cast; rw [ha]; ring) (by omega)) u v
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast (L := L - 1) _ _ _ _ _
        (by rw [Nat.cast_sub hL, ha]; ring) (by omega)) u v

private lemma f41_eval_bNeg {L : ℕ} {b b' : ℂ} (h : b' = b ∨ b' = b - 1 ∨ (1 ≤ L ∧ b' = b + 1))
    (hb : b = -(L : ℂ)) {a' c₁' c₂' t₁ t₂ : ℂ} {k₁ k₂ : ℕ} (u v : ℂ) :
    discreteAppellF4₁ a' b' c₁' c₂' t₁ t₂ k₁ k₂ u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₁Series a' b' c₁' c₂' t₁ t₂ k₁ k₂) u v := by
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb (by omega)) u v
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast (L := L + 1) _ _ _ _ _
        (by push_cast; rw [hb]; ring) (by omega)) u v
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast (L := L - 1) _ _ _ _ _
        (by rw [Nat.cast_sub hL, hb]; ring) (by omega)) u v

private lemma f41_horn {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ : ℕ}
    (hk₁ : k₁ = 0) (hk₂ : k₂ = 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    HornMajorized (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) ∧
      (∀ u v, discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ u v =
        bivSeriesSum (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) u v) := by
  subst hk₁; subst hk₂
  rw [discreteAppellF4₁Series_zero_zero]
  refine ⟨hornMajorized_appellF4Series a b hc₁ hc₂, fun u v ↦ ?_⟩
  rw [discreteAppellF4₁_zero_zero_eq_appellF4, appellF4_eq_bivSeriesSum]

private lemma f41_ht {k₁ k₂ : ℕ}
    {a b t₁ t₂ a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ x y : ℂ}
    {HA HB HC : Prop}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      HA ∨ HB ∨ (k₁ = 0 ∧ k₂ = 0 ∧ HC))
    (hHA : HA → ∃ L : ℕ, a = -(L : ℂ) ∧
      (a₁ = a ∨ a₁ = a - 1 ∨ (1 ≤ L ∧ a₁ = a + 1)) ∧
      (a₂ = a ∨ a₂ = a - 1 ∨ (1 ≤ L ∧ a₂ = a + 1)))
    (hHB : HB → ∃ L : ℕ, b = -(L : ℂ) ∧
      (b₁ = b ∨ b₁ = b - 1 ∨ (1 ≤ L ∧ b₁ = b + 1)) ∧
      (b₂ = b ∨ b₂ = b - 1 ∨ (1 ≤ L ∧ b₂ = b + 1)))
    (hHC : HC → (∀ n : ℕ, c₁₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₁₂ + (n : ℂ) ≠ 0) ∧
      (∀ n : ℕ, c₂₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂₂ + (n : ℂ) ≠ 0) ∧
      Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    (∃ M N : ℕ,
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂ u v =
        bivSeriesEval M N (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂) u v) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂ u v =
        bivSeriesEval M N (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂) u v)) ∨
    (HornMajorized (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂) ∧
      HornMajorized (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂) ∧
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂ u v =
        bivSeriesSum (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂) u v) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂ u v =
        bivSeriesSum (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂) u v) ∧
      Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | hA | hB | ⟨hk₁, hk₂, hC⟩
  · exact Or.inl ⟨T₁ + 1, T₂ + 1, f41Eval hk₁ hk₂ ht₁ ht₂, f41Eval hk₁ hk₂ ht₁ ht₂⟩
  · obtain ⟨L, ha, ha₁, ha₂⟩ := hHA hA
    exact Or.inl ⟨L + 2, L + 2, f41_eval_aNeg ha₁ ha, f41_eval_aNeg ha₂ ha⟩
  · obtain ⟨L, hb, hb₁, hb₂⟩ := hHB hB
    exact Or.inl ⟨L + 2, L + 2, f41_eval_bNeg hb₁ hb, f41_eval_bNeg hb₂ hb⟩
  · obtain ⟨hc₁₁, hc₁₂, hc₂₁, hc₂₂, hxy⟩ := hHC hC
    obtain ⟨hS₁, hf₁⟩ := f41_horn (a := a₁) (b := b₁) (c₁ := c₁₁) (c₂ := c₁₂)
      (t₁ := t₁) (t₂ := t₂) hk₁ hk₂ hc₁₁ hc₁₂
    obtain ⟨hS₂, hf₂⟩ := f41_horn (a := a₂) (b := b₂) (c₁ := c₂₁) (c₂ := c₂₂)
      (t₁ := t₁) (t₂ := t₂) hk₁ hk₂ hc₂₁ hc₂₂
    exact Or.inr ⟨hS₁, hS₂, hf₁, hf₂, hxy⟩

private lemma negSelf {z : ℂ} (h : ∃ L : ℕ, z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) :=
  let ⟨L, hL⟩ := h; ⟨L, hL, .inl rfl, .inl rfl⟩

private lemma negAddL {z : ℂ} (h : ∃ L : ℕ, 1 ≤ L ∧ z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z + 1 = z ∨ z + 1 = z - 1 ∨ (1 ≤ L ∧ z + 1 = z + 1)) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) :=
  let ⟨L, h1, hL⟩ := h; ⟨L, hL, .inr (.inr ⟨h1, rfl⟩), .inl rfl⟩

private lemma negSubL {z : ℂ} (h : ∃ L : ℕ, z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z - 1 = z ∨ z - 1 = z - 1 ∨ (1 ≤ L ∧ z - 1 = z + 1)) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) :=
  let ⟨L, hL⟩ := h; ⟨L, hL, .inr (.inl rfl), .inl rfl⟩

private lemma negAddSub {z : ℂ} (h : ∃ L : ℕ, 1 ≤ L ∧ z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z + 1 = z ∨ z + 1 = z - 1 ∨ (1 ≤ L ∧ z + 1 = z + 1)) ∧
      (z - 1 = z ∨ z - 1 = z - 1 ∨ (1 ≤ L ∧ z - 1 = z + 1)) :=
  let ⟨L, h1, hL⟩ := h; ⟨L, hL, .inr (.inr ⟨h1, rfl⟩), .inr (.inl rfl)⟩

private lemma negAddR {z : ℂ} (h : ∃ L : ℕ, 1 ≤ L ∧ z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) ∧
      (z + 1 = z ∨ z + 1 = z - 1 ∨ (1 ≤ L ∧ z + 1 = z + 1)) :=
  let ⟨L, h1, hL⟩ := h; ⟨L, hL, .inl rfl, .inr (.inr ⟨h1, rfl⟩)⟩

private lemma negSubR {z : ℂ} (h : ∃ L : ℕ, z = -(L : ℂ)) :
    ∃ L : ℕ, z = -(L : ℂ) ∧
      (z = z ∨ z = z - 1 ∨ (1 ≤ L ∧ z = z + 1)) ∧
      (z - 1 = z ∨ z - 1 = z - 1 ∨ (1 ≤ L ∧ z - 1 = z + 1)) :=
  let ⟨L, hL⟩ := h; ⟨L, hL, .inl rfl, .inr (.inl rfl)⟩

section F4OneAnalytic

variable (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)

/-- Analytic simple differential relation transfer for terminating `discreteAppellF4₁`
(`k₁, k₂ ≠ 0`, `t₁, t₂ ∈ ℕ`). -/
theorem discreteAppellF4₁_bivEulerOp_eq {T₁ T₂ : ℕ} {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁ (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂) =
      eulerShiftOp α₂ β₂ d₂ (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂)) (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁ (discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂) x y =
      bivEulerOp α₂ β₂ d₂ (discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_eq_of_eulerShiftOp_eq (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂) h x y

/-- Analytic pairwise differential recursion transfer for terminating `discreteAppellF4₁`
(`k₁, k₂ ≠ 0`, `t₁, t₂ ∈ ℕ`). -/
theorem discreteAppellF4₁_bivEulerOp_pair_eq_zero {T₁ T₂ : ℕ} {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ γ₁ δ₁ e₁ γ₂ δ₂ e₂ : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁
        (eulerShiftOp α₂ β₂ d₂ (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂)) -
      eulerShiftOp γ₁ δ₁ e₁
        (eulerShiftOp γ₂ δ₂ e₂ (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂)) = 0)
    (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁
        (bivEulerOp α₂ β₂ d₂ (discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂)) x y -
      bivEulerOp γ₁ δ₁ e₁
        (bivEulerOp γ₂ δ₂ e₂ (discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp
    (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂) h x y

/-- Analytic simple differential relation for `a + 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_one (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 1 a (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_term (f41_ht hterm negAddL negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_one ..)

/-- Analytic simple differential relation for `a - 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_one (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y =
      (a - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_term (f41_ht hterm negSubL negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_one ..)

/-- Analytic simple differential relation for `b + 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_one (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 1 b (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_term (f41_ht hterm negSelf negAddL (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_one ..)

/-- Analytic simple differential relation for `b - 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_one (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y =
      (b - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_term (f41_ht hterm negSelf negSubL (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_sub_one ..)

/-- Analytic simple differential relation for `c₁ - 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ - 1) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_term
    (f41_ht hterm negSelf negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_ne_zero_of_sub_one hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic simple differential relation for `c₁ + 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y =
      c₁ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_term
    (f41_ht hterm negSelf negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_add_ne_zero hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic simple differential relation for `c₂ - 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ - 1) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_term
    (f41_ht hterm negSelf negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_ne_zero_of_sub_one hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic simple differential relation for `c₂ + 1` on `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y =
      c₂ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_term
    (f41_ht hterm negSelf negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_add_ne_zero hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(a + 1, a - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_sub (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * (a - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term (f41_ht hterm negAddSub negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_sub ..)

/-- Analytic `(a + 1, b - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_b_sub (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * (b - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term (f41_ht hterm negAddL negSubR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_b_sub ..)

/-- Analytic `(a + 1, c₁ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * c₁) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negAddL negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(a + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * c₂) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negAddL negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(a + 1, b + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_b_add (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 1 1 b (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      b * bivEulerOp 1 1 a (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term (f41_ht hterm negAddL negAddR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_b_add ..)

/-- Analytic `(a + 1, c₁ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₁ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term
    (f41_ht hterm negAddL negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(a + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term
    (f41_ht hterm negAddL negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_a_add_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(a - 1, b + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_b_add (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 1 b (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      (b * (a - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term (f41_ht hterm negSubL negAddR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_b_add ..)

/-- Analytic `(a - 1, c₁ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term
    (f41_ht hterm negSubL negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(a - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term
    (f41_ht hterm negSubL negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(a - 1, b - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_b_sub (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b - 1) * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 1 1 (b - 1)
        (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term (f41_ht hterm negSubL negSubR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_b_sub ..)

/-- Analytic `(a - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₁ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term
    (f41_ht hterm negSubL negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic repaired `(a - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁` using
`c₂ + φ` in the second operator. -/
theorem discreteAppellF4₁_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term
    (f41_ht hterm negSubL negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_a_sub_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(b + 1, b - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_sub (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * (b - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 b
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term (f41_ht hterm negSelf negAddSub (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_sub ..)

/-- Analytic `(b + 1, c₁ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₁ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term
    (f41_ht hterm negSelf negAddL
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(b + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term
    (f41_ht hterm negSelf negAddL
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(b + 1, c₁ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * c₁) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 c₁
        (bivEulerOp 1 1 b (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negSelf negAddL (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(b + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * c₂) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 0 1 c₂
        (bivEulerOp 1 1 b (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negSelf negAddL (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_b_add_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(b - 1, c₁ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term
    (f41_ht hterm negSelf negSubL
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_sub_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(b - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term
    (f41_ht hterm negSelf negSubL
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_b_sub_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(b - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₁ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (b - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term
    (f41_ht hterm negSelf negSubL (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_b_sub_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic `(b - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (b - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term
    (f41_ht hterm negSelf negSubL (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_b_sub_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Analytic `(c₁ - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negSelf negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_two_ne_zero_of_sub_one hc₁, h₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_sub_add a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Analytic repaired `(c₁ - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁` using
`c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₁_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ - 1) * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 0 (c₁ - 1)
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_term
    (f41_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨hc₁, add_one_ne_zero_of_sub_one hc₂, add_one_ne_zero_of_sub_one hc₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_sub_c₂_sub a b t₁ t₂ k₁ k₂ hc₁ hc₂)

/-- Analytic repaired `(c₁ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁` using
`c₁ + θ - 1`. -/
theorem discreteAppellF4₁_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨hc₁, hc₂, add_one_ne_zero_of_sub_one hc₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_sub_c₂_add a b t₁ t₂ k₁ k₂ hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 0 c₁
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y -
      (c₁ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_term
    (f41_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨add_one_add_ne_zero hc₁, add_one_ne_zero_of_sub_one hc₂, hc₁, hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_add_c₂_sub a b t₁ t₂ k₁ k₂ hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y -
      c₁ * bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_term
    (f41_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨add_one_add_ne_zero hc₁, hc₂, hc₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₁_add_c₂_add a b t₁ t₂ k₁ k₂ hc₁ hc₂)

/-- Analytic `(c₂ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k₁ = 0 ∧ k₂ = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      bivEulerOp 0 1 (c₂ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_term
    (f41_ht hterm negSelf negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_two_ne_zero_of_sub_one hc₂, hxy⟩))
    (discreteAppellF4₁Series_c₂_sub_add a b c₁ t₁ t₂ k₁ k₂ hc₂)

end F4OneAnalytic

/-! ### 3. Analytic Differential Relations for `F₄⁽²⁾` -/

private lemma f42Eval {a b c₁ c₂ t : ℂ} {k T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a b c₁ c₂ t k) x y :=
  discreteAppellF4₂_eq_bivSeriesEval_of_t_natCast _ _ _ _ hk ht x y

private lemma f42_eval_aNeg {L : ℕ} {a a' : ℂ} (h : a' = a ∨ a' = a - 1 ∨ (1 ≤ L ∧ a' = a + 1))
    (ha : a = -(L : ℂ)) {b' c₁' c₂' t : ℂ} {k : ℕ} (u v : ℂ) :
    discreteAppellF4₂ a' b' c₁' c₂' t k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a' b' c₁' c₂' t k) u v := by
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha (by omega)) u v
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast (L := L + 1) _ _ _ _
        (by push_cast; rw [ha]; ring) (by omega)) u v
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast (L := L - 1) _ _ _ _
        (by rw [Nat.cast_sub hL, ha]; ring) (by omega)) u v

private lemma f42_eval_bNeg {L : ℕ} {b b' : ℂ} (h : b' = b ∨ b' = b - 1 ∨ (1 ≤ L ∧ b' = b + 1))
    (hb : b = -(L : ℂ)) {a' c₁' c₂' t : ℂ} {k : ℕ} (u v : ℂ) :
    discreteAppellF4₂ a' b' c₁' c₂' t k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a' b' c₁' c₂' t k) u v := by
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _ hb (by omega)) u v
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast (L := L + 1) _ _ _ _
        (by push_cast; rw [hb]; ring) (by omega)) u v
  · exact discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast (L := L - 1) _ _ _ _
        (by rw [Nat.cast_sub hL, hb]; ring) (by omega)) u v

private lemma f42_horn {a b c₁ c₂ t : ℂ} {k : ℕ} (hk : k = 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    HornMajorized (discreteAppellF4₂Series a b c₁ c₂ t k) ∧
      (∀ u v, discreteAppellF4₂ a b c₁ c₂ t k u v =
        bivSeriesSum (discreteAppellF4₂Series a b c₁ c₂ t k) u v) := by
  subst hk
  rw [discreteAppellF4₂Series_zero]
  refine ⟨hornMajorized_appellF4Series a b hc₁ hc₂, fun u v ↦ ?_⟩
  rw [discreteAppellF4₂_zero_eq_appellF4, appellF4_eq_bivSeriesSum]

private lemma f42_ht {k : ℕ}
    {a b t a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ x y : ℂ}
    {HA HB HC : Prop}
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      HA ∨ HB ∨ (k = 0 ∧ HC))
    (hHA : HA → ∃ L : ℕ, a = -(L : ℂ) ∧
      (a₁ = a ∨ a₁ = a - 1 ∨ (1 ≤ L ∧ a₁ = a + 1)) ∧
      (a₂ = a ∨ a₂ = a - 1 ∨ (1 ≤ L ∧ a₂ = a + 1)))
    (hHB : HB → ∃ L : ℕ, b = -(L : ℂ) ∧
      (b₁ = b ∨ b₁ = b - 1 ∨ (1 ≤ L ∧ b₁ = b + 1)) ∧
      (b₂ = b ∨ b₂ = b - 1 ∨ (1 ≤ L ∧ b₂ = b + 1)))
    (hHC : HC → (∀ n : ℕ, c₁₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₁₂ + (n : ℂ) ≠ 0) ∧
      (∀ n : ℕ, c₂₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂₂ + (n : ℂ) ≠ 0) ∧
      Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) :
    (∃ M N : ℕ,
      (∀ u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k u v =
        bivSeriesEval M N (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) u v) ∧
      (∀ u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k u v =
        bivSeriesEval M N (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) u v)) ∨
    (HornMajorized (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) ∧
      HornMajorized (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) ∧
      (∀ u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k u v =
        bivSeriesSum (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) u v) ∧
      (∀ u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k u v =
        bivSeriesSum (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) u v) ∧
      Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1) := by
  rcases hterm with ⟨hk, T, ht⟩ | hA | hB | ⟨hk, hC⟩
  · exact Or.inl ⟨T + 1, T + 1, f42Eval hk ht, f42Eval hk ht⟩
  · obtain ⟨L, ha, ha₁, ha₂⟩ := hHA hA
    exact Or.inl ⟨L + 2, L + 2, f42_eval_aNeg ha₁ ha, f42_eval_aNeg ha₂ ha⟩
  · obtain ⟨L, hb, hb₁, hb₂⟩ := hHB hB
    exact Or.inl ⟨L + 2, L + 2, f42_eval_bNeg hb₁ hb, f42_eval_bNeg hb₂ hb⟩
  · obtain ⟨hc₁₁, hc₁₂, hc₂₁, hc₂₂, hxy⟩ := hHC hC
    obtain ⟨hS₁, hf₁⟩ := f42_horn (a := a₁) (b := b₁) (c₁ := c₁₁) (c₂ := c₁₂)
      (t := t) hk hc₁₁ hc₁₂
    obtain ⟨hS₂, hf₂⟩ := f42_horn (a := a₂) (b := b₂) (c₁ := c₂₁) (c₂ := c₂₂)
      (t := t) hk hc₂₁ hc₂₂
    exact Or.inr ⟨hS₁, hS₂, hf₁, hf₂, hxy⟩

section F4TwoAnalytic

variable (a b c₁ c₂ t : ℂ) (k : ℕ)

/-- Analytic simple differential relation transfer for terminating `discreteAppellF4₂`
(`k ≠ 0`, `t ∈ ℕ`). -/
theorem discreteAppellF4₂_bivEulerOp_eq {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁ (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) =
      eulerShiftOp α₂ β₂ d₂ (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k)) (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁ (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k) x y =
      bivEulerOp α₂ β₂ d₂ (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k) x y :=
  bivEulerOp_eq_of_eulerShiftOp_eq (f42Eval hk ht) (f42Eval hk ht) h x y

/-- Analytic pairwise differential recursion transfer for terminating `discreteAppellF4₂`
(`k ≠ 0`, `t ∈ ℕ`). -/
theorem discreteAppellF4₂_bivEulerOp_pair_eq_zero {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ γ₁ δ₁ e₁ γ₂ δ₂ e₂ : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁
        (eulerShiftOp α₂ β₂ d₂ (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k)) -
      eulerShiftOp γ₁ δ₁ e₁
        (eulerShiftOp γ₂ δ₂ e₂ (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k)) = 0)
    (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁
        (bivEulerOp α₂ β₂ d₂ (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k)) x y -
      bivEulerOp γ₁ δ₁ e₁
        (bivEulerOp γ₂ δ₂ e₂ (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k)) x y = 0 :=
  bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp (f42Eval hk ht) (f42Eval hk ht) h x y

/-- Analytic simple differential relation for `a + 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_one (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y =
      bivEulerOp 1 1 a (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_term (f42_ht hterm negAddL negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_one ..)

/-- Analytic simple differential relation for `a - 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_one (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y =
      (a - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_term (f42_ht hterm negSubL negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_one ..)

/-- Analytic simple differential relation for `b + 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_one (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y =
      bivEulerOp 1 1 b (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_term (f42_ht hterm negSelf negAddL (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_one ..)

/-- Analytic simple differential relation for `b - 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_one (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y =
      (b - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_term (f42_ht hterm negSelf negSubL (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_sub_one ..)

/-- Analytic simple differential relation for `c₁ - 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ - 1) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y =
      bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_term
    (f42_ht hterm negSelf negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_ne_zero_of_sub_one hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)

/-- Analytic simple differential relation for `c₁ + 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y =
      c₁ * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_term
    (f42_ht hterm negSelf negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_add_ne_zero hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)

/-- Analytic simple differential relation for `c₂ - 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ - 1) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y =
      bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_term
    (f42_ht hterm negSelf negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_ne_zero_of_sub_one hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Analytic simple differential relation for `c₂ + 1` on `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y =
      c₂ * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_term
    (f42_ht hterm negSelf negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_add_ne_zero hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Analytic `(a + 1, a - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_sub (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * (a - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term (f42_ht hterm negAddSub negSelf (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_sub ..)

/-- Analytic `(a + 1, b - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_b_sub (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * (b - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term (f42_ht hterm negAddL negSubR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_b_sub ..)

/-- Analytic `(a + 1, c₁ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * c₁) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negAddL negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_c₁_add a b c₂ t k hc₁)

/-- Analytic `(a + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (a * c₂) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negAddL negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_c₂_add a b c₁ t k hc₂)

/-- Analytic `(a + 1, b + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_b_add (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 1 1 b (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      b * bivEulerOp 1 1 a (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y = 0 :=
  bivEulerOp_LL_term (f42_ht hterm negAddL negAddR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_b_add ..)

/-- Analytic `(a + 1, c₁ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₁ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y = 0 :=
  bivEulerOp_LL_term
    (f42_ht hterm negAddL negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_c₁_sub a b c₂ t k hc₁)

/-- Analytic `(a + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    a * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_term
    (f42_ht hterm negAddL negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_a_add_c₂_sub a b c₁ t k hc₂)

/-- Analytic `(a - 1, b + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_b_add (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 1 b (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      (b * (a - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y = 0 :=
  bivEulerOp_RL_term (f42_ht hterm negSubL negAddR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_b_add ..)

/-- Analytic `(a - 1, c₁ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  bivEulerOp_RL_term
    (f42_ht hterm negSubL negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_c₁_sub a b c₂ t k hc₁)

/-- Analytic `(a - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_term
    (f42_ht hterm negSubL negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_c₂_sub a b c₁ t k hc₂)

/-- Analytic `(a - 1, b - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_b_sub (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b - 1) * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 1 1 (b - 1)
        (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y = 0 :=
  bivEulerOp_RR_term (f42_ht hterm negSubL negSubR (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_b_sub ..)

/-- Analytic `(a - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₁ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  bivEulerOp_RR_term
    (f42_ht hterm negSubL negSelf (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_c₁_add a b c₂ t k hc₁)

/-- Analytic repaired `(a - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂` using
`c₂ + φ` in the second operator. -/
theorem discreteAppellF4₂_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_term
    (f42_ht hterm negSubL negSelf (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_a_sub_c₂_add a b c₁ t k hc₂)

/-- Analytic `(b + 1, b - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_sub (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧
        Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * (b - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 1 1 b
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term (f42_ht hterm negSelf negAddSub (fun ⟨h₁, h₂, hxy⟩ ↦ ⟨h₁, h₂, h₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_sub ..)

/-- Analytic `(b + 1, c₁ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₁ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y = 0 :=
  bivEulerOp_LL_term
    (f42_ht hterm negSelf negAddL
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_c₁_sub a b c₂ t k hc₁)

/-- Analytic `(b + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    b * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_term
    (f42_ht hterm negSelf negAddL
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_c₂_sub a b c₁ t k hc₂)

/-- Analytic `(b + 1, c₁ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * c₁) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 1 0 c₁
        (bivEulerOp 1 1 b (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negSelf negAddL (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_c₁_add a b c₂ t k hc₁)

/-- Analytic `(b + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (b * c₂) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 0 1 c₂
        (bivEulerOp 1 1 b (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negSelf negAddL (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_b_add_c₂_add a b c₁ t k hc₂)

/-- Analytic `(b - 1, c₁ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  bivEulerOp_RL_term
    (f42_ht hterm negSelf negSubL
      (fun ⟨h₂, hxy⟩ ↦ ⟨add_one_ne_zero_of_sub_one hc₁, h₂, hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_sub_c₁_sub a b c₂ t k hc₁)

/-- Analytic `(b - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_term
    (f42_ht hterm negSelf negSubL
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, add_one_ne_zero_of_sub_one hc₂, h₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_b_sub_c₂_sub a b c₁ t k hc₂)

/-- Analytic `(b - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₁ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y -
      (b - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  bivEulerOp_RR_term
    (f42_ht hterm negSelf negSubL (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_one_add_ne_zero hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_b_sub_c₁_add a b c₂ t k hc₁)

/-- Analytic `(b - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y -
      (b - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_term
    (f42_ht hterm negSelf negSubL (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_b_sub_c₂_add a b c₁ t k hc₂)

/-- Analytic `(c₁ - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ * (c₁ - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negSelf negSelf
      (fun ⟨h₂, hxy⟩ ↦ ⟨hc₁, h₂, add_two_ne_zero_of_sub_one hc₁, h₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_sub_add a b c₂ t k hc₁)

/-- Analytic repaired `(c₁ - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂` using
`c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₂_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₁ - 1) * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 0 (c₁ - 1)
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_term
    (f42_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨hc₁, add_one_ne_zero_of_sub_one hc₂, add_one_ne_zero_of_sub_one hc₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_sub_c₂_sub a b t k hc₁ hc₂)

/-- Analytic repaired `(c₁ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂` using
`c₁ + θ - 1`. -/
theorem discreteAppellF4₂_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ * (c₁ - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨hc₁, hc₂, add_one_ne_zero_of_sub_one hc₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_sub_c₂_add a b t k hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    bivEulerOp 1 0 c₁
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y -
      (c₁ * (c₂ - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_term
    (f42_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨add_one_add_ne_zero hc₁, add_one_ne_zero_of_sub_one hc₂, hc₁, hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_add_c₂_sub a b t k hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    c₂ * bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y -
      c₁ * bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_term
    (f42_ht hterm negSelf negSelf
      (fun hxy ↦ ⟨add_one_add_ne_zero hc₁, hc₂, hc₁, add_one_add_ne_zero hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₁_add_c₂_add a b t k hc₁ hc₂)

/-- Analytic `(c₂ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ)
    (hterm : (k ≠ 0 ∧ ∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)) ∨
      (k = 0 ∧ (∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) ∧ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ < 1)) :
    (c₂ * (c₂ - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y -
      bivEulerOp 0 1 (c₂ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_term
    (f42_ht hterm negSelf negSelf
      (fun ⟨h₁, hxy⟩ ↦ ⟨h₁, hc₂, h₁, add_two_ne_zero_of_sub_one hc₂, hxy⟩))
    (discreteAppellF4₂Series_c₂_sub_add a b c₁ t k hc₂)

end F4TwoAnalytic

/-! ### 4. Analytic Counterexamples and Positive Non-Vacuity Witnesses -/

/-- Analytic counterexample at `(x, y) = (0, 0)` refuting the `(a - 1, c₂ + 1)` differential
formula with `c₁ + φ` at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂) = (2, 1, 2, 3, 1, 1, 1, 1)`. -/
theorem discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero :
    (3 : ℂ) * bivEulerOp 1 1 (2 - 1) (discreteAppellF4₁ 1 1 2 3 1 1 1 1) 0 0 -
      ((2 : ℂ) - 1) * bivEulerOp 0 1 2 (discreteAppellF4₁ 2 1 2 4 1 1 1 1) 0 0 ≠ 0 := by
  simp only [bivEulerOp_def, zero_mul, mul_zero, zero_add, discreteAppellF4₁_zero_zero]
  norm_num

/-- Analytic counterexample at `(x, y) = (0, 0)` refuting the `(a - 1, c₂ + 1)` differential
formula with `c₁ + φ` at `(a, b, c₁, c₂, t, k) = (2, 1, 2, 3, 1, 1)`. -/
theorem discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero :
    (3 : ℂ) * bivEulerOp 1 1 (2 - 1) (discreteAppellF4₂ 1 1 2 3 1 1) 0 0 -
      ((2 : ℂ) - 1) * bivEulerOp 0 1 2 (discreteAppellF4₂ 2 1 2 4 1 1) 0 0 ≠ 0 := by
  simp only [bivEulerOp_def, zero_mul, mul_zero, zero_add, discreteAppellF4₂_zero_zero]
  norm_num

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₁` are jointly inhabited in the discrete `t`-terminating regime inside Horn's
domain with nontrivial evaluation at `(2, 3, 2, 3, 1, 1, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_diff_witness :
    (2 * ((2 : ℂ) - 1)) * discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₁ (2 - 1) 3 2 3 1 1 1 1)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₁_a_add_sub 2 3 2 3 1 1 1 1 (1 / 9) (1 / 9)
    (Or.inl ⟨one_ne_zero, one_ne_zero, 1, 1, by norm_num, by norm_num⟩), ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 1) (T₂ := 1) (2 + 1) 3 2 3
    one_ne_zero one_ne_zero (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₂` are jointly inhabited in the discrete `t`-terminating regime inside Horn's
domain with nontrivial evaluation at `(2, 3, 2, 3, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_diff_witness :
    (2 * ((2 : ℂ) - 1)) * discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₂ (2 - 1) 3 2 3 1 1)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₂_a_add_sub 2 3 2 3 1 1 (1 / 9) (1 / 9)
    (Or.inl ⟨one_ne_zero, 1, by norm_num⟩), ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 1) (2 + 1) 3 2 3 one_ne_zero (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₁` hold in the upper-parameter polynomial regime `a = -2` with non-integer
`(t₁, t₂) = (1 / 2, 1 / 3)` outside Horn's domain at `(x, y) = (1, 1)`. -/
theorem discreteAppellF4₁_diff_neg_nat_witness :
    ((-2 : ℂ) * ((-2 : ℂ) - 1)) *
        discreteAppellF4₁ (-2 + 1) 1 2 3 (1 / 2) (1 / 3) 1 1 1 1 -
      bivEulerOp 1 1 (-2 : ℂ) (bivEulerOp 1 1 ((-2 : ℂ) - 1)
        (discreteAppellF4₁ (-2 - 1) 1 2 3 (1 / 2) (1 / 3) 1 1)) 1 1 = 0 ∧
      discreteAppellF4₁ (-2 + 1) 1 2 3 (1 / 2) (1 / 3) 1 1 1 1 ≠ 0 := by
  refine ⟨discreteAppellF4₁_a_add_sub (-2) 1 2 3 (1 / 2) (1 / 3) 1 1 1 1
    (Or.inr (Or.inl ⟨2, by decide, by norm_num⟩)), ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_a_neg_natCast (L := 1) _ _ _ _ _ (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_pow,
    mul_one, discreteAppellF4₁Coeff_def, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₂` hold in the upper-parameter polynomial regime `a = -2` with non-integer
`t = 1 / 2` outside Horn's domain at `(x, y) = (1, 1)`. -/
theorem discreteAppellF4₂_diff_neg_nat_witness :
    ((-2 : ℂ) * ((-2 : ℂ) - 1)) *
        discreteAppellF4₂ (-2 + 1) 1 2 3 (1 / 2) 1 1 1 -
      bivEulerOp 1 1 (-2 : ℂ) (bivEulerOp 1 1 ((-2 : ℂ) - 1)
        (discreteAppellF4₂ (-2 - 1) 1 2 3 (1 / 2) 1)) 1 1 = 0 ∧
      discreteAppellF4₂ (-2 + 1) 1 2 3 (1 / 2) 1 1 1 ≠ 0 := by
  refine ⟨discreteAppellF4₂_a_add_sub (-2) 1 2 3 (1 / 2) 1 1 1
    (Or.inr (Or.inl ⟨2, by decide, by norm_num⟩)), ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_a_neg_natCast (L := 1) _ _ _ _ (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_pow,
    mul_one, discreteAppellF4₂Coeff_def, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

private lemma nat_pos_add_ne_zero {r : ℝ} (hr : 0 < r) (n : ℕ) : (r : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma horn_ninth_ninth :
    Real.sqrt ‖(1 / 9 : ℂ)‖ + Real.sqrt ‖(1 / 9 : ℂ)‖ < 1 := by
  have hnorm9 : ‖(1 / 9 : ℂ)‖ = (1 / 3 : ℝ) ^ 2 := by norm_num
  rw [hnorm9, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma ascPochhammer_real_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval r
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg (ascPochhammer_real_nonneg hr k) (add_nonneg hr (Nat.cast_nonneg k))

private lemma ascPochhammer_eval_ofReal (r : ℝ) :
    ∀ k : ℕ, (ascPochhammer ℂ k).eval (r : ℂ) = (((ascPochhammer ℝ k).eval r : ℝ) : ℂ)
  | 0 => by simp
  | k + 1 => by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_eval_ofReal r k]
    push_cast; rfl

private lemma appellF4_nonneg_ne_zero {a b c₁ c₂ x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : Real.sqrt ‖(x : ℂ)‖ + Real.sqrt ‖(y : ℂ)‖ < 1) :
    appellF4 (a : ℂ) (b : ℂ) (c₁ : ℂ) (c₂ : ℂ) (x : ℂ) (y : ℂ) ≠ 0 := by
  have hsum : Summable (fun mn : ℕ × ℕ ↦
      appellF4Coeff (a : ℂ) (b : ℂ) (c₁ : ℂ) (c₂ : ℂ) mn.1 mn.2 *
        (x : ℂ) ^ mn.1 * (y : ℂ) ^ mn.2) :=
    summable_appellF4 (a : ℂ) (b : ℂ)
      (nat_pos_add_ne_zero hc₁) (nat_pos_add_ne_zero hc₂) hxy
  have hterm : ∀ mn : ℕ × ℕ,
      appellF4Coeff (a : ℂ) (b : ℂ) (c₁ : ℂ) (c₂ : ℂ) mn.1 mn.2 *
          (x : ℂ) ^ mn.1 * (y : ℂ) ^ mn.2 =
        ((appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 : ℝ) : ℂ) := by
    intro mn
    simp only [appellF4Coeff_def, ascPochhammer_eval_ofReal]
    push_cast; rfl
  have hnonneg : ∀ mn : ℕ × ℕ,
      0 ≤ appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
    intro mn
    rw [appellF4Coeff_def]
    refine mul_nonneg (mul_nonneg (div_nonneg ?_ ?_) (pow_nonneg hx _)) (pow_nonneg hy _)
    · exact mul_nonneg (ascPochhammer_real_nonneg ha _) (ascPochhammer_real_nonneg hb _)
    · refine mul_nonneg (mul_nonneg (ascPochhammer_real_nonneg hc₁.le _)
        (ascPochhammer_real_nonneg hc₂.le _)) ?_
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsumR : Summable (fun mn : ℕ × ℕ ↦
      appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2) := by
    simpa only [hterm, Complex.summable_ofReal] using hsum
  have hre : (appellF4 (a : ℂ) (b : ℂ) (c₁ : ℂ) (c₂ : ℂ) (x : ℂ) (y : ℂ)).re =
      ∑' mn : ℕ × ℕ, appellF4Coeff a b c₁ c₂ mn.1 mn.2 * x ^ mn.1 * y ^ mn.2 := by
    rw [appellF4_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
    refine tsum_congr fun mn ↦ ?_
    rw [Complex.reCLM_apply, hterm mn, ofReal_re]
  have hge : (1 : ℝ) ≤ (appellF4 (a : ℂ) (b : ℂ) (c₁ : ℂ) (c₂ : ℂ) (x : ℂ) (y : ℂ)).re := by
    rw [hre]
    have h0 : appellF4Coeff a b c₁ c₂ 0 0 * x ^ 0 * y ^ 0 = 1 := by simp
    simpa only [h0] using hsumR.le_tsum (0, 0) (fun mn _ ↦ hnonneg mn)
  intro hzero
  rw [hzero, zero_re] at hge
  linarith

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₁` hold in the classical `(k₁, k₂) = (0, 0)` Appell `F₄` regime inside Horn's
domain with nontrivial evaluation at `(2, 3, 2, 3, 1 / 2, 1 / 3, 0, 0, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_diff_horn_witness :
    (2 * ((2 : ℂ) - 1)) *
        discreteAppellF4₁ (2 + 1) 3 2 3 (1 / 2) (1 / 3) 0 0 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₁ (2 - 1) 3 2 3 (1 / 2) (1 / 3) 0 0)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₁ (2 + 1) 3 2 3 (1 / 2) (1 / 3) 0 0 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₁_a_add_sub 2 3 2 3 (1 / 2) (1 / 3) 0 0 (1 / 9) (1 / 9)
    (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, nat_pos_add_ne_zero (by norm_num : (0 : ℝ) < 2),
      nat_pos_add_ne_zero (by norm_num : (0 : ℝ) < 3), horn_ninth_ninth⟩))), ?_⟩
  rw [discreteAppellF4₁_zero_zero_eq_appellF4, show (2 : ℂ) + 1 = 3 by norm_num]
  have hne := appellF4_nonneg_ne_zero (a := 3) (b := 3) (c₁ := 2) (c₂ := 3)
    (x := 1 / 9) (y := 1 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa using horn_ninth_ninth)
  push_cast at hne
  exact hne

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₂` hold in the classical `k = 0` Appell `F₄` regime inside Horn's domain with
nontrivial evaluation at `(2, 3, 2, 3, 1 / 2, 0, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_diff_horn_witness :
    (2 * ((2 : ℂ) - 1)) *
        discreteAppellF4₂ (2 + 1) 3 2 3 (1 / 2) 0 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₂ (2 - 1) 3 2 3 (1 / 2) 0)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₂ (2 + 1) 3 2 3 (1 / 2) 0 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₂_a_add_sub 2 3 2 3 (1 / 2) 0 (1 / 9) (1 / 9)
    (Or.inr (Or.inr (Or.inr ⟨rfl, nat_pos_add_ne_zero (by norm_num : (0 : ℝ) < 2),
      nat_pos_add_ne_zero (by norm_num : (0 : ℝ) < 3), horn_ninth_ninth⟩))), ?_⟩
  rw [discreteAppellF4₂_zero_eq_appellF4, show (2 : ℂ) + 1 = 3 by norm_num]
  have hne := appellF4_nonneg_ne_zero (a := 3) (b := 3) (c₁ := 2) (c₂ := 3)
    (x := 1 / 9) (y := 1 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simpa using horn_ninth_ninth)
  push_cast at hne
  exact hne

end Papers.arxiv_2402_18931
