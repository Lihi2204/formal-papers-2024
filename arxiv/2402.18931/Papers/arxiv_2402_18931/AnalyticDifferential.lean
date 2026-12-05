module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_4$", arXiv:2402.18931, https://arxiv.org/abs/2402.18931v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18931.ContiguousDifferential

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$:
Analytic Terminating Differential Contiguous and Recursion Relations

Analytic terminating counterparts (`k₁, k₂ ≠ 0`, `t₁, t₂ ∈ ℕ` for `discreteAppellF4₁`; `k ≠ 0`,
`t ∈ ℕ` for `discreteAppellF4₂`) of all 8 simple differential relations and all 28 pairwise
differential recursion relations from Sections 5 and 6.2 of Dwivedi and Sahai
(`arXiv:2402.18931v1`),
together with analytic literal-formula counterexamples and positive Horn-domain witnesses.

## Main declarations

* `Hypergeometric.discreteAppellF4₁_bivEulerOp_eq`,
  `Hypergeometric.discreteAppellF4₁_bivEulerOp_pair_eq_zero`, all 8 analytic simple differential
  relations (`discreteAppellF4₁_a_add_one` through `discreteAppellF4₁_c₂_add_one`), and all 28
  analytic pairwise differential recursions (`discreteAppellF4₁_a_add_sub` through
  `discreteAppellF4₁_c₂_sub_add`).
* `Hypergeometric.discreteAppellF4₂_bivEulerOp_eq`,
  `Hypergeometric.discreteAppellF4₂_bivEulerOp_pair_eq_zero`, all 8 analytic simple differential
  relations (`discreteAppellF4₂_a_add_one` through `discreteAppellF4₂_c₂_add_one`), and all 28
  analytic pairwise differential recursions (`discreteAppellF4₂_a_add_sub` through
  `discreteAppellF4₂_c₂_sub_add`).
* `Hypergeometric.discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero`,
  `Hypergeometric.discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero`,
  `Hypergeometric.discreteAppellF4₁_diff_witness`,
  `Hypergeometric.discreteAppellF4₂_diff_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v1`, `namespace Hypergeometric`):
  - Section 5 (`lines 539–546`, `lines 550–577`): analytic terminating `discreteAppellF4₁`
    realizations of all 8 simple and all 28 pairwise differential relations (with `(a - 1, c₂ - 1)`
    covering the duplicated line 559 and repaired operators for lines 562, 573, and 574).
  - Section 6.2 (`lines 780–787`, `lines 791–818`): analytic terminating `discreteAppellF4₂`
    realizations of all 8 simple and all 28 pairwise differential relations (with `(a - 1, c₂ - 1)`
    covering the duplicated line 800 and repaired operators for lines 803, 814, and 815).

## Formalization Notes

* Analytic `(x, y) = (0, 0)` counterexamples
  `discreteAppellF4₁_a_sub_c₂_add_literal_ne_at_zero` and
  `discreteAppellF4₂_a_sub_c₂_add_literal_ne_at_zero` refute the unpatched `(c₁ + \phi)` term on
  `line 562` and `line 803` of `arXiv:2402.18931v1`.
-/

@[expose] public section

noncomputable section

namespace Hypergeometric

open Complex Finset

/-! ### 1. Analytic Transfer Helpers -/

private lemma bivEulerOp_zero_zero_one (f : ℂ → ℂ → ℂ) : bivEulerOp 0 0 1 f = f := by
  ext x y; simp [bivEulerOp_zero_zero]

private lemma bivEulerOp_L_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c α β d : ℂ} (h : c • S₁ = eulerShiftOp α β d S₂) (x y : ℂ) :
    c * f₁ x y = bivEulerOp α β d f₂ x y := by
  rw [← bivEulerOp_zero_zero c]
  exact bivEulerOp_eq_of_eulerShiftOp_eq hf₁ hf₂ (by rwa [eulerShiftOp_zero_zero]) x y

private lemma bivEulerOp_R_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {α β d c : ℂ} (h : eulerShiftOp α β d S₁ = c • S₂) (x y : ℂ) :
    bivEulerOp α β d f₁ x y = c * f₂ x y := by
  rw [← bivEulerOp_zero_zero c]
  exact bivEulerOp_eq_of_eulerShiftOp_eq hf₁ hf₂ (by rwa [eulerShiftOp_zero_zero]) x y

private lemma bivEulerOp_LR_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    (h : c • S₁ - eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₂) = 0) (x y : ℂ) :
    c * f₁ x y - bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₂) x y = 0 := by
  rw [← bivEulerOp_zero_zero c, ← bivEulerOp_zero_zero_one f₁]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero, one_smul] using h) x y

private lemma bivEulerOp_RL_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {α₁ β₁ d₁ α₂ β₂ d₂ c : ℂ}
    (h : eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ S₁) - c • S₂ = 0) (x y : ℂ) :
    bivEulerOp α₁ β₁ d₁ (bivEulerOp α₂ β₂ d₂ f₁) x y - c * f₂ x y = 0 := by
  rw [← bivEulerOp_zero_zero c, ← bivEulerOp_zero_zero_one f₂]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero, one_smul] using h) x y

private lemma bivEulerOp_LL_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c₁ α₁ β₁ d₁ c₂ α₂ β₂ d₂ : ℂ}
    (h : c₁ • eulerShiftOp α₁ β₁ d₁ S₁ - c₂ • eulerShiftOp α₂ β₂ d₂ S₂ = 0) (x y : ℂ) :
    c₁ * bivEulerOp α₁ β₁ d₁ f₁ x y - c₂ * bivEulerOp α₂ β₂ d₂ f₂ x y = 0 := by
  rw [← bivEulerOp_zero_zero c₁, ← bivEulerOp_zero_zero c₂]
  exact bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp hf₁ hf₂
    (by simpa [eulerShiftOp_zero_zero] using h) x y

private lemma bivEulerOp_RR_of {M N : ℕ} {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    {c₂ α₁ β₁ d₁ c₁ α₂ β₂ d₂ : ℂ}
    (h : c₂ • eulerShiftOp α₁ β₁ d₁ S₁ - c₁ • eulerShiftOp α₂ β₂ d₂ S₂ = 0) (x y : ℂ) :
    c₂ * bivEulerOp α₁ β₁ d₁ f₁ x y - c₁ * bivEulerOp α₂ β₂ d₂ f₂ x y = 0 :=
  bivEulerOp_LL_of hf₁ hf₂ h x y

/-! ### 2. Analytic Terminating Differential Relations for `F₄⁽¹⁾` -/

private lemma f41Eval {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivSeriesEval (T₁ + 1) (T₂ + 1) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  discreteAppellF4₁_eq_bivSeriesEval_of_t_natCast _ _ _ _ hk₁ hk₂ ht₁ ht₂ x y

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

/-- Analytic simple differential relation for `a + 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_one {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    a * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 1 a (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_one ..) x y

/-- Analytic simple differential relation for `a - 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_one {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y =
      (a - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_one ..) x y

/-- Analytic simple differential relation for `b + 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_one {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    b * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 1 b (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_one ..) x y

/-- Analytic simple differential relation for `b - 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_one {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y =
      (b - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_sub_one ..) x y

/-- Analytic simple differential relation for `c₁ - 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic simple differential relation for `c₁ + 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y =
      c₁ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic simple differential relation for `c₂ - 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  bivEulerOp_L_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic simple differential relation for `c₂ + 1` on terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y =
      c₂ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  bivEulerOp_R_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(a + 1, a - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_sub {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (a * (a - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_sub ..) x y

/-- Analytic `(a + 1, b - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_b_sub {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (a * (b - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_b_sub ..) x y

/-- Analytic `(a + 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (a * c₁) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(a + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (a * c₂) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 a
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(a + 1, b + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_b_add {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    a * bivEulerOp 1 1 b (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      b * bivEulerOp 1 1 a (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_b_add ..) x y

/-- Analytic `(a + 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    a * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₁ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(a + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    a * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_add_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(a - 1, b + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_b_add {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 1 b (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      (b * (a - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_b_add ..) x y

/-- Analytic `(a - 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(a - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(a - 1, b - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_b_sub {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (b - 1) * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 1 1 (b - 1)
        (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_b_sub ..) x y

/-- Analytic `(a - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    c₁ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic repaired `(a - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`
using `c₂ + φ` in the second operator. -/
theorem discreteAppellF4₁_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₁ (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (a - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_a_sub_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(b + 1, b - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_sub {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ))
    (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (b * (b - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 1 b
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_sub ..) x y

/-- Analytic `(b + 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    b * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₁ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(b + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    b * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(b + 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (b * c₁) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 c₁
        (bivEulerOp 1 1 b (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(b + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (b * c₂) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 0 1 c₂
        (bivEulerOp 1 1 b (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_add_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(b - 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_sub_c₁_sub a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(b - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) x y -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_sub_c₂_sub a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(b - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    c₁ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (b - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_sub_c₁_add a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic `(b - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₁ a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) x y -
      (b - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_b_sub_c₂_add a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

/-- Analytic `(c₁ - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₁ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_sub_add a b c₂ t₁ t₂ k₁ k₂ hc₁) x y

/-- Analytic repaired `(c₁ - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`
using `c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₁_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₁ - 1) * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) x y -
      (c₂ - 1) * bivEulerOp 1 0 (c₁ - 1)
        (discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_LL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_sub_c₂_sub a b t₁ t₂ k₁ k₂ hc₁ hc₂) x y

/-- Analytic repaired `(c₁ - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`
using `c₁ + θ - 1`. -/
theorem discreteAppellF4₁_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ} (hk₁ : k₁ ≠
      0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₂ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_sub_c₂_add a b t₁ t₂ k₁ k₂ hc₁ hc₂) x y

/-- Analytic `(c₁ + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ} (hk₁ : k₁ ≠
      0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    bivEulerOp 1 0 c₁
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) x y -
      (c₁ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  bivEulerOp_RL_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_add_c₂_sub a b t₁ t₂ k₁ k₂ hc₁ hc₂) x y

/-- Analytic `(c₁ + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0)
      (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 0 c₁ (discreteAppellF4₁ a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) x y -
      c₁ * bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) x y = 0 :=
  bivEulerOp_RR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₁_add_c₂_add a b t₁ t₂ k₁ k₂ hc₁ hc₂) x y

/-- Analytic `(c₂ - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T₁ T₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    (c₂ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      bivEulerOp 0 1 (c₂ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₁ a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) x y = 0 :=
  bivEulerOp_LR_of (f41Eval hk₁ hk₂ ht₁ ht₂) (f41Eval hk₁ hk₂ ht₁ ht₂)
      (discreteAppellF4₁Series_c₂_sub_add a b c₁ t₁ t₂ k₁ k₂ hc₂) x y

end F4OneAnalytic

/-! ### 3. Analytic Terminating Differential Relations for `F₄⁽²⁾` -/

private lemma f42Eval {a b c₁ c₂ t : ℂ} {k T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a b c₁ c₂ t k) x y :=
  discreteAppellF4₂_eq_bivSeriesEval_of_t_natCast _ _ _ _ hk ht x y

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

/-- Analytic simple differential relation for `a + 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_one {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    a * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y =
      bivEulerOp 1 1 a (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_one ..) x y

/-- Analytic simple differential relation for `a - 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_one {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y =
      (a - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_one ..) x y

/-- Analytic simple differential relation for `b + 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_one {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    b * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y =
      bivEulerOp 1 1 b (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_one ..) x y

/-- Analytic simple differential relation for `b - 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_one {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y =
      (b - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_sub_one ..) x y

/-- Analytic simple differential relation for `c₁ - 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k
    ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y =
      bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k
      hc₁) x y

/-- Analytic simple differential relation for `c₁ + 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y =
      c₁ * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_add_one a b c₂ t k
      hc₁) x y

/-- Analytic simple differential relation for `c₂ - 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k
    ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y =
      bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b c₁ c₂ t k) x y :=
  bivEulerOp_L_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k
      hc₂) x y

/-- Analytic simple differential relation for `c₂ + 1` on terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y =
      c₂ * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  bivEulerOp_R_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₂_add_one a b c₁ t k
      hc₂) x y

/-- Analytic `(a + 1, a - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_sub {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (a * (a - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_sub ..) x y

/-- Analytic `(a + 1, b - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_b_sub {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (a * (b - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_b_sub ..) x y

/-- Analytic `(a + 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (a * c₁) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_c₁_add a b c₂ t k
      hc₁) x y

/-- Analytic `(a + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (a * c₂) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      bivEulerOp 1 1 a
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_c₂_add a b c₁ t k
      hc₂) x y

/-- Analytic `(a + 1, b + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_b_add {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    a * bivEulerOp 1 1 b (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      b * bivEulerOp 1 1 a (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_b_add ..) x y

/-- Analytic `(a + 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    a * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₁ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_c₁_sub a b c₂ t k
      hc₁) x y

/-- Analytic `(a + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    a * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 1 a
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_add_c₂_sub a b c₁ t k
      hc₂) x y

/-- Analytic `(a - 1, b + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_b_add {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 1 b (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      (b * (a - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_b_add ..) x y

/-- Analytic `(a - 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_c₁_sub a b c₂ t k
      hc₁) x y

/-- Analytic `(a - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (a - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k)) x y -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_c₂_sub a b c₁ t k
      hc₂) x y

/-- Analytic `(a - 1, b - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_b_sub {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (b - 1) * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 1 1 (b - 1)
        (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_b_sub ..) x y

/-- Analytic `(a - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    c₁ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_c₁_add a b c₂ t k
      hc₁) x y

/-- Analytic repaired `(a - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`
using `c₂ + φ` in the second operator. -/
theorem discreteAppellF4₂_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 1 (a - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ t k) x y -
      (a - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_a_sub_c₂_add a b c₁ t k
      hc₂) x y

/-- Analytic `(b + 1, b - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_sub {T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (b * (b - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 1 1 b
        (bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_sub ..) x y

/-- Analytic `(b + 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    b * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₁ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_c₁_sub a b c₂ t k
      hc₁) x y

/-- Analytic `(b + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    b * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 1 b
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_c₂_sub a b c₁ t k
      hc₂) x y

/-- Analytic `(b + 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (b * c₁) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 1 0 c₁
        (bivEulerOp 1 1 b (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_c₁_add a b c₂ t k
      hc₁) x y

/-- Analytic `(b + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (b * c₂) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 0 1 c₂
        (bivEulerOp 1 1 b (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_add_c₂_add a b c₁ t k
      hc₂) x y

/-- Analytic `(b - 1, c₁ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_sub_c₁_sub a b c₂ t k
      hc₁) x y

/-- Analytic `(b - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk :
    k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 1 (b - 1)
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k)) x y -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_sub_c₂_sub a b c₁ t k
      hc₂) x y

/-- Analytic `(b - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    c₁ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y -
      (b - 1) * bivEulerOp 1 0 c₁
        (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_sub_c₁_add a b c₂ t k
      hc₁) x y

/-- Analytic `(b - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
    0) (ht : t = (T : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 1 (b - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ t k) x y -
      (b - 1) * bivEulerOp 0 1 c₂
        (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_b_sub_c₂_add a b c₁ t k
      hc₂) x y

/-- Analytic `(c₁ - 1, c₁ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k
    ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₁ * (c₁ - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_sub_add a b c₂ t k
      hc₁) x y

/-- Analytic repaired `(c₁ - 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`
using `c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₂_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠
      0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₁ - 1) * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b (c₁ - 1) c₂ t k) x y -
      (c₂ - 1) * bivEulerOp 1 0 (c₁ - 1)
        (discreteAppellF4₂ a b c₁ (c₂ - 1) t k) x y = 0 :=
  bivEulerOp_LL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_sub_c₂_sub a b t k
      hc₁ hc₂) x y

/-- Analytic repaired `(c₁ - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`
using `c₁ + θ - 1`. -/
theorem discreteAppellF4₂_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠ 0)
      (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₂ * (c₁ - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y -
      bivEulerOp 1 0 (c₁ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_sub_c₂_add a b t k
      hc₁ hc₂) x y

/-- Analytic `(c₁ + 1, c₂ - 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠ 0)
      (ht : t = (T : ℂ)) (x y : ℂ) :
    bivEulerOp 1 0 c₁
        (bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a b (c₁ + 1) c₂ t k)) x y -
      (c₁ * (c₂ - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  bivEulerOp_RL_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_add_c₂_sub a b t k
      hc₁ hc₂) x y

/-- Analytic `(c₁ + 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {T : ℕ} (hk : k ≠ 0) (ht :
      t = (T : ℂ)) (x y : ℂ) :
    c₂ * bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y -
      c₁ * bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  bivEulerOp_RR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₁_add_c₂_add a b t k
      hc₁ hc₂) x y

/-- Analytic `(c₂ - 1, c₂ + 1)` differential recursion for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {T : ℕ} (hk : k
    ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    (c₂ * (c₂ - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y -
      bivEulerOp 0 1 (c₂ - 1)
        (bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k)) x y = 0 :=
  bivEulerOp_LR_of (f42Eval hk ht) (f42Eval hk ht) (discreteAppellF4₂Series_c₂_sub_add a b c₁ t k
      hc₂) x y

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
`discreteAppellF4₁` are jointly inhabited inside Horn's domain with nontrivial evaluation at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (2, 3, 2, 3, 1, 1, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_diff_witness :
    (2 * ((2 : ℂ) - 1)) * discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₁ (2 - 1) 3 2 3 1 1 1 1)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₁_a_add_sub 2 3 2 3 1 1 1 1 (T₁ := 1) (T₂ := 1)
    one_ne_zero one_ne_zero (by norm_num) (by norm_num) (1 / 9) (1 / 9), ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 1) (T₂ := 1) (2 + 1) 3 2 3
    one_ne_zero one_ne_zero (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the analytic differential recursion relations for
`discreteAppellF4₂` are jointly inhabited inside Horn's domain with nontrivial evaluation at
`(a, b, c₁, c₂, t, k, x, y) = (2, 3, 2, 3, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_diff_witness :
    (2 * ((2 : ℂ) - 1)) * discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) -
      bivEulerOp 1 1 2 (bivEulerOp 1 1 (2 - 1)
        (discreteAppellF4₂ (2 - 1) 3 2 3 1 1)) (1 / 9) (1 / 9) = 0 ∧
      discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  refine ⟨discreteAppellF4₂_a_add_sub 2 3 2 3 1 1 (T := 1) one_ne_zero (by norm_num)
    (1 / 9) (1 / 9), ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 1) (2 + 1) 3 2 3 one_ne_zero (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

end Hypergeometric
