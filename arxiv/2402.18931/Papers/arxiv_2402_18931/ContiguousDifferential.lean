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

public import Papers.arxiv_2402_18931.Defs

/-!
# Discrete Analogues $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$:
Differential Contiguous and Recursion Relations

Formal `MvPowerSeries (Fin 2) ℂ` simple differential relations, all 28 pairwise first- and
second-order differential recursion relations, bivariate Euler-operator bridges, and literal-formula
counterexamples for $\mathcal{F}_4^{(1)}$ and $\mathcal{F}_4^{(2)}$ from Sections 5 and 6.2 of
Dwivedi and Sahai (`arXiv:2402.18931v2`). Analytic terminating counterparts live in
`AnalyticDifferential`.

## Main declarations

* `Papers.arxiv_2402_18931.eulerShiftOp`, `Papers.arxiv_2402_18931.eulerShiftOp_def`,
  `Papers.arxiv_2402_18931.eulerShiftOp_apply`, `Papers.arxiv_2402_18931.coeff_eulerShiftOp`,
  `Papers.arxiv_2402_18931.eulerShiftOp_zero_zero`, `Papers.arxiv_2402_18931.eulerShiftOp_comm`.
* `Papers.arxiv_2402_18931.bivSeriesEval`, `Papers.arxiv_2402_18931.bivSeriesEval_def`,
  `Papers.arxiv_2402_18931.bivSeriesEval_zero`, `Papers.arxiv_2402_18931.bivSeriesEval_smul`,
  `Papers.arxiv_2402_18931.bivSeriesEval_sub`, `Papers.arxiv_2402_18931.bivEulerOp`,
  `Papers.arxiv_2402_18931.bivEulerOp_def`, `Papers.arxiv_2402_18931.bivEulerOp_zero_zero`,
  `Papers.arxiv_2402_18931.bivEulerOp_bivSeriesEval`,
  `Papers.arxiv_2402_18931.bivEulerOp_eq_of_eulerShiftOp_eq`,
  `Papers.arxiv_2402_18931.bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_bivSeriesEval_of_support`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_eq_bivSeriesEval_of_t_natCast`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_eq_bivSeriesEval_of_support`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_eq_bivSeriesEval_of_t_natCast`.
* Formal relations for `discreteAppellF4₁Series` (`discreteAppellF4₁Series_a_add_one` through
  `discreteAppellF4₁Series_c₂_add_one` and all 28 pairwise recursions) and literal-formula
  counterexamples (`discreteAppellF4₁Series_a_sub_c₂_add_literal_ne`,
  `discreteAppellF4₁Series_c₁_sub_c₂_sub_literal_ne`,
  `discreteAppellF4₁Series_c₁_sub_c₂_add_literal_ne`).
* Formal relations for `discreteAppellF4₂Series` (`discreteAppellF4₂Series_a_add_one` through
  `discreteAppellF4₂Series_c₂_add_one` and all 28 pairwise recursions) and literal-formula
  counterexamples (`discreteAppellF4₂Series_a_sub_c₂_add_literal_ne`,
  `discreteAppellF4₂Series_c₁_sub_c₂_sub_literal_ne`,
  `discreteAppellF4₂Series_c₁_sub_c₂_add_literal_ne`).

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 5 (`lines 539–546`): 8 simple differential relations for `discreteAppellF4₁Series`.
  - Section 5 (`lines 550–577`): 28 pairwise differential recursion relations for
    `discreteAppellF4₁Series` (including the omitted `(a - 1, c₂ - 1)` pair).
  - Section 6.2 (`lines 780–787`): 8 simple differential relations for `discreteAppellF4₂Series`.
  - Section 6.2 (`lines 791–818`): 28 pairwise differential recursion relations for
    `discreteAppellF4₂Series` (including the omitted `(a - 1, c₂ - 1)` pair).

## Formalization Notes

* Section 5 (`line 559`) and Section 6.2 (`line 800`) of `arXiv:2402.18931v2` duplicate the
  `(a + 1, c₂ - 1)` relation (lines 556 and 797) and omit the `(a - 1, c₂ - 1)` pair; both
  missing pairs are proved as `discreteAppellF4₁Series_a_sub_c₂_sub` and
  `discreteAppellF4₂Series_a_sub_c₂_sub`.
* Section 5 (`line 562`) and Section 6.2 (`line 803`) write `(c₁ + \phi)` in place of
  `(c₂ + \phi)` in the `(a - 1, c₂ + 1)` relation; repaired in
  `discreteAppellF4₁Series_a_sub_c₂_add` and `discreteAppellF4₂Series_a_sub_c₂_add`, and refuted
  literally by `discreteAppellF4₁Series_a_sub_c₂_add_literal_ne` and
  `discreteAppellF4₂Series_a_sub_c₂_add_literal_ne`.
* Section 5 (`lines 573–574`) and Section 6.2 (`lines 814–815`) write `(c₁ + \phi - 1)` in place
  of `(c₁ + \theta - 1)` in the `(c₁ - 1, c₂ - 1)` and `(c₁ - 1, c₂ + 1)` relations; repaired in
  `discreteAppellF4₁Series_c₁_sub_c₂_sub`, `discreteAppellF4₁Series_c₁_sub_c₂_add`,
  `discreteAppellF4₂Series_c₁_sub_c₂_sub`, and `discreteAppellF4₂Series_c₁_sub_c₂_add`, and refuted
  literally by the corresponding `*_literal_ne` counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset

/-! ### 1. Bivariate Euler Shift Operators and Analytic Transfer -/

/-- Affine bivariate formal Euler operator
`α • coordEulerOp 0 + β • coordEulerOp 1 + c • id` on `MvPowerSeries (Fin 2) ℂ`. -/
@[expose] def eulerShiftOp (α β c : ℂ) :
    MvPowerSeries (Fin 2) ℂ →ₗ[ℂ] MvPowerSeries (Fin 2) ℂ :=
  α • MvPowerSeries.coordEulerOp 0 + β • MvPowerSeries.coordEulerOp 1 + c • LinearMap.id

/-- Definitional expansion of `Papers.arxiv_2402_18931.eulerShiftOp`. -/
theorem eulerShiftOp_def (α β c : ℂ) :
    eulerShiftOp α β c =
      α • MvPowerSeries.coordEulerOp 0 + β • MvPowerSeries.coordEulerOp 1 + c • LinearMap.id :=
  rfl

/-- Application formula for `Papers.arxiv_2402_18931.eulerShiftOp`. -/
theorem eulerShiftOp_apply (α β c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    eulerShiftOp α β c f =
      α • MvPowerSeries.coordEulerOp 0 f + β • MvPowerSeries.coordEulerOp 1 f + c • f :=
  rfl

/-- Coefficient extraction for `Papers.arxiv_2402_18931.eulerShiftOp`. -/
@[simp, grind =]
theorem coeff_eulerShiftOp (α β c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (eulerShiftOp α β c f) =
      (c + α * (nu 0 : ℂ) + β * (nu 1 : ℂ)) * MvPowerSeries.coeff nu f := by
  rw [eulerShiftOp_apply, map_add, map_add, map_smul, map_smul, map_smul,
    MvPowerSeries.coeff_coordEulerOp, MvPowerSeries.coeff_coordEulerOp, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `Papers.arxiv_2402_18931.eulerShiftOp 0 0 c` reduces to scalar multiplication by `c`. -/
@[simp, grind =]
theorem eulerShiftOp_zero_zero (c : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    eulerShiftOp 0 0 c f = c • f := by
  rw [eulerShiftOp_apply]
  simp

/-- Any two `Papers.arxiv_2402_18931.eulerShiftOp` operators commute on `MvPowerSeries (Fin 2) ℂ`.
-/
theorem eulerShiftOp_comm (α₁ β₁ c₁ α₂ β₂ c₂ : ℂ) (f : MvPowerSeries (Fin 2) ℂ) :
    eulerShiftOp α₁ β₁ c₁ (eulerShiftOp α₂ β₂ c₂ f) =
      eulerShiftOp α₂ β₂ c₂ (eulerShiftOp α₁ β₁ c₁ f) := by
  ext nu
  simp only [coeff_eulerShiftOp]
  ring

private lemma pair_elim_LL {c₁ c₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    {f f₁ f₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : c₁ • f₁ = eulerShiftOp α₁ β₁ d₁ f)
    (h₂ : c₂ • f₂ = eulerShiftOp α₂ β₂ d₂ f) :
    c₁ • eulerShiftOp α₂ β₂ d₂ f₁ - c₂ • eulerShiftOp α₁ β₁ d₁ f₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id)
    (eulerShiftOp α₁ β₁ d₁) (c₂ • LinearMap.id) (eulerShiftOp α₂ β₂ d₂)
    (eulerShiftOp_comm _ _ _ _ _ _ f) h₁ h₂
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, map_smul] using h

private lemma pair_elim_LR {c₁ c₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    {f f₁ f₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : c₁ • f₁ = eulerShiftOp α₁ β₁ d₁ f)
    (h₂ : eulerShiftOp α₂ β₂ d₂ f₂ = c₂ • f) :
    (c₁ * c₂) • f₁ - eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ f₂) = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id)
    (eulerShiftOp α₁ β₁ d₁) (eulerShiftOp α₂ β₂ d₂) (c₂ • LinearMap.id)
    (by simp [map_smul]) h₁ h₂
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_comm c₂ c₁] using h

private lemma pair_elim_LR_comm {c₁ c₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    {f f₁ f₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : c₁ • f₁ = eulerShiftOp α₁ β₁ d₁ f)
    (h₂ : eulerShiftOp α₂ β₂ d₂ f₂ = c₂ • f) :
    (c₁ * c₂) • f₁ - eulerShiftOp α₂ β₂ d₂ (eulerShiftOp α₁ β₁ d₁ f₂) = 0 := by
  rw [eulerShiftOp_comm]
  exact pair_elim_LR h₁ h₂

private lemma pair_elim_RL {c₁ c₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    {f f₁ f₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : eulerShiftOp α₁ β₁ d₁ f₁ = c₁ • f)
    (h₂ : c₂ • f₂ = eulerShiftOp α₂ β₂ d₂ f) :
    eulerShiftOp α₁ β₁ d₁ (eulerShiftOp α₂ β₂ d₂ f₁) - (c₁ * c₂) • f₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (eulerShiftOp α₁ β₁ d₁)
    (c₁ • LinearMap.id) (c₂ • LinearMap.id) (eulerShiftOp α₂ β₂ d₂)
    (by simp [map_smul]) h₁ h₂
  rw [eulerShiftOp_comm]
  simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] using h

private lemma pair_elim_RR {c₁ c₂ α₁ β₁ d₁ α₂ β₂ d₂ : ℂ}
    {f f₁ f₂ : MvPowerSeries (Fin 2) ℂ}
    (h₁ : eulerShiftOp α₁ β₁ d₁ f₁ = c₁ • f)
    (h₂ : eulerShiftOp α₂ β₂ d₂ f₂ = c₂ • f) :
    c₂ • eulerShiftOp α₁ β₁ d₁ f₁ - c₁ • eulerShiftOp α₂ β₂ d₂ f₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (eulerShiftOp α₁ β₁ d₁)
    (c₁ • LinearMap.id) (eulerShiftOp α₂ β₂ d₂) (c₂ • LinearMap.id)
    (by simp [smul_smul, mul_comm]) h₁ h₂
  simpa only [LinearMap.smul_apply, LinearMap.id_apply] using h

private lemma add_ne_zero_of_sub_one_add_ne_zero {c : ℂ}
    (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) : c + (n : ℂ) ≠ 0 := by
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc (n + 1)

/-- Finite rectangular polynomial evaluation of a bivariate formal power series in
`MvPowerSeries (Fin 2) ℂ`. -/
@[expose] def bivSeriesEval (M N : ℕ) (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) : ℂ :=
  ∑ m ∈ range M, ∑ n ∈ range N,
    MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S * x ^ m * y ^ n

/-- Definitional expansion of `Papers.arxiv_2402_18931.bivSeriesEval`. -/
theorem bivSeriesEval_def (M N : ℕ) (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivSeriesEval M N S x y = ∑ m ∈ range M, ∑ n ∈ range N,
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) S * x ^ m * y ^ n :=
  rfl

/-- `Papers.arxiv_2402_18931.bivSeriesEval` vanishes on the zero power series. -/
@[simp, grind =]
theorem bivSeriesEval_zero (M N : ℕ) (x y : ℂ) : bivSeriesEval M N 0 x y = 0 := by
  simp [bivSeriesEval_def]

/-- Scalar multiplication compatibility of `Papers.arxiv_2402_18931.bivSeriesEval`. -/
@[simp, grind =]
theorem bivSeriesEval_smul (M N : ℕ) (c : ℂ) (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivSeriesEval M N (c • S) x y = c * bivSeriesEval M N S x y := by
  simp only [bivSeriesEval_def, map_smul, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction compatibility of `Papers.arxiv_2402_18931.bivSeriesEval`. -/
@[simp, grind =]
theorem bivSeriesEval_sub (M N : ℕ) (S₁ S₂ : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivSeriesEval M N (S₁ - S₂) x y = bivSeriesEval M N S₁ x y - bivSeriesEval M N S₂ x y := by
  simp only [bivSeriesEval_def, map_sub, sub_mul, sum_sub_distrib]

/-- Analytic bivariate Euler shift operator `α * (x ∂/∂x) + β * (y ∂/∂y) + c` on `ℂ → ℂ → ℂ`. -/
@[expose] def bivEulerOp (α β c : ℂ) (f : ℂ → ℂ → ℂ) (x y : ℂ) : ℂ :=
  α * (x * deriv (fun u ↦ f u y) x) + β * (y * deriv (fun v ↦ f x v) y) + c * f x y

/-- Definitional expansion of `Papers.arxiv_2402_18931.bivEulerOp`. -/
theorem bivEulerOp_def (α β c : ℂ) (f : ℂ → ℂ → ℂ) (x y : ℂ) :
    bivEulerOp α β c f x y =
      α * (x * deriv (fun u ↦ f u y) x) + β * (y * deriv (fun v ↦ f x v) y) + c * f x y :=
  rfl

/-- `Papers.arxiv_2402_18931.bivEulerOp 0 0 c` reduces to pointwise multiplication by `c`. -/
@[simp, grind =]
theorem bivEulerOp_zero_zero (c : ℂ) (f : ℂ → ℂ → ℂ) (x y : ℂ) :
    bivEulerOp 0 0 c f x y = c * f x y := by
  simp [bivEulerOp_def]

private lemma single_pair_eval_zero (m n : ℕ) :
    ((Finsupp.single 0 m + Finsupp.single 1 n : Fin 2 →₀ ℕ) 0) = m := by
  simp

private lemma single_pair_eval_one (m n : ℕ) :
    ((Finsupp.single 0 m + Finsupp.single 1 n : Fin 2 →₀ ℕ) 1) = n := by
  simp

/-- Compatibility of `Papers.arxiv_2402_18931.bivEulerOp` with
`Papers.arxiv_2402_18931.eulerShiftOp` on finite
bivariate polynomial evaluations `Papers.arxiv_2402_18931.bivSeriesEval`. -/
theorem bivEulerOp_bivSeriesEval (M N : ℕ) (α β c : ℂ)
    (S : MvPowerSeries (Fin 2) ℂ) (x y : ℂ) :
    bivEulerOp α β c (bivSeriesEval M N S) x y =
      bivSeriesEval M N (eulerShiftOp α β c S) x y := by
  simp only [bivEulerOp_def, bivSeriesEval_def,
    bivariateFinsetSum_mul_deriv_fst, bivariateFinsetSum_mul_deriv_snd,
    coeff_eulerShiftOp, single_pair_eval_zero, single_pair_eval_one, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ by ring

/-- Analytic operator transfer for equal `eulerShiftOp` actions on finite-support series. -/
theorem bivEulerOp_eq_of_eulerShiftOp_eq {M N : ℕ} {α₁ β₁ c₁ α₂ β₂ c₂ : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    (heq : eulerShiftOp α₁ β₁ c₁ S₁ = eulerShiftOp α₂ β₂ c₂ S₂) (x y : ℂ) :
    bivEulerOp α₁ β₁ c₁ f₁ x y = bivEulerOp α₂ β₂ c₂ f₂ x y := by
  have hfn₁ : f₁ = bivSeriesEval M N S₁ := funext fun u ↦ funext (hf₁ u)
  have hfn₂ : f₂ = bivSeriesEval M N S₂ := funext fun u ↦ funext (hf₂ u)
  rw [hfn₁, hfn₂, bivEulerOp_bivSeriesEval, bivEulerOp_bivSeriesEval, heq]

/-- Analytic pairwise differential recursion transfer from `MvPowerSeries` identities on finite
bivariate polynomial evaluations. -/
theorem bivEulerOp_pair_sub_eq_zero_of_eulerShiftOp {M N : ℕ}
    {α₁ β₁ c₁ α₂ β₂ c₂ γ₁ δ₁ d₁ γ₂ δ₂ d₂ : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ} {S₁ S₂ : MvPowerSeries (Fin 2) ℂ}
    (hf₁ : ∀ x y, f₁ x y = bivSeriesEval M N S₁ x y)
    (hf₂ : ∀ x y, f₂ x y = bivSeriesEval M N S₂ x y)
    (heq : eulerShiftOp α₁ β₁ c₁ (eulerShiftOp α₂ β₂ c₂ S₁) -
      eulerShiftOp γ₁ δ₁ d₁ (eulerShiftOp γ₂ δ₂ d₂ S₂) = 0) (x y : ℂ) :
    bivEulerOp α₁ β₁ c₁ (bivEulerOp α₂ β₂ c₂ f₁) x y -
      bivEulerOp γ₁ δ₁ d₁ (bivEulerOp γ₂ δ₂ d₂ f₂) x y = 0 := by
  have hfn₁ : f₁ = bivSeriesEval M N S₁ := funext fun u ↦ funext (hf₁ u)
  have hfn₂ : f₂ = bivSeriesEval M N S₂ := funext fun u ↦ funext (hf₂ u)
  have h1 : bivEulerOp α₂ β₂ c₂ f₁ = bivSeriesEval M N (eulerShiftOp α₂ β₂ c₂ S₁) := by
    ext u v; rw [hfn₁, bivEulerOp_bivSeriesEval]
  have h2 : bivEulerOp γ₂ δ₂ d₂ f₂ = bivSeriesEval M N (eulerShiftOp γ₂ δ₂ d₂ S₂) := by
    ext u v; rw [hfn₂, bivEulerOp_bivSeriesEval]
  rw [h1, h2, bivEulerOp_bivSeriesEval, bivEulerOp_bivSeriesEval, ← bivSeriesEval_sub, heq,
    bivSeriesEval_zero]

/-- Support-based polynomial evaluation bridge for `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_eq_bivSeriesEval_of_support {a b c₁ c₂ t₁ t₂ : ℂ} {k₁ k₂ M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₁Coeff a b c₁ c₂ t₁ t₂ k₁ k₂ m n = 0)
    (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivSeriesEval M N (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) x y := by
  rw [discreteAppellF4₁_eq_sum_of_support hsupp, bivSeriesEval_def]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [coeff_discreteAppellF4₁Series, single_pair_eval_zero, single_pair_eval_one]

/-- Polynomial evaluation bridge for `discreteAppellF4₁` when `k₁, k₂ ≠ 0` and `t₁, t₂ ∈ ℕ`. -/
theorem discreteAppellF4₁_eq_bivSeriesEval_of_t_natCast (a b c₁ c₂ : ℂ) {t₁ t₂ : ℂ}
    {k₁ k₂ T₁ T₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ)) (x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivSeriesEval (T₁ + 1) (T₂ + 1) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) x y :=
  discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ h ↦ h.elim
    (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le a b c₁ c₂ t₂ hk₁ ht₁ hm)
    (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le a b c₁ c₂ t₁ hk₂ ht₂ hn)) x y

/-- Support-based polynomial evaluation bridge for `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_eq_bivSeriesEval_of_support {a b c₁ c₂ t : ℂ} {k M N : ℕ}
    (hsupp : ∀ m n, M ≤ m ∨ N ≤ n → discreteAppellF4₂Coeff a b c₁ c₂ t k m n = 0)
    (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      bivSeriesEval M N (discreteAppellF4₂Series a b c₁ c₂ t k) x y := by
  rw [discreteAppellF4₂_eq_sum_of_support hsupp, bivSeriesEval_def]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [coeff_discreteAppellF4₂Series, single_pair_eval_zero, single_pair_eval_one]

/-- Polynomial evaluation bridge for `discreteAppellF4₂` when `k ≠ 0` and `t ∈ ℕ`. -/
theorem discreteAppellF4₂_eq_bivSeriesEval_of_t_natCast (a b c₁ c₂ : ℂ) {t : ℂ}
    {k T : ℕ} (hk : k ≠ 0) (ht : t = (T : ℂ)) (x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ t k x y =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a b c₁ c₂ t k) x y :=
  discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le a b c₁ c₂ hk ht (by omega)) x y

/-! ### 2. Differential Contiguous and Recursion Relations for `F₄⁽¹⁾` -/

section F4OneSeries

variable (a b c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ)

/-- Simple differential relation for `a + 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_one :
    a • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ =
      eulerShiftOp 1 1 a (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [discreteAppellF4₁Coeff_a_add_one]
  ring

/-- Simple differential relation for `a - 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_one :
    eulerShiftOp 1 1 (a - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) =
      (a - 1) • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [show a - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = a + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₁Coeff_a_sub_one]

/-- Simple differential relation for `b + 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_one :
    b • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ =
      eulerShiftOp 1 1 b (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [discreteAppellF4₁Coeff_b_add_one]
  ring

/-- Simple differential relation for `b - 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_sub_one :
    eulerShiftOp 1 1 (b - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) =
      (b - 1) • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [show b - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = b + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₁Coeff_b_sub_one]

/-- Simple differential relation for `c₁ - 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ =
      eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [discreteAppellF4₁Coeff_c₁_sub_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₁ (nu 0))]
  ring

/-- Simple differential relation for `c₁ + 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 0 c₁ (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) =
      c₁ • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [← discreteAppellF4₁Coeff_c₁_add_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0) (hc₁ (nu 0))]
  ring

/-- Simple differential relation for `c₂ - 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ - 1) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ =
      eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [discreteAppellF4₁Coeff_c₂_sub_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₂ (nu 1))]
  ring

/-- Simple differential relation for `c₂ + 1` on `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    eulerShiftOp 0 1 c₂ (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) =
      c₂ • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series]
  rw [← discreteAppellF4₁Coeff_c₂_add_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0) (hc₂ (nu 1))]
  ring

/-- Pairwise `(a + 1, a - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_sub :
    (a * (a - 1)) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 1 (a - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(a + 1, b - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_b_sub :
    (a * (b - 1)) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 1 (b - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(a + 1, c₁ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (a * c₁) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 0 c₁ (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(a + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (a * c₂) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 1 a
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(a + 1, b + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_b_add :
    a • eulerShiftOp 1 1 b (discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      b • eulerShiftOp 1 1 a (discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(a + 1, c₁ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      (c₁ - 1) • eulerShiftOp 1 1 a
        (discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(a + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      (c₂ - 1) • eulerShiftOp 1 1 a
        (discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(a - 1, b + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_b_add :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 1 1 b (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) -
      (b * (a - 1)) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm b (a - 1)]
  exact pair_elim_RL (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(a - 1, c₁ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) -
      ((c₁ - 1) * (a - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₁ - 1) (a - 1)]
  exact pair_elim_RL (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(a - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂)) -
      ((c₂ - 1) * (a - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₂ - 1) (a - 1)]
  exact pair_elim_RL (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(a - 1, b - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_b_sub :
    (b - 1) • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      (a - 1) • eulerShiftOp 1 1 (b - 1)
        (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(a - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      (a - 1) • eulerShiftOp 1 0 c₁
        (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Repaired pairwise `(a - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`
using `c₂ + φ` in the second operator. -/
theorem discreteAppellF4₁Series_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₁Series (a - 1) b c₁ c₂ t₁ t₂ k₁ k₂) -
      (a - 1) • eulerShiftOp 0 1 c₂
        (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_a_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(b + 1, b - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_sub :
    (b * (b - 1)) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 1 b
        (eulerShiftOp 1 1 (b - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)

/-- Pairwise `(b + 1, c₁ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) -
      (c₁ - 1) • eulerShiftOp 1 1 b
        (discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(b + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂) -
      (c₂ - 1) • eulerShiftOp 1 1 b
        (discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(b + 1, c₁ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (b * c₁) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 0 c₁
        (eulerShiftOp 1 1 b (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR_comm (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(b + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (b * c₂) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 0 1 c₂
        (eulerShiftOp 1 1 b (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) = 0 :=
  pair_elim_LR_comm (discreteAppellF4₁Series_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(b - 1, c₁ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (b - 1)
        (eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) -
      ((c₁ - 1) * (b - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₁ - 1) (b - 1)]
  exact pair_elim_RL (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(b - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (b - 1)
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂)) -
      ((c₂ - 1) * (b - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₂ - 1) (b - 1)]
  exact pair_elim_RL (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(b - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • eulerShiftOp 1 1 (b - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) -
      (b - 1) • eulerShiftOp 1 0 c₁
        (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)

/-- Pairwise `(b - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 1 (b - 1) (discreteAppellF4₁Series a (b - 1) c₁ c₂ t₁ t₂ k₁ k₂) -
      (b - 1) • eulerShiftOp 0 1 c₂
        (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_b_sub_one a b c₁ c₂ t₁ t₂ k₁ k₂)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(c₁ - 1, c₁ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ * (c₁ - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 0 (c₁ - 1)
        (eulerShiftOp 1 0 c₁ (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) = 0 := by
  rw [mul_comm c₁ (c₁ - 1)]
  exact pair_elim_LR (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)
    (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂
      (add_ne_zero_of_sub_one_add_ne_zero hc₁))

/-- Repaired pairwise `(c₁ - 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`
using `c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₁Series_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂) -
      (c₂ - 1) • eulerShiftOp 1 0 (c₁ - 1)
        (discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_LL (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Repaired pairwise `(c₁ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`
using `c₁ + θ - 1`. -/
theorem discreteAppellF4₁Series_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (c₂ * (c₁ - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ -
      eulerShiftOp 1 0 (c₁ - 1)
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) = 0 := by
  rw [mul_comm c₂ (c₁ - 1)]
  exact pair_elim_LR (discreteAppellF4₁Series_c₁_sub_one a b c₂ t₁ t₂ k₁ k₂ hc₁)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(c₁ + 1, c₂ - 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 0 c₁
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂)) -
      (c₁ * (c₂ - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 :=
  pair_elim_RL (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)
    (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(c₁ + 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 0 c₁ (discreteAppellF4₁Series a b (c₁ + 1) c₂ t₁ t₂ k₁ k₂) -
      c₁ • eulerShiftOp 0 1 c₂ (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂) = 0 :=
  pair_elim_RR (discreteAppellF4₁Series_c₁_add_one a b c₂ t₁ t₂ k₁ k₂ hc₁)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂ hc₂)

/-- Pairwise `(c₂ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ * (c₂ - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ -
      eulerShiftOp 0 1 (c₂ - 1)
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₁Series a b c₁ (c₂ + 1) t₁ t₂ k₁ k₂)) = 0 := by
  rw [mul_comm c₂ (c₂ - 1)]
  exact pair_elim_LR (discreteAppellF4₁Series_c₂_sub_one a b c₁ t₁ t₂ k₁ k₂ hc₂)
    (discreteAppellF4₁Series_c₂_add_one a b c₁ t₁ t₂ k₁ k₂
      (add_ne_zero_of_sub_one_add_ne_zero hc₂))

end F4OneSeries

private lemma coeff_f41_one_zero (c₁ c₂ : ℂ) :
    discreteAppellF4₁Coeff 1 1 c₁ c₂ 1 1 1 1 1 0 = 1 / c₁ := by
  simp [discreteAppellF4₁Coeff_def]

/-- Counterexample refuting the `(a - 1, c₂ + 1)` differential formula with `c₁ + φ` in place
of `c₂ + φ` at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂) = (2, 1, 2, 3, 1, 1, 1, 1)`. -/
theorem discreteAppellF4₁Series_a_sub_c₂_add_literal_ne :
    (3 : ℂ) • eulerShiftOp 1 1 (2 - 1) (discreteAppellF4₁Series 1 1 2 3 1 1 1 1) -
      ((2 : ℂ) - 1) • eulerShiftOp 0 1 2 (discreteAppellF4₁Series 2 1 2 4 1 1 1 1) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff 0) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero,
    discreteAppellF4₁Coeff_zero_zero, MvPowerSeries.coeff_zero] at hc
  norm_num at hc

/-- Counterexample refuting the `(c₁ - 1, c₂ - 1)` differential formula with `c₁ + φ - 1` in
place of `c₁ + θ - 1` at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂) = (1, 1, 2, 3, 1, 1, 1, 1)`. -/
theorem discreteAppellF4₁Series_c₁_sub_c₂_sub_literal_ne :
    ((2 : ℂ) - 1) • eulerShiftOp 0 1 (3 - 1) (discreteAppellF4₁Series 1 1 1 3 1 1 1 1) -
      ((3 : ℂ) - 1) • eulerShiftOp 0 1 (2 - 1)
        (discreteAppellF4₁Series 1 1 2 2 1 1 1 1) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    coeff_f41_one_zero] at hc
  norm_num at hc

/-- Counterexample refuting the `(c₁ - 1, c₂ + 1)` differential formula with `c₁ + φ - 1` in
place of `c₁ + θ - 1` at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂) = (1, 1, 2, 3, 1, 1, 1, 1)`. -/
theorem discreteAppellF4₁Series_c₁_sub_c₂_add_literal_ne :
    ((3 : ℂ) * (2 - 1)) • discreteAppellF4₁Series 1 1 1 3 1 1 1 1 -
      eulerShiftOp 0 1 (2 - 1)
        (eulerShiftOp 0 1 3 (discreteAppellF4₁Series 1 1 2 4 1 1 1 1)) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₁Series,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    coeff_f41_one_zero] at hc
  norm_num at hc

/-! ### 3. Differential Contiguous and Recursion Relations for `F₄⁽²⁾` -/

section F4TwoSeries

variable (a b c₁ c₂ t : ℂ) (k : ℕ)

/-- Simple differential relation for `a + 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_one :
    a • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k =
      eulerShiftOp 1 1 a (discreteAppellF4₂Series a b c₁ c₂ t k) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [discreteAppellF4₂Coeff_a_add_one]
  ring

/-- Simple differential relation for `a - 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_one :
    eulerShiftOp 1 1 (a - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k) =
      (a - 1) • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [show a - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = a + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₂Coeff_a_sub_one]

/-- Simple differential relation for `b + 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_one :
    b • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k =
      eulerShiftOp 1 1 b (discreteAppellF4₂Series a b c₁ c₂ t k) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [discreteAppellF4₂Coeff_b_add_one]
  ring

/-- Simple differential relation for `b - 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_sub_one :
    eulerShiftOp 1 1 (b - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k) =
      (b - 1) • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [show b - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = b + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₂Coeff_b_sub_one]

/-- Simple differential relation for `c₁ - 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₁_sub_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k =
      eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series a b c₁ c₂ t k) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [discreteAppellF4₂Coeff_c₁_sub_one _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₁ (nu 0))]
  ring

/-- Simple differential relation for `c₁ + 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₁_add_one {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) =
      c₁ • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [← discreteAppellF4₂Coeff_c₁_add_one _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0) (hc₁ (nu 0))]
  ring

/-- Simple differential relation for `c₂ - 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₂_sub_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ - 1) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k =
      eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a b c₁ c₂ t k) := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [discreteAppellF4₂Coeff_c₂_sub_one _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₂ (nu 1))]
  ring

/-- Simple differential relation for `c₂ + 1` on `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₂_add_one {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) =
      c₂ • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  simp only [map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series]
  rw [← discreteAppellF4₂Coeff_c₂_add_one _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0) (hc₂ (nu 1))]
  ring

/-- Pairwise `(a + 1, a - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_sub :
    (a * (a - 1)) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 1 (a - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k)) = 0 :=
  pair_elim_LR (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)

/-- Pairwise `(a + 1, b - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_b_sub :
    (a * (b - 1)) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 1 (b - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k)) = 0 :=
  pair_elim_LR (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)

/-- Pairwise `(a + 1, c₁ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (a * c₁) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      eulerShiftOp 1 1 a
        (eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k)) = 0 :=
  pair_elim_LR (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)

/-- Pairwise `(a + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (a * c₂) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      eulerShiftOp 1 1 a
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k)) = 0 :=
  pair_elim_LR (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(a + 1, b + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_b_add :
    a • eulerShiftOp 1 1 b (discreteAppellF4₂Series (a + 1) b c₁ c₂ t k) -
      b • eulerShiftOp 1 1 a (discreteAppellF4₂Series a (b + 1) c₁ c₂ t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)

/-- Pairwise `(a + 1, c₁ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series (a + 1) b c₁ c₂ t k) -
      (c₁ - 1) • eulerShiftOp 1 1 a
        (discreteAppellF4₂Series a b (c₁ - 1) c₂ t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)

/-- Pairwise `(a + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series (a + 1) b c₁ c₂ t k) -
      (c₂ - 1) • eulerShiftOp 1 1 a
        (discreteAppellF4₂Series a b c₁ (c₂ - 1) t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_a_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Pairwise `(a - 1, b + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_b_add :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 1 1 b (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k)) -
      (b * (a - 1)) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k = 0 := by
  rw [mul_comm b (a - 1)]
  exact pair_elim_RL (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)

/-- Pairwise `(a - 1, c₁ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k)) -
      ((c₁ - 1) * (a - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k = 0 := by
  rw [mul_comm (c₁ - 1) (a - 1)]
  exact pair_elim_RL (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)

/-- Pairwise `(a - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (a - 1)
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k)) -
      ((c₂ - 1) * (a - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k = 0 := by
  rw [mul_comm (c₂ - 1) (a - 1)]
  exact pair_elim_RL (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Pairwise `(a - 1, b - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_b_sub :
    (b - 1) • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k) -
      (a - 1) • eulerShiftOp 1 1 (b - 1)
        (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)

/-- Pairwise `(a - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_a_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k) -
      (a - 1) • eulerShiftOp 1 0 c₁
        (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)

/-- Repaired pairwise `(a - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`
using `c₂ + φ` in the second operator. -/
theorem discreteAppellF4₂Series_a_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 1 (a - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ t k) -
      (a - 1) • eulerShiftOp 0 1 c₂
        (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_a_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(b + 1, b - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_sub :
    (b * (b - 1)) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      eulerShiftOp 1 1 b
        (eulerShiftOp 1 1 (b - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k)) = 0 :=
  pair_elim_LR (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)

/-- Pairwise `(b + 1, c₁ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series a (b + 1) c₁ c₂ t k) -
      (c₁ - 1) • eulerShiftOp 1 1 b
        (discreteAppellF4₂Series a b (c₁ - 1) c₂ t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)

/-- Pairwise `(b + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a (b + 1) c₁ c₂ t k) -
      (c₂ - 1) • eulerShiftOp 1 1 b
        (discreteAppellF4₂Series a b c₁ (c₂ - 1) t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Pairwise `(b + 1, c₁ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (b * c₁) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      eulerShiftOp 1 0 c₁
        (eulerShiftOp 1 1 b (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k)) = 0 :=
  pair_elim_LR_comm (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)

/-- Pairwise `(b + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_add_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (b * c₂) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      eulerShiftOp 0 1 c₂
        (eulerShiftOp 1 1 b (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k)) = 0 :=
  pair_elim_LR_comm (discreteAppellF4₂Series_b_add_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(b - 1, c₁ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_sub_c₁_sub {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (b - 1)
        (eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k)) -
      ((c₁ - 1) * (b - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k = 0 := by
  rw [mul_comm (c₁ - 1) (b - 1)]
  exact pair_elim_RL (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)

/-- Pairwise `(b - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_sub_c₂_sub {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 1 (b - 1)
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k)) -
      ((c₂ - 1) * (b - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k = 0 := by
  rw [mul_comm (c₂ - 1) (b - 1)]
  exact pair_elim_RL (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Pairwise `(b - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_sub_c₁_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • eulerShiftOp 1 1 (b - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k) -
      (b - 1) • eulerShiftOp 1 0 c₁
        (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)

/-- Pairwise `(b - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_b_sub_c₂_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 1 (b - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ t k) -
      (b - 1) • eulerShiftOp 0 1 c₂
        (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_b_sub_one a b c₁ c₂ t k)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(c₁ - 1, c₁ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₁_sub_add {c₁ : ℂ} (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ * (c₁ - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k -
      eulerShiftOp 1 0 (c₁ - 1)
        (eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k)) = 0 := by
  rw [mul_comm c₁ (c₁ - 1)]
  exact pair_elim_LR (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)
    (discreteAppellF4₂Series_c₁_add_one a b c₂ t k
      (add_ne_zero_of_sub_one_add_ne_zero hc₁))

/-- Repaired pairwise `(c₁ - 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`
using `c₁ + θ - 1` in the second operator. -/
theorem discreteAppellF4₂Series_c₁_sub_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a b (c₁ - 1) c₂ t k) -
      (c₂ - 1) • eulerShiftOp 1 0 (c₁ - 1)
        (discreteAppellF4₂Series a b c₁ (c₂ - 1) t k) = 0 :=
  pair_elim_LL (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Repaired pairwise `(c₁ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`
using `c₁ + θ - 1`. -/
theorem discreteAppellF4₂Series_c₁_sub_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (c₂ * (c₁ - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k -
      eulerShiftOp 1 0 (c₁ - 1)
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k)) = 0 := by
  rw [mul_comm c₂ (c₁ - 1)]
  exact pair_elim_LR (discreteAppellF4₂Series_c₁_sub_one a b c₂ t k hc₁)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(c₁ + 1, c₂ - 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₁_add_c₂_sub {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    eulerShiftOp 1 0 c₁
        (eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k)) -
      (c₁ * (c₂ - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k = 0 :=
  pair_elim_RL (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)
    (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)

/-- Pairwise `(c₁ + 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₁_add_c₂_add {c₁ c₂ : ℂ}
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) -
      c₁ • eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) = 0 :=
  pair_elim_RR (discreteAppellF4₂Series_c₁_add_one a b c₂ t k hc₁)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k hc₂)

/-- Pairwise `(c₂ - 1, c₂ + 1)` differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_c₂_sub_add {c₂ : ℂ} (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ * (c₂ - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k -
      eulerShiftOp 0 1 (c₂ - 1)
        (eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k)) = 0 := by
  rw [mul_comm c₂ (c₂ - 1)]
  exact pair_elim_LR (discreteAppellF4₂Series_c₂_sub_one a b c₁ t k hc₂)
    (discreteAppellF4₂Series_c₂_add_one a b c₁ t k
      (add_ne_zero_of_sub_one_add_ne_zero hc₂))

end F4TwoSeries

private lemma coeff_f42_one_zero (c₁ c₂ : ℂ) :
    discreteAppellF4₂Coeff 1 1 c₁ c₂ 1 1 1 0 = 1 / c₁ := by
  simp [discreteAppellF4₂Coeff_def]

/-- Counterexample refuting the `(a - 1, c₂ + 1)` differential formula with `c₁ + φ` in place
of `c₂ + φ` at `(a, b, c₁, c₂, t, k) = (2, 1, 2, 3, 1, 1)`. -/
theorem discreteAppellF4₂Series_a_sub_c₂_add_literal_ne :
    (3 : ℂ) • eulerShiftOp 1 1 (2 - 1) (discreteAppellF4₂Series 1 1 2 3 1 1) -
      ((2 : ℂ) - 1) • eulerShiftOp 0 1 2 (discreteAppellF4₂Series 2 1 2 4 1 1) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff 0) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series,
    Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero,
    discreteAppellF4₂Coeff_zero_zero, MvPowerSeries.coeff_zero] at hc
  norm_num at hc

/-- Counterexample refuting the `(c₁ - 1, c₂ - 1)` differential formula with `c₁ + φ - 1` in
place of `c₁ + θ - 1` at `(a, b, c₁, c₂, t, k) = (1, 1, 2, 3, 1, 1)`. -/
theorem discreteAppellF4₂Series_c₁_sub_c₂_sub_literal_ne :
    ((2 : ℂ) - 1) • eulerShiftOp 0 1 (3 - 1) (discreteAppellF4₂Series 1 1 1 3 1 1) -
      ((3 : ℂ) - 1) • eulerShiftOp 0 1 (2 - 1)
        (discreteAppellF4₂Series 1 1 2 2 1 1) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    coeff_f42_one_zero] at hc
  norm_num at hc

/-- Counterexample refuting the `(c₁ - 1, c₂ + 1)` differential formula with `c₁ + φ - 1` in
place of `c₁ + θ - 1` at `(a, b, c₁, c₂, t, k) = (1, 1, 2, 3, 1, 1)`. -/
theorem discreteAppellF4₂Series_c₁_sub_c₂_add_literal_ne :
    ((3 : ℂ) * (2 - 1)) • discreteAppellF4₂Series 1 1 1 3 1 1 -
      eulerShiftOp 0 1 (2 - 1)
        (eulerShiftOp 0 1 3 (discreteAppellF4₂Series 1 1 2 4 1 1)) ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  simp only [map_sub, map_smul, smul_eq_mul, coeff_eulerShiftOp, coeff_discreteAppellF4₂Series,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    coeff_f42_one_zero] at hc
  norm_num at hc


end Papers.arxiv_2402_18931
