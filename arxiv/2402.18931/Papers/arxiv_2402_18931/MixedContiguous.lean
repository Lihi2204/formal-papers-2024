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
public import Papers.arxiv_2402_18931.DifferenceEquations

/-!
# Discrete Analogue $\mathcal{F}_4^{(2)}$:
Difference-Differential Contiguous and Recursion Relations

Formal and analytic simple $t$-difference relations and all 22 pairwise difference-differential
recursion relations for $\mathcal{F}_4^{(2)}$ (Section 6.2) from Dwivedi and Sahai
(`arXiv:2402.18931v2`), complementing the differential relations in `ContiguousDifferential`.

## Main declarations

* `Papers.arxiv_2402_18931.discreteEulerShiftOp`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_def`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_apply`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_zero`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_eq_discreteTheta`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_eq_seriesDiscreteTheta`,
  `Papers.arxiv_2402_18931.coeff_discreteEulerShiftOp`,
  `Papers.arxiv_2402_18931.discreteEulerShiftOp_comm`,
  `Papers.arxiv_2402_18931.coeff_discreteEulerShiftOp_discreteAppellF4₂Series`.
* `Papers.arxiv_2402_18931.discreteAppellF4₂_discreteEulerShiftOp_eq`,
  `Papers.arxiv_2402_18931.discreteAppellF4₂_diffDisc_pair_eq_zero`.
* Section 6.2 formal and analytic terminating difference-differential relations for
  $\mathcal{F}_4^{(2)}$: 4 simple parameter-difference relations
  (`discreteAppellF4₂Series_disc_a_add_one` through `discreteAppellF4₂Series_disc_b_sub_one` and
  `discreteAppellF4₂_disc_a_add_one` through `discreteAppellF4₂_disc_b_sub_one`) and all 22
  pairwise difference-differential recursion relations (`discreteAppellF4₂Series_disc_a_add_sub`
  through `discreteAppellF4₂Series_disc_b_sub_c₂_add` and `discreteAppellF4₂_disc_a_add_sub`
  through `discreteAppellF4₂_disc_b_sub_c₂_add`).
* Non-vacuity evaluation witnesses `Papers.arxiv_2402_18931.discreteAppellF4₂_disc_witness` and
  `Papers.arxiv_2402_18931.discreteAppellF4₂_disc_neg_nat_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 6.2 (`lines 822–829`): 4 simple difference relations (`lines 822–825`) plus the 4
    differential relations (`lines 826–829`, in `ContiguousDifferential`) for
    $\mathcal{F}_4^{(2)}$.
  - Section 6.2 (`lines 833–854`): 22 pairwise difference-differential recursion relations for
    $\mathcal{F}_4^{(2)}$.

## Formalization Notes

None for the compiled equations in `lines 822–854` under the standard non-zero step (`k ≠ 0`)
and non-pole denominator hypotheses (`c₁, c₂ ∉ -ℕ`), with analytic polynomial equality holding
across all terminating regimes (`t ∈ ℕ` with `k ≠ 0`, or `a, b ∈ -ℕ` with `1 ≤ L` whenever
`a + 1` resp. `b + 1` appears).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset

/-! ### 1. Discrete Euler Shift Operators and Analytic Transfer -/

section Operators

/-- Weighted univariate discrete Euler shift operator `(α * k⁻¹ * Θ_s + c) G s` on
`G : ℂ → M`. -/
@[expose] def discreteEulerShiftOp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ) (k : ℕ) (c : ℂ) : (ℂ → M) →ₗ[ℂ] (ℂ → M) where
  toFun G s := α • ((k : ℂ)⁻¹ • (s • (G s - G (s - 1)))) + c • G s
  map_add' G₁ G₂ := by
    ext s
    simp only [Pi.add_apply, add_sub_add_comm, smul_add]
    abel
  map_smul' r G := by
    ext s
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_add, smul_comm r]

/-- Definitional expansion of `Papers.arxiv_2402_18931.discreteEulerShiftOp`. -/
theorem discreteEulerShiftOp_def {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ) (k : ℕ) (c : ℂ) (G : ℂ → M) :
    discreteEulerShiftOp α k c G = fun s ↦ α • ((k : ℂ)⁻¹ • (s • (G s - G (s - 1)))) + c • G s :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_18931.discreteEulerShiftOp`. -/
theorem discreteEulerShiftOp_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α : ℂ) (k : ℕ) (c : ℂ) (G : ℂ → M) (s : ℂ) :
    discreteEulerShiftOp α k c G s = α • ((k : ℂ)⁻¹ • (s • (G s - G (s - 1)))) + c • G s :=
  rfl

/-- `Papers.arxiv_2402_18931.discreteEulerShiftOp 0` reduces to scalar multiplication. -/
@[simp, grind =]
theorem discreteEulerShiftOp_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k : ℕ) (c : ℂ) (G : ℂ → M) (s : ℂ) :
    discreteEulerShiftOp 0 k c G s = c • G s := by
  rw [discreteEulerShiftOp_apply]
  simp

/-- Expansion of `Papers.arxiv_2402_18931.discreteEulerShiftOp` on `ℂ`-valued functions via
`DiscreteDiff.discreteTheta`. -/
theorem discreteEulerShiftOp_eq_discreteTheta (α : ℂ) (k : ℕ) (c : ℂ) (G : ℂ → ℂ) (s : ℂ) :
    discreteEulerShiftOp α k c G s =
      α * (k : ℂ)⁻¹ * DiscreteDiff.discreteTheta G s + c * G s := by
  rw [discreteEulerShiftOp_apply, DiscreteDiff.discreteTheta_apply]
  simp only [smul_eq_mul, mul_assoc]

/-- Expansion of `Papers.arxiv_2402_18931.discreteEulerShiftOp` on `MvPowerSeries` families via
`Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
theorem discreteEulerShiftOp_eq_seriesDiscreteTheta {σ : Type*}
    (α : ℂ) (k : ℕ) (c : ℂ) (G : ℂ → MvPowerSeries σ ℂ) (s : ℂ) :
    discreteEulerShiftOp α k c G s =
      (α * (k : ℂ)⁻¹) • seriesDiscreteTheta G s + c • G s := by
  rw [discreteEulerShiftOp_apply, seriesDiscreteTheta_apply, smul_smul]

/-- Coefficient extraction for `Papers.arxiv_2402_18931.discreteEulerShiftOp` on `MvPowerSeries`. -/
@[simp, grind =]
theorem coeff_discreteEulerShiftOp {σ : Type*}
    (α : ℂ) (k : ℕ) (c : ℂ) (G : ℂ → MvPowerSeries σ ℂ) (s : ℂ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (discreteEulerShiftOp α k c G s) =
      discreteEulerShiftOp α k c (fun u ↦ MvPowerSeries.coeff d (G u)) s := by
  rw [discreteEulerShiftOp_apply, discreteEulerShiftOp_apply]
  simp only [map_add, map_sub, map_smul]

/-- Any two `Papers.arxiv_2402_18931.discreteEulerShiftOp` operators commute pairwise. -/
theorem discreteEulerShiftOp_comm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α₁ α₂ : ℂ) (k : ℕ) (c₁ c₂ : ℂ) (G : ℂ → M) :
    discreteEulerShiftOp α₁ k c₁ (discreteEulerShiftOp α₂ k c₂ G) =
      discreteEulerShiftOp α₂ k c₂ (discreteEulerShiftOp α₁ k c₁ G) := by
  ext s
  simp only [discreteEulerShiftOp_apply, smul_add, smul_sub, smul_smul]
  module


/-- Eigen-action of `Papers.arxiv_2402_18931.discreteEulerShiftOp` on `discreteAppellF4₂Series`. -/
theorem coeff_discreteEulerShiftOp_discreteAppellF4₂Series
    (a b c₁ c₂ α c : ℂ) {k : ℕ} (hk : k ≠ 0) (s : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (discreteEulerShiftOp α k c
        (fun u ↦ discreteAppellF4₂Series a b c₁ c₂ u k) s) =
      (c + α * (nu 0 : ℂ) + α * (nu 1 : ℂ)) *
        discreteAppellF4₂Coeff a b c₁ c₂ s k (nu 0) (nu 1) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [coeff_discreteEulerShiftOp, discreteEulerShiftOp_eq_discreteTheta]
  simp only [coeff_discreteAppellF4₂Series, discreteTheta_discreteAppellF4₂Coeff]
  field_simp [hk0]
  ring

private noncomputable def familyEulerShiftOp (α β c : ℂ) :
    (ℂ → MvPowerSeries (Fin 2) ℂ) →ₗ[ℂ] (ℂ → MvPowerSeries (Fin 2) ℂ) where
  toFun G s := eulerShiftOp α β c (G s)
  map_add' G₁ G₂ := by ext s nu; simp
  map_smul' r G := by ext s nu; simp

private lemma familyEulerShiftOp_apply (α β c : ℂ) (G : ℂ → MvPowerSeries (Fin 2) ℂ) (s : ℂ) :
    familyEulerShiftOp α β c G s = eulerShiftOp α β c (G s) :=
  rfl

private lemma discreteEulerShiftOp_familyEulerShiftOp_comm
    (α : ℂ) (k : ℕ) (c γ δ d : ℂ) (G : ℂ → MvPowerSeries (Fin 2) ℂ) :
    discreteEulerShiftOp α k c (familyEulerShiftOp γ δ d G) =
      familyEulerShiftOp γ δ d (discreteEulerShiftOp α k c G) := by
  funext s
  simp only [discreteEulerShiftOp_apply, familyEulerShiftOp_apply, map_add, map_sub, map_smul]


private lemma f42OpPair_LL {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → M) →ₗ[ℂ] (ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → M}
    (hcomm : opB₂ (opB₁ f) = opB₁ (opB₂ f))
    (h₁ : ∀ s, c₁ • f₁ s = opB₁ f s) (h₂ : ∀ s, c₂ • f₂ s = opB₂ f s) (t : ℂ) :
    c₁ • opB₂ f₁ t - c₂ • opB₁ f₂ t = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id) opB₁
    (c₂ • LinearMap.id) opB₂ hcomm (funext h₁) (funext h₂)
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] using congrFun h t

private lemma f42OpPair_LR {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → M) →ₗ[ℂ] (ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → M}
    (h₁ : ∀ s, c₁ • f₁ s = opB₁ f s) (h₂ : ∀ s, opB₂ f₂ s = c₂ • f s) (t : ℂ) :
    (c₁ * c₂) • f₁ t - opB₁ (opB₂ f₂) t = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id) opB₁
    opB₂ (c₂ • LinearMap.id) (by simp [map_smul]) (funext h₁) (funext h₂)
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_smul, mul_comm c₂ c₁] using congrFun h t

private lemma f42OpPair_LR_comm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → M) →ₗ[ℂ] (ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → M}
    (hcomm : ∀ g : ℂ → M, opB₁ (opB₂ g) = opB₂ (opB₁ g))
    (h₁ : ∀ s, c₁ • f₁ s = opB₁ f s) (h₂ : ∀ s, opB₂ f₂ s = c₂ • f s) (t : ℂ) :
    (c₁ * c₂) • f₁ t - opB₂ (opB₁ f₂) t = 0 := by
  rw [← hcomm]
  exact f42OpPair_LR opB₁ opB₂ h₁ h₂ t

private lemma f42OpPair_RL {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → M) →ₗ[ℂ] (ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → M}
    (hcomm : ∀ g : ℂ → M, opB₂ (opB₁ g) = opB₁ (opB₂ g))
    (h₁ : ∀ s, opB₁ f₁ s = c₁ • f s) (h₂ : ∀ s, c₂ • f₂ s = opB₂ f s) (t : ℂ) :
    opB₁ (opB₂ f₁) t - (c₁ * c₂) • f₂ t = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim opB₁ (c₁ • LinearMap.id)
    (c₂ • LinearMap.id) opB₂ (by simp [map_smul]) (funext h₁) (funext h₂)
  rw [← hcomm]
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_smul] using congrFun h t

private lemma f42OpPair_RR {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → M) →ₗ[ℂ] (ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → M}
    (h₁ : ∀ s, opB₁ f₁ s = c₁ • f s) (h₂ : ∀ s, opB₂ f₂ s = c₂ • f s) (t : ℂ) :
    c₂ • opB₁ f₁ t - c₁ • opB₂ f₂ t = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim opB₁ (c₁ • LinearMap.id)
    opB₂ (c₂ • LinearMap.id) (by simp [smul_smul, mul_comm]) (funext h₁) (funext h₂)
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using congrFun h t

private lemma discreteTheta_eq_of_natCast_le_loc (F P : ℂ → ℂ) {T : ℕ}
    (h : ∀ n ≤ T, F (n : ℂ) = P (n : ℂ)) :
    ∀ n ≤ T, DiscreteDiff.discreteTheta F (n : ℂ) = DiscreteDiff.discreteTheta P (n : ℂ) := by
  intro n hn
  cases n with
  | zero => simp [DiscreteDiff.discreteTheta_apply]
  | succ m =>
    have h1 := h (m + 1) hn
    have h0 := h m (Nat.le_of_succ_le hn)
    simp only [DiscreteDiff.discreteTheta_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [show F ((m : ℂ) + 1) = P ((m : ℂ) + 1) by simpa using h1, h0]


private lemma discreteEulerShiftOp_bivSeriesEval_natCast
    {T : ℕ} (α : ℂ) (k : ℕ) (c : ℂ)
    (S : ℂ → MvPowerSeries (Fin 2) ℂ) (F : ℂ → ℂ) (x y : ℂ)
    (h : ∀ n ≤ T, F (n : ℂ) = bivSeriesEval (T + 1) (T + 1) (S (n : ℂ)) x y)
    {n : ℕ} (hn : n ≤ T) :
    discreteEulerShiftOp α k c F (n : ℂ) =
      bivSeriesEval (T + 1) (T + 1) (discreteEulerShiftOp α k c S (n : ℂ)) x y := by
  have ht : DiscreteDiff.discreteTheta F (n : ℂ) =
      DiscreteDiff.discreteTheta (fun s ↦ bivSeriesEval (T + 1) (T + 1) (S s) x y) (n : ℂ) :=
    discreteTheta_eq_of_natCast_le_loc _ _ h n hn
  rw [discreteEulerShiftOp_eq_discreteTheta, ht, h n hn]
  simp only [bivSeriesEval_def, coeff_discreteEulerShiftOp, discreteEulerShiftOp_eq_discreteTheta,
    discreteTheta_bivariateFinsetSum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun p _ ↦ ?_
  ring

private lemma discreteEulerShiftOp_bivSeriesEval_all
    {M N : ℕ} (α : ℂ) (k : ℕ) (c : ℂ)
    (S : ℂ → MvPowerSeries (Fin 2) ℂ) (F : ℂ → ℂ) (x y : ℂ)
    (h : ∀ s, F s = bivSeriesEval M N (S s) x y) (t : ℂ) :
    discreteEulerShiftOp α k c F t =
      bivSeriesEval M N (discreteEulerShiftOp α k c S t) x y := by
  rw [funext h]
  simp only [discreteEulerShiftOp_eq_discreteTheta, bivSeriesEval_def,
    discreteTheta_bivariateFinsetSum, coeff_discreteEulerShiftOp, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun p _ ↦ ?_
  ring


/-- Analytic simple `t`-discrete relation transfer for `discreteAppellF4₂` in the finite-support
polynomial regime (`M, N`). -/
theorem discreteAppellF4₂_discreteEulerShiftOp_eq {M N : ℕ} {k : ℕ} {t : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ → ℂ} {S₁ S₂ : ℂ → MvPowerSeries (Fin 2) ℂ}
    {α₁ c₁ α₂ c₂ : ℂ}
    (hf₁ : ∀ s x y, f₁ s x y = bivSeriesEval M N (S₁ s) x y)
    (hf₂ : ∀ s x y, f₂ s x y = bivSeriesEval M N (S₂ s) x y)
    (heq : discreteEulerShiftOp α₁ k c₁ S₁ t = discreteEulerShiftOp α₂ k c₂ S₂ t) (x y : ℂ) :
    discreteEulerShiftOp α₁ k c₁ (fun s ↦ f₁ s x y) t =
      discreteEulerShiftOp α₂ k c₂ (fun s ↦ f₂ s x y) t := by
  rw [discreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ x y (fun s ↦ hf₁ s x y),
    discreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ x y (fun s ↦ hf₂ s x y), heq]

/-- Analytic pairwise difference-differential recursion transfer for `discreteAppellF4₂` in the
finite-support polynomial regime (`M, N`), with discrete shifts outside and coordinatewise Euler
operators inside. -/
theorem discreteAppellF4₂_diffDisc_pair_eq_zero {M N : ℕ} {k : ℕ} {t : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ → ℂ} {S₁ S₂ : ℂ → MvPowerSeries (Fin 2) ℂ}
    {α₁ c₁ γ₁ δ₁ d₁ α₂ c₂ γ₂ δ₂ d₂ : ℂ}
    (hf₁ : ∀ s x y, f₁ s x y = bivSeriesEval M N (S₁ s) x y)
    (hf₂ : ∀ s x y, f₂ s x y = bivSeriesEval M N (S₂ s) x y)
    (heq : discreteEulerShiftOp α₁ k c₁ (fun s ↦ eulerShiftOp γ₁ δ₁ d₁ (S₁ s)) t -
      discreteEulerShiftOp α₂ k c₂ (fun s ↦ eulerShiftOp γ₂ δ₂ d₂ (S₂ s)) t = 0) (x y : ℂ) :
    discreteEulerShiftOp α₁ k c₁ (fun s ↦ bivEulerOp γ₁ δ₁ d₁ (f₁ s) x y) t -
      discreteEulerShiftOp α₂ k c₂ (fun s ↦ bivEulerOp γ₂ δ₂ d₂ (f₂ s) x y) t = 0 := by
  have h1 : ∀ s, bivEulerOp γ₁ δ₁ d₁ (f₁ s) x y =
      bivSeriesEval M N (eulerShiftOp γ₁ δ₁ d₁ (S₁ s)) x y := fun s ↦ by
    rw [show f₁ s = bivSeriesEval M N (S₁ s) from funext fun u ↦ funext (hf₁ s u),
      bivEulerOp_bivSeriesEval]
  have h2 : ∀ s, bivEulerOp γ₂ δ₂ d₂ (f₂ s) x y =
      bivSeriesEval M N (eulerShiftOp γ₂ δ₂ d₂ (S₂ s)) x y := fun s ↦ by
    rw [show f₂ s = bivSeriesEval M N (S₂ s) from funext fun u ↦ funext (hf₂ s u),
      bivEulerOp_bivSeriesEval]
  rw [discreteEulerShiftOp_bivSeriesEval_all α₁ k c₁ _ _ x y h1,
    discreteEulerShiftOp_bivSeriesEval_all α₂ k c₂ _ _ x y h2,
    ← bivSeriesEval_sub, heq, bivSeriesEval_zero]


end Operators

/-! ### 2. Formal Difference-Differential Relations for `F₄⁽²⁾` -/

section F4TwoDiscSeries

variable (a b c₁ c₂ t : ℂ) {k : ℕ}

/-- Simple `a + 1` discrete-Euler relation for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_one (hk : k ≠ 0) :
    a • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k =
      discreteEulerShiftOp 1 k a (fun s ↦ discreteAppellF4₂Series a b c₁ c₂ s k) t := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₂Series,
    coeff_discreteEulerShiftOp_discreteAppellF4₂Series _ _ _ _ _ _ hk]
  simpa only [one_mul, add_assoc] using discreteAppellF4₂Coeff_a_add_one a b c₁ c₂ t k (nu 0) (nu 1)

/-- Simple `a - 1` discrete-Euler relation for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_one (hk : k ≠ 0) :
    discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k) t =
      (a - 1) • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₂Series,
    coeff_discreteEulerShiftOp_discreteAppellF4₂Series _ _ _ _ _ _ hk]
  rw [show a - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = a + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₂Coeff_a_sub_one]

/-- Simple `b + 1` discrete-Euler relation for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_one (hk : k ≠ 0) :
    b • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k =
      discreteEulerShiftOp 1 k b (fun s ↦ discreteAppellF4₂Series a b c₁ c₂ s k) t := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₂Series,
    coeff_discreteEulerShiftOp_discreteAppellF4₂Series _ _ _ _ _ _ hk]
  simpa only [one_mul, add_assoc] using discreteAppellF4₂Coeff_b_add_one a b c₁ c₂ t k (nu 0) (nu 1)

/-- Simple `b - 1` discrete-Euler relation for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_sub_one (hk : k ≠ 0) :
    discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k) t =
      (b - 1) • discreteAppellF4₂Series a b c₁ c₂ t k := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₂Series,
    coeff_discreteEulerShiftOp_discreteAppellF4₂Series _ _ _ _ _ _ hk]
  rw [show b - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = b + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₂Coeff_b_sub_one]

/-- Pairwise `(a + 1, a - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_sub (hk : k ≠ 0) :
    (a * (a - 1)) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      discreteEulerShiftOp 1 k a (discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k)) t = 0 :=
  f42OpPair_LR (discreteEulerShiftOp 1 k a) (discreteEulerShiftOp 1 k (a - 1))
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk) t

/-- Pairwise `(a + 1, b - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_b_sub (hk : k ≠ 0) :
    (a * (b - 1)) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      discreteEulerShiftOp 1 k a (discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k)) t = 0 :=
  f42OpPair_LR (discreteEulerShiftOp 1 k a) (discreteEulerShiftOp 1 k (b - 1))
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk) t

/-- Pairwise `(a + 1, c₁ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (a * c₁) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      discreteEulerShiftOp 1 k a (fun s ↦
        eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ s k)) t = 0 :=
  f42OpPair_LR (discreteEulerShiftOp 1 k a) (familyEulerShiftOp 1 0 c₁)
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_add_one a b c₂ s k hc₁) t

/-- Pairwise `(a + 1, c₂ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (a * c₂) • discreteAppellF4₂Series (a + 1) b c₁ c₂ t k -
      discreteEulerShiftOp 1 k a (fun s ↦
        eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) s k)) t = 0 :=
  f42OpPair_LR (discreteEulerShiftOp 1 k a) (familyEulerShiftOp 0 1 c₂)
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_add_one a b c₁ s k hc₂) t

/-- Pairwise `(a + 1, b + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_b_add (hk : k ≠ 0) :
    a • discreteEulerShiftOp 1 k b (fun s ↦ discreteAppellF4₂Series (a + 1) b c₁ c₂ s k) t -
      b • discreteEulerShiftOp 1 k a (fun s ↦ discreteAppellF4₂Series a (b + 1) c₁ c₂ s k) t = 0 :=
  f42OpPair_LL (discreteEulerShiftOp 1 k a) (discreteEulerShiftOp 1 k b)
    (discreteEulerShiftOp_comm 1 1 k b a _)
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk) t

/-- Pairwise `(a + 1, c₁ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series (a + 1) b c₁ c₂ t k) -
      (c₁ - 1) • discreteEulerShiftOp 1 k a
        (fun s ↦ discreteAppellF4₂Series a b (c₁ - 1) c₂ s k) t = 0 :=
  f42OpPair_LL (discreteEulerShiftOp 1 k a) (familyEulerShiftOp 1 0 (c₁ - 1))
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k a 1 0 (c₁ - 1) _).symm
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_sub_one a b c₂ s k hc₁) t

/-- Pairwise `(a + 1, c₂ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_add_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    a • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series (a + 1) b c₁ c₂ t k) -
      (c₂ - 1) • discreteEulerShiftOp 1 k a
        (fun s ↦ discreteAppellF4₂Series a b c₁ (c₂ - 1) s k) t = 0 :=
  f42OpPair_LL (discreteEulerShiftOp 1 k a) (familyEulerShiftOp 0 1 (c₂ - 1))
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k a 0 1 (c₂ - 1) _).symm
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_sub_one a b c₁ s k hc₂) t

/-- Pairwise `(a - 1, b + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_b_add (hk : k ≠ 0) :
    discreteEulerShiftOp 1 k (a - 1) (discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k)) t -
      (b * (a - 1)) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k = 0 := by
  rw [mul_comm b (a - 1)]
  exact f42OpPair_RL (discreteEulerShiftOp 1 k (a - 1)) (discreteEulerShiftOp 1 k b)
    (discreteEulerShiftOp_comm 1 1 k b (a - 1))
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk) t

/-- Pairwise `(a - 1, c₁ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    discreteEulerShiftOp 1 k (a - 1) (fun s ↦
        eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ s k)) t -
      ((c₁ - 1) * (a - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k = 0 := by
  rw [mul_comm (c₁ - 1) (a - 1)]
  exact f42OpPair_RL (discreteEulerShiftOp 1 k (a - 1)) (familyEulerShiftOp 1 0 (c₁ - 1))
    (fun g ↦ (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k (a - 1) 1 0 (c₁ - 1) g).symm)
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_sub_one a b c₂ s k hc₁) t

/-- Pairwise `(a - 1, c₂ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    discreteEulerShiftOp 1 k (a - 1) (fun s ↦
        eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series (a - 1) b c₁ c₂ s k)) t -
      ((c₂ - 1) * (a - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k = 0 := by
  rw [mul_comm (c₂ - 1) (a - 1)]
  exact f42OpPair_RL (discreteEulerShiftOp 1 k (a - 1)) (familyEulerShiftOp 0 1 (c₂ - 1))
    (fun g ↦ (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k (a - 1) 0 1 (c₂ - 1) g).symm)
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_sub_one a b c₁ s k hc₂) t

/-- Pairwise `(a - 1, b - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_b_sub (hk : k ≠ 0) :
    (b - 1) • discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k) t -
      (a - 1) • discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k) t = 0 :=
  f42OpPair_RR (discreteEulerShiftOp 1 k (a - 1)) (discreteEulerShiftOp 1 k (b - 1))
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk) t

/-- Pairwise `(a - 1, c₁ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k) t -
      (a - 1) • eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) = 0 :=
  f42OpPair_RR (discreteEulerShiftOp 1 k (a - 1)) (familyEulerShiftOp 1 0 c₁)
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_add_one a b c₂ s k hc₁) t

/-- Pairwise `(a - 1, c₂ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_a_sub_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂Series (a - 1) b c₁ c₂ s k) t -
      (a - 1) • eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) = 0 :=
  f42OpPair_RR (discreteEulerShiftOp 1 k (a - 1)) (familyEulerShiftOp 0 1 c₂)
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_add_one a b c₁ s k hc₂) t

/-- Pairwise `(b + 1, b - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_sub (hk : k ≠ 0) :
    (b * (b - 1)) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      discreteEulerShiftOp 1 k b (discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k)) t = 0 :=
  f42OpPair_LR (discreteEulerShiftOp 1 k b) (discreteEulerShiftOp 1 k (b - 1))
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk) t

/-- Pairwise `(b + 1, c₁ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series a (b + 1) c₁ c₂ t k) -
      (c₁ - 1) • discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂Series a b (c₁ - 1) c₂ s k) t = 0 :=
  f42OpPair_LL (discreteEulerShiftOp 1 k b) (familyEulerShiftOp 1 0 (c₁ - 1))
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k b 1 0 (c₁ - 1) _).symm
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_sub_one a b c₂ s k hc₁) t

/-- Pairwise `(b + 1, c₂ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    b • eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a (b + 1) c₁ c₂ t k) -
      (c₂ - 1) • discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂Series a b c₁ (c₂ - 1) s k) t = 0 :=
  f42OpPair_LL (discreteEulerShiftOp 1 k b) (familyEulerShiftOp 0 1 (c₂ - 1))
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k b 0 1 (c₂ - 1) _).symm
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_sub_one a b c₁ s k hc₂) t

/-- Pairwise `(b + 1, c₁ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (b * c₁) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      eulerShiftOp 1 0 c₁ (discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂Series a b (c₁ + 1) c₂ s k) t) = 0 :=
  f42OpPair_LR_comm (discreteEulerShiftOp 1 k b) (familyEulerShiftOp 1 0 c₁)
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k b 1 0 c₁)
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_add_one a b c₂ s k hc₁) t

/-- Pairwise `(b + 1, c₂ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_add_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (b * c₂) • discreteAppellF4₂Series a (b + 1) c₁ c₂ t k -
      eulerShiftOp 0 1 c₂ (discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂Series a b c₁ (c₂ + 1) s k) t) = 0 :=
  f42OpPair_LR_comm (discreteEulerShiftOp 1 k b) (familyEulerShiftOp 0 1 c₂)
    (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k b 0 1 c₂)
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_add_one a b c₁ s k hc₂) t

/-- Pairwise `(b - 1, c₁ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_sub_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    discreteEulerShiftOp 1 k (b - 1) (fun s ↦
        eulerShiftOp 1 0 (c₁ - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ s k)) t -
      ((c₁ - 1) * (b - 1)) • discreteAppellF4₂Series a b (c₁ - 1) c₂ t k = 0 := by
  rw [mul_comm (c₁ - 1) (b - 1)]
  exact f42OpPair_RL (discreteEulerShiftOp 1 k (b - 1)) (familyEulerShiftOp 1 0 (c₁ - 1))
    (fun g ↦ (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k (b - 1) 1 0 (c₁ - 1) g).symm)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_sub_one a b c₂ s k hc₁) t

/-- Pairwise `(b - 1, c₂ - 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_sub_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    discreteEulerShiftOp 1 k (b - 1) (fun s ↦
        eulerShiftOp 0 1 (c₂ - 1) (discreteAppellF4₂Series a (b - 1) c₁ c₂ s k)) t -
      ((c₂ - 1) * (b - 1)) • discreteAppellF4₂Series a b c₁ (c₂ - 1) t k = 0 := by
  rw [mul_comm (c₂ - 1) (b - 1)]
  exact f42OpPair_RL (discreteEulerShiftOp 1 k (b - 1)) (familyEulerShiftOp 0 1 (c₂ - 1))
    (fun g ↦ (discreteEulerShiftOp_familyEulerShiftOp_comm 1 k (b - 1) 0 1 (c₂ - 1) g).symm)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_sub_one a b c₁ s k hc₂) t

/-- Pairwise `(b - 1, c₁ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_sub_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k) t -
      (b - 1) • eulerShiftOp 1 0 c₁ (discreteAppellF4₂Series a b (c₁ + 1) c₂ t k) = 0 :=
  f42OpPair_RR (discreteEulerShiftOp 1 k (b - 1)) (familyEulerShiftOp 1 0 c₁)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₁_add_one a b c₂ s k hc₁) t

/-- Pairwise `(b - 1, c₂ + 1)` difference-differential recursion for `discreteAppellF4₂Series`. -/
theorem discreteAppellF4₂Series_disc_b_sub_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂Series a (b - 1) c₁ c₂ s k) t -
      (b - 1) • eulerShiftOp 0 1 c₂ (discreteAppellF4₂Series a b c₁ (c₂ + 1) t k) = 0 :=
  f42OpPair_RR (discreteEulerShiftOp 1 k (b - 1)) (familyEulerShiftOp 0 1 c₂)
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk)
    (fun s ↦ discreteAppellF4₂Series_c₂_add_one a b c₁ s k hc₂) t

end F4TwoDiscSeries

/-! ### 3. Analytic Terminating Difference-Differential Relations for `F₄⁽²⁾` -/

private lemma f42_eval_of_t_natCast {T n : ℕ} {k : ℕ} (hk : k ≠ 0) (_ : n ≤ T)
    (a b c₁ c₂ x y : ℂ) :
    discreteAppellF4₂ a b c₁ c₂ (n : ℂ) k x y =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a b c₁ c₂ (n : ℂ) k) x y :=
  discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_t_natCast_le _ _ _ _ hk rfl (by omega)) x y

private lemma f42_disc_L {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c α d : ℂ}
    (h : ∀ s, c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k =
      discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ u k) s)
    (x y : ℂ) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y =
      discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ u k x y) t := by
  subst ht
  rw [f42_eval_of_t_natCast hk le_rfl,
    discreteEulerShiftOp_bivSeriesEval_natCast α k d
      (fun u ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ u k)
      (fun u ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ u k x y) x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) le_rfl,
    ← h, bivSeriesEval_smul]

private lemma f42_disc_R {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α d c : ℂ}
    (h : ∀ s, discreteEulerShiftOp α k d
        (fun u ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ u k) s =
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)
    (x y : ℂ) :
    discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ u k x y) t =
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y :=
  (f42_disc_L hk ht (fun s ↦ (h s).symm) x y).symm

private lemma f42_TT_LR {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c d₁ d₂ : ℂ}
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)) t = 0)
    (x y : ℂ) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y)) t = 0 := by
  subst ht
  have h2 : ∀ n ≤ T, discreteEulerShiftOp 1 k d₂
      (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) (n : ℂ) =
      bivSeriesEval (T + 1) (T + 1) (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) (n : ℂ)) x y :=
    fun _ hn ↦ discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₂ _ _ x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) hn
  rw [f42_eval_of_t_natCast hk le_rfl,
    discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₁ _ _ x y h2 le_rfl,
    ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TT_RL {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ d₁ d₂ c : ℂ}
    (h : discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)) t -
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k = 0)
    (x y : ℂ) :
    discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y)) t -
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y = 0 := by
  subst ht
  have h1 : ∀ n ≤ T, discreteEulerShiftOp 1 k d₂
      (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) (n : ℂ) =
      bivSeriesEval (T + 1) (T + 1) (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) (n : ℂ)) x y :=
    fun _ hn ↦ discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₂ _ _ x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) hn
  rw [discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₁ _ _ x y h1 le_rfl,
    f42_eval_of_t_natCast hk le_rfl, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h,
    bivSeriesEval_zero]

private lemma f42_TT_LL {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ d₁ c₂ d₂ : ℂ}
    (h : c₁ • discreteEulerShiftOp 1 k d₁
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) t -
      c₂ • discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t = 0)
    (x y : ℂ) :
    c₁ * discreteEulerShiftOp 1 k d₁
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) t -
      c₂ * discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) t = 0 := by
  subst ht
  rw [discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₁
      (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)
      (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) le_rfl,
    discreteEulerShiftOp_bivSeriesEval_natCast 1 k d₂
      (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)
      (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) le_rfl,
    ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TE_LR {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c d γ δ e : ℂ}
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      discreteEulerShiftOp 1 k d (fun s ↦
        eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)) t = 0)
    (x y : ℂ) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      discreteEulerShiftOp 1 k d (fun s ↦
        bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k) x y) t = 0 := by
  subst ht
  have he : ∀ n ≤ T, bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ (n : ℂ) k) x y =
      bivSeriesEval (T + 1) (T + 1)
        (eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ (n : ℂ) k)) x y := by
    intro n hn
    have hfn : discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ (n : ℂ) k =
        bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ (n : ℂ) k) :=
      funext fun u ↦ funext (f42_eval_of_t_natCast hk hn _ _ _ _ u)
    rw [hfn, bivEulerOp_bivSeriesEval]
  rw [f42_eval_of_t_natCast hk le_rfl,
    discreteEulerShiftOp_bivSeriesEval_natCast 1 k d
      (fun s ↦ eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k))
      (fun s ↦ bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k) x y) x y he le_rfl,
    ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TE_LL {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ γ δ e c₂ d : ℂ}
    (h : c₁ • eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) -
      c₂ • discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t = 0)
    (x y : ℂ) :
    c₁ * bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k) x y -
      c₂ * discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) t = 0 := by
  subst ht
  rw [show discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ (T : ℂ) k =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ (T : ℂ) k) from
      funext fun u ↦ funext (f42_eval_of_t_natCast hk le_rfl _ _ _ _ u),
    bivEulerOp_bivSeriesEval,
    discreteEulerShiftOp_bivSeriesEval_natCast 1 k d
      (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)
      (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) le_rfl,
    ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TE_RL {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ d γ δ e c : ℂ}
    (h : discreteEulerShiftOp 1 k d (fun s ↦
        eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)) t -
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k = 0)
    (x y : ℂ) :
    discreteEulerShiftOp 1 k d (fun s ↦
        bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k) x y) t -
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y = 0 := by
  subst ht
  have he : ∀ n ≤ T, bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ (n : ℂ) k) x y =
      bivSeriesEval (T + 1) (T + 1)
        (eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ (n : ℂ) k)) x y := by
    intro n hn
    have hfn : discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ (n : ℂ) k =
        bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ (n : ℂ) k) :=
      funext fun u ↦ funext (f42_eval_of_t_natCast hk hn _ _ _ _ u)
    rw [hfn, bivEulerOp_bivSeriesEval]
  rw [discreteEulerShiftOp_bivSeriesEval_natCast 1 k d
      (fun s ↦ eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k))
      (fun s ↦ bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k) x y) x y he le_rfl,
    f42_eval_of_t_natCast hk le_rfl, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h,
    bivSeriesEval_zero]

private lemma f42_TE_RR {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ d c₂ γ δ e : ℂ}
    (h : c₁ • discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) t -
      c₂ • eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) = 0)
    (x y : ℂ) :
    c₁ * discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) t -
      c₂ * bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k) x y = 0 := by
  subst ht
  rw [discreteEulerShiftOp_bivSeriesEval_natCast 1 k d
      (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)
      (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) x y
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ x y) le_rfl,
    show discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ (T : ℂ) k =
      bivSeriesEval (T + 1) (T + 1) (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ (T : ℂ) k) from
      funext fun u ↦ funext (f42_eval_of_t_natCast hk le_rfl _ _ _ _ u),
    bivEulerOp_bivSeriesEval, ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h,
    bivSeriesEval_zero]

private lemma f42_ET_LR {T : ℕ} {k : ℕ} {t : ℂ} (hk : k ≠ 0) (ht : t = (T : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c γ δ e d : ℂ}
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      eulerShiftOp γ δ e (discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t) = 0)
    (x y : ℂ) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      bivEulerOp γ δ e (fun u v ↦ discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v) t) x y = 0 := by
  subst ht
  have hinner : (fun u v ↦ discreteEulerShiftOp 1 k d
      (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v) (T : ℂ)) =
      bivSeriesEval (T + 1) (T + 1) (discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) (T : ℂ)) := by
    ext u v
    exact discreteEulerShiftOp_bivSeriesEval_natCast 1 k d
      (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)
      (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v) u v
      (fun _ hm ↦ f42_eval_of_t_natCast hk hm _ _ _ _ u v) le_rfl
  rw [f42_eval_of_t_natCast hk le_rfl, hinner, bivEulerOp_bivSeriesEval,
    ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_eval_aSelf {L : ℕ} {a : ℂ} (ha : a = -(L : ℂ)) {b c₁ c₂ : ℂ} {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ a b c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a b c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast _ _ _ _ ha (by omega)) u v

private lemma f42_eval_aSub {L : ℕ} {a : ℂ} (ha : a = -(L : ℂ)) {b c₁ c₂ : ℂ} {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ (a - 1) b c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series (a - 1) b c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast (L := L + 1) _ _ _ _
      (by push_cast; rw [ha]; ring) (by omega)) u v

private lemma f42_eval_aAdd {L : ℕ} (hL : 1 ≤ L) {a : ℂ} (ha : a = -(L : ℂ)) {b c₁ c₂ : ℂ}
    {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ (a + 1) b c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series (a + 1) b c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_a_neg_natCast (L := L - 1) _ _ _ _
      (by rw [Nat.cast_sub hL, ha]; ring) (by omega)) u v

private lemma f42_eval_bSelf {L : ℕ} {b : ℂ} (hb : b = -(L : ℂ)) {a c₁ c₂ : ℂ} {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ a b c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a b c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast _ _ _ _ hb (by omega)) u v

private lemma f42_eval_bSub {L : ℕ} {b : ℂ} (hb : b = -(L : ℂ)) {a c₁ c₂ : ℂ} {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ a (b - 1) c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a (b - 1) c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast (L := L + 1) _ _ _ _
      (by push_cast; rw [hb]; ring) (by omega)) u v

private lemma f42_eval_bAdd {L : ℕ} (hL : 1 ≤ L) {b : ℂ} (hb : b = -(L : ℂ)) {a c₁ c₂ : ℂ}
    {k : ℕ} :
    ∀ s u v, discreteAppellF4₂ a (b + 1) c₁ c₂ s k u v =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₂Series a (b + 1) c₁ c₂ s k) u v :=
  fun _ u v ↦ discreteAppellF4₂_eq_bivSeriesEval_of_support (fun _ _ _ ↦
    discreteAppellF4₂Coeff_eq_zero_of_b_neg_natCast (L := L - 1) _ _ _ _
      (by rw [Nat.cast_sub hL, hb]; ring) (by omega)) u v

private lemma f42_disc_L_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c α d : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : ∀ s, c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k =
      discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ u k) s) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y =
      discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ u k x y) t := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_disc_L hk ht h x y
  · rw [hf₁, discreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ x y (fun u ↦ hf₂ u x y), ← h,
      bivSeriesEval_smul]

private lemma f42_disc_R_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α d c : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : ∀ s, discreteEulerShiftOp α k d
        (fun u ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ u k) s =
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) :
    discreteEulerShiftOp α k d (fun u ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ u k x y) t =
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y :=
  (f42_disc_L_term hk (hterm.elim Or.inl fun ⟨M, h1, h2⟩ ↦ Or.inr ⟨M, h2, h1⟩)
    fun s ↦ (h s).symm).symm

private lemma f42_TT_LR_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c d₁ d₂ : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)) t = 0) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y)) t = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TT_LR hk ht h x y
  · have h2 : ∀ s, discreteEulerShiftOp 1 k d₂
        (fun u ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ u k x y) s =
        bivSeriesEval M M (discreteEulerShiftOp 1 k d₂
          (fun u ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ u k) s) x y := fun s ↦
      discreteEulerShiftOp_bivSeriesEval_all 1 k d₂ _ _ x y (fun u ↦ hf₂ u x y) s
    rw [hf₁, discreteEulerShiftOp_bivSeriesEval_all 1 k d₁ _ _ x y h2, ← bivSeriesEval_smul,
      ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TT_RL_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ d₁ d₂ c : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)) t -
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k = 0) :
    discreteEulerShiftOp 1 k d₁ (discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y)) t -
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TT_RL hk ht h x y
  · have h1 : ∀ s, discreteEulerShiftOp 1 k d₂
        (fun u ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ u k x y) s =
        bivSeriesEval M M (discreteEulerShiftOp 1 k d₂
          (fun u ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ u k) s) x y := fun s ↦
      discreteEulerShiftOp_bivSeriesEval_all 1 k d₂ _ _ x y (fun u ↦ hf₁ u x y) s
    rw [discreteEulerShiftOp_bivSeriesEval_all 1 k d₁ _ _ x y h1, hf₂, ← bivSeriesEval_smul,
      ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TT_LL_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ d₁ c₂ d₂ : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c₁ • discreteEulerShiftOp 1 k d₁
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) t -
      c₂ • discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t = 0) :
    c₁ * discreteEulerShiftOp 1 k d₁
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) t -
      c₂ * discreteEulerShiftOp 1 k d₂
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) t = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TT_LL hk ht h x y
  · rw [discreteEulerShiftOp_bivSeriesEval_all 1 k d₁ _ _ x y (fun u ↦ hf₁ u x y),
      discreteEulerShiftOp_bivSeriesEval_all 1 k d₂ _ _ x y (fun u ↦ hf₂ u x y),
      ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TE_LR_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c d γ δ e : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      discreteEulerShiftOp 1 k d (fun s ↦
        eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k)) t = 0) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      discreteEulerShiftOp 1 k d (fun s ↦
        bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k) x y) t = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TE_LR hk ht h x y
  · have hp := discreteAppellF4₂_diffDisc_pair_eq_zero (α₁ := 0) (c₁ := c) (γ₁ := 0) (δ₁ := 0)
      (d₁ := 1) hf₁ hf₂ (by simpa only [discreteEulerShiftOp_zero, eulerShiftOp_zero_zero,
        one_smul] using h) x y
    simpa only [discreteEulerShiftOp_zero, bivEulerOp_zero_zero, smul_eq_mul, one_mul] using hp

private lemma f42_TE_LL_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ γ δ e c₂ d : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c₁ • eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) -
      c₂ • discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t = 0) :
    c₁ * bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k) x y -
      c₂ * discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k x y) t = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TE_LL hk ht h x y
  · rw [show discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k) from
        funext fun u ↦ funext (hf₁ t u), bivEulerOp_bivSeriesEval,
      discreteEulerShiftOp_bivSeriesEval_all 1 k d _ _ x y (fun u ↦ hf₂ u x y),
      ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_TE_RL_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ d γ δ e c : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : discreteEulerShiftOp 1 k d (fun s ↦
        eulerShiftOp γ δ e (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k)) t -
      c • discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k = 0) :
    discreteEulerShiftOp 1 k d (fun s ↦
        bivEulerOp γ δ e (discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k) x y) t -
      c * discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k x y = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TE_RL hk ht h x y
  · have hp := discreteAppellF4₂_diffDisc_pair_eq_zero (α₂ := 0) (c₂ := c) (γ₂ := 0) (δ₂ := 0)
      (d₂ := 1) hf₁ hf₂ (by simpa only [discreteEulerShiftOp_zero, eulerShiftOp_zero_zero,
        one_smul] using h) x y
    simpa only [discreteEulerShiftOp_zero, bivEulerOp_zero_zero, smul_eq_mul, one_mul] using hp

private lemma f42_TE_RR_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ d c₂ γ δ e : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c₁ • discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) t -
      c₂ • eulerShiftOp γ δ e (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) = 0) :
    c₁ * discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k x y) t -
      c₂ * bivEulerOp γ δ e (discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k) x y = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_TE_RR hk ht h x y
  · rw [discreteEulerShiftOp_bivSeriesEval_all 1 k d _ _ x y (fun u ↦ hf₁ u x y),
      show discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ t k =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ t k) from
        funext fun u ↦ funext (hf₂ t u), bivEulerOp_bivSeriesEval,
      ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f42_ET_LR_term {k : ℕ} {t : ℂ} (hk : k ≠ 0)
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c γ δ e d : ℂ} {x y : ℂ}
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨ (∃ M : ℕ,
      (∀ s u v, discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ s k) u v) ∧
      (∀ s u v, discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v =
        bivSeriesEval M M (discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) u v)))
    (h : c • discreteAppellF4₂Series a₁ b₁ c₁₁ c₁₂ t k -
      eulerShiftOp γ δ e (discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t) = 0) :
    c * discreteAppellF4₂ a₁ b₁ c₁₁ c₁₂ t k x y -
      bivEulerOp γ δ e (fun u v ↦ discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v) t) x y = 0 := by
  rcases hterm with ⟨T, ht⟩ | ⟨M, hf₁, hf₂⟩
  · exact f42_ET_LR hk ht h x y
  · have hinner : (fun u v ↦ discreteEulerShiftOp 1 k d
        (fun s ↦ discreteAppellF4₂ a₂ b₂ c₂₁ c₂₂ s k u v) t) =
        bivSeriesEval M M (discreteEulerShiftOp 1 k d
          (fun s ↦ discreteAppellF4₂Series a₂ b₂ c₂₁ c₂₂ s k) t) := by
      ext u v
      exact discreteEulerShiftOp_bivSeriesEval_all 1 k d _ _ u v (fun s ↦ hf₂ s u v) t
    rw [hf₁, hinner, bivEulerOp_bivSeriesEval, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h,
      bivSeriesEval_zero]

section F4TwoDiscAnalytic

variable (a b c₁ c₂ t : ℂ) {k : ℕ}

/-- Analytic `a + 1` discrete-Euler relation for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_one (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y =
      discreteEulerShiftOp 1 k a (fun s ↦ discreteAppellF4₂ a b c₁ c₂ s k x y) t :=
  f42_disc_L_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (fun s ↦ discreteAppellF4₂Series_disc_a_add_one a b c₁ c₂ s hk)

/-- Analytic `a - 1` discrete-Euler relation for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_one (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (a - 1) (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y) t =
      (a - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  f42_disc_R_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (fun s ↦ discreteAppellF4₂Series_disc_a_sub_one a b c₁ c₂ s hk)

/-- Analytic `b + 1` discrete-Euler relation for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_one (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y =
      discreteEulerShiftOp 1 k b (fun s ↦ discreteAppellF4₂ a b c₁ c₂ s k x y) t :=
  f42_disc_L_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSelf hb⟩))
    (fun s ↦ discreteAppellF4₂Series_disc_b_add_one a b c₁ c₂ s hk)

/-- Analytic `b - 1` discrete-Euler relation for terminating `discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_sub_one (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (b - 1) (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y) t =
      (b - 1) * discreteAppellF4₂ a b c₁ c₂ t k x y :=
  f42_disc_R_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSub hb, f42_eval_bSelf hb⟩))
    (fun s ↦ discreteAppellF4₂Series_disc_b_sub_one a b c₁ c₂ s hk)

/-- Analytic `(a + 1, a - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_sub (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * (a - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      discreteEulerShiftOp 1 k a (discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y)) t = 0 :=
  f42_TT_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSub ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_add_sub a b c₁ c₂ t hk)

/-- Analytic `(a + 1, b - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_b_sub (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * (b - 1)) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      discreteEulerShiftOp 1 k a (discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y)) t = 0 :=
  f42_TT_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSub hb⟩))
    (discreteAppellF4₂Series_disc_a_add_b_sub a b c₁ c₂ t hk)

/-- Analytic `(a + 1, c₁ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * c₁) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      discreteEulerShiftOp 1 k a (fun s ↦
        bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ s k) x y) t = 0 :=
  f42_TE_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_add_c₁_add a b c₂ t hk hc₁)

/-- Analytic `(a + 1, c₂ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * c₂) * discreteAppellF4₂ (a + 1) b c₁ c₂ t k x y -
      discreteEulerShiftOp 1 k a (fun s ↦
        bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) s k) x y) t = 0 :=
  f42_TE_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_add_c₂_add a b c₁ t hk hc₂)

/-- Analytic `(a + 1, b + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_b_add (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    a * discreteEulerShiftOp 1 k b (fun s ↦ discreteAppellF4₂ (a + 1) b c₁ c₂ s k x y) t -
      b * discreteEulerShiftOp 1 k a (fun s ↦ discreteAppellF4₂ a (b + 1) c₁ c₂ s k x y) t = 0 :=
  f42_TT_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bAdd hL hb⟩))
    (discreteAppellF4₂Series_disc_a_add_b_add a b c₁ c₂ t hk)

/-- Analytic `(a + 1, c₁ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₁ - 1) * discreteEulerShiftOp 1 k a
        (fun s ↦ discreteAppellF4₂ a b (c₁ - 1) c₂ s k x y) t = 0 :=
  f42_TE_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_add_c₁_sub a b c₂ t hk hc₁)

/-- Analytic `(a + 1, c₂ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_add_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a + 1) b c₁ c₂ t k) x y -
      (c₂ - 1) * discreteEulerShiftOp 1 k a
        (fun s ↦ discreteAppellF4₂ a b c₁ (c₂ - 1) s k x y) t = 0 :=
  f42_TE_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2, f42_eval_aAdd hL ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_add_c₂_sub a b c₁ t hk hc₂)

/-- Analytic `(a - 1, b + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_b_add (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (a - 1) (discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y)) t -
      (b * (a - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y = 0 :=
  f42_TT_RL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bAdd hL hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_b_add a b c₁ c₂ t hk)

/-- Analytic `(a - 1, c₁ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (a - 1) (fun s ↦
        bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ s k) x y) t -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  f42_TE_RL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_c₁_sub a b c₂ t hk hc₁)

/-- Analytic `(a - 1, c₂ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (a - 1) (fun s ↦
        bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ (a - 1) b c₁ c₂ s k) x y) t -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  f42_TE_RL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_c₂_sub a b c₁ t hk hc₂)

/-- Analytic `(a - 1, b - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_b_sub (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (b - 1) * discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y) t -
      (a - 1) * discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y) t = 0 :=
  f42_TT_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSub hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_b_sub a b c₁ c₂ t hk)

/-- Analytic `(a - 1, c₁ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₁ * discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y) t -
      (a - 1) * bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  f42_TE_RR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_c₁_add a b c₂ t hk hc₁)

/-- Analytic `(a - 1, c₂ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_a_sub_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₂ * discreteEulerShiftOp 1 k (a - 1)
        (fun s ↦ discreteAppellF4₂ (a - 1) b c₁ c₂ s k x y) t -
      (a - 1) * bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  f42_TE_RR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSub ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSelf hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_a_sub_c₂_add a b c₁ t hk hc₂)

/-- Analytic `(b + 1, b - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_sub (hk : k ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * (b - 1)) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      discreteEulerShiftOp 1 k b (discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y)) t = 0 :=
  f42_TT_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSub hb⟩))
    (discreteAppellF4₂Series_disc_b_add_sub a b c₁ c₂ t hk)

/-- Analytic `(b + 1, c₁ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₁ - 1) * discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂ a b (c₁ - 1) c₂ s k x y) t = 0 :=
  f42_TE_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_add_c₁_sub a b c₂ t hk hc₁)

/-- Analytic `(b + 1, c₂ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b + 1) c₁ c₂ t k) x y -
      (c₂ - 1) * discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂ a b c₁ (c₂ - 1) s k x y) t = 0 :=
  f42_TE_LL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_add_c₂_sub a b c₁ t hk hc₂)

/-- Analytic `(b + 1, c₁ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * c₁) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 1 0 c₁ (fun u v ↦ discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂ a b (c₁ + 1) c₂ s k u v) t) x y = 0 :=
  f42_ET_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_add_c₁_add a b c₂ t hk hc₁)

/-- Analytic `(b + 1, c₂ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_add_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * c₂) * discreteAppellF4₂ a (b + 1) c₁ c₂ t k x y -
      bivEulerOp 0 1 c₂ (fun u v ↦ discreteEulerShiftOp 1 k b
        (fun s ↦ discreteAppellF4₂ a b c₁ (c₂ + 1) s k u v) t) x y = 0 :=
  f42_ET_LR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2, f42_eval_bAdd hL hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_add_c₂_add a b c₁ t hk hc₂)

/-- Analytic `(b - 1, c₁ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_sub_c₁_sub {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (b - 1) (fun s ↦
        bivEulerOp 1 0 (c₁ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ s k) x y) t -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₂ a b (c₁ - 1) c₂ t k x y = 0 :=
  f42_TE_RL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSub hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_sub_c₁_sub a b c₂ t hk hc₁)

/-- Analytic `(b - 1, c₂ - 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_sub_c₂_sub {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    discreteEulerShiftOp 1 k (b - 1) (fun s ↦
        bivEulerOp 0 1 (c₂ - 1) (discreteAppellF4₂ a (b - 1) c₁ c₂ s k) x y) t -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₂ a b c₁ (c₂ - 1) t k x y = 0 :=
  f42_TE_RL_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSub hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_sub_c₂_sub a b c₁ t hk hc₂)

/-- Analytic `(b - 1, c₁ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_sub_c₁_add {c₁ : ℂ} (hk : k ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₁ * discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y) t -
      (b - 1) * bivEulerOp 1 0 c₁ (discreteAppellF4₂ a b (c₁ + 1) c₂ t k) x y = 0 :=
  f42_TE_RR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSub hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_sub_c₁_add a b c₂ t hk hc₁)

/-- Analytic `(b - 1, c₂ + 1)` difference-differential recursion for terminating
`discreteAppellF4₂`. -/
theorem discreteAppellF4₂_disc_b_sub_c₂_add {c₂ : ℂ} (hk : k ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T : ℕ, t = (T : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₂ * discreteEulerShiftOp 1 k (b - 1)
        (fun s ↦ discreteAppellF4₂ a (b - 1) c₁ c₂ s k x y) t -
      (b - 1) * bivEulerOp 0 1 c₂ (discreteAppellF4₂ a b c₁ (c₂ + 1) t k) x y = 0 :=
  f42_TE_RR_term hk (hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f42_eval_aSelf ha, f42_eval_aSelf ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f42_eval_bSub hb, f42_eval_bSelf hb⟩))
    (discreteAppellF4₂Series_disc_b_sub_c₂_add a b c₁ t hk hc₂)

end F4TwoDiscAnalytic

/-! ### 4. Non-Vacuity Evaluation Witnesses -/

private lemma natCast_two_add_ne_zero (n : ℕ) : (2 : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]


/-- Non-vacuity witness showing the hypotheses of the analytic difference-differential recursion
relations for `discreteAppellF4₂` are jointly inhabited inside Horn's domain with nontrivial
non-zero evaluations at `(a, b, c₁, c₂, t, k, x, y) = (2, 3, 2, 3, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₂_disc_witness :
    (2 * (2 : ℂ)) * discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) -
      discreteEulerShiftOp 1 1 2 (fun s ↦
        bivEulerOp 1 0 2 (discreteAppellF4₂ 2 3 (2 + 1) 3 s 1) (1 / 9) (1 / 9)) 1 = 0 ∧
      discreteAppellF4₂ (2 + 1) 3 2 3 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  have heq := discreteAppellF4₂_disc_a_add_c₁_add 2 3 3 (1 : ℂ) (k := 1)
    (by decide) natCast_two_add_ne_zero (Or.inl ⟨1, by norm_num⟩) (1 / 9) (1 / 9)
  refine ⟨heq, ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_t_natCast (T := 1) (k := 1) (2 + 1) 3 2 3
    one_ne_zero (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the `a ∈ -ℕ` polynomial regime of `discreteAppellF4₂_disc_*` is
inhabited for non-integer `t = 1 / 2` outside Horn's domain at
`(a, b, c₁, c₂, t, k, x, y) = (-2, 3, 2, 3, 1 / 2, 1, 1, 1)`. -/
theorem discreteAppellF4₂_disc_neg_nat_witness :
    ((-2 : ℂ) * (2 : ℂ)) * discreteAppellF4₂ (-2 + 1) 3 2 3 (1 / 2) 1 1 1 -
      discreteEulerShiftOp 1 1 (-2) (fun s ↦
        bivEulerOp 1 0 2 (discreteAppellF4₂ (-2) 3 (2 + 1) 3 s 1) 1 1) (1 / 2) = 0 ∧
      discreteAppellF4₂ (-2 + 1) 3 2 3 (1 / 2) 1 1 1 ≠ 0 := by
  have ha : (-2 : ℂ) = -((2 : ℕ) : ℂ) := by norm_num
  refine ⟨discreteAppellF4₂_disc_a_add_c₁_add (-2) 3 3 (1 / 2) (k := 1) one_ne_zero
    natCast_two_add_ne_zero (Or.inr (Or.inl ⟨2, by decide, ha⟩)) 1 1, ?_⟩
  rw [discreteAppellF4₂_eq_sum_of_a_neg_natCast (L := 1) 3 2 3 (1 / 2) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, one_pow, mul_one,
    discreteAppellF4₂Coeff_def, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

end Papers.arxiv_2402_18931
