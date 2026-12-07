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
# Discrete Analogue $\mathcal{F}_4^{(1)}$:
Difference Contiguous and Recursion Relations

Formal and analytic simple difference relations and all 28 pairwise first- and second-order
difference recursion relations for $\mathcal{F}_4^{(1)}$ (Section 5) from Dwivedi and Sahai
(`arXiv:2402.18931v2`).

## Main declarations

* `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_def`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_apply`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_zero_zero`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_one_one`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_eq_discreteTheta`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_eq_seriesDiscreteTheta`,
  `Papers.arxiv_2402_18931.coeff_bivDiscreteEulerShiftOp`,
  `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp_comm`,
  `Papers.arxiv_2402_18931.coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series`.
* `Papers.arxiv_2402_18931.discreteAppellF4₁_bivDiscreteEulerShiftOp_eq`,
  `Papers.arxiv_2402_18931.discreteAppellF4₁_bivDiscreteEulerShiftOp_pair_eq_zero`.
* Section 5 formal and analytic terminating difference relations for $\mathcal{F}_4^{(1)}$:
  8 simple relations (`discreteAppellF4₁Series_disc_a_add_one` through
  `discreteAppellF4₁Series_disc_c₂_add_one` and `discreteAppellF4₁_disc_a_add_one` through
  `discreteAppellF4₁_disc_c₂_add_one`) and all 28 pairwise difference recursion relations
  (`discreteAppellF4₁Series_disc_a_add_sub` through `discreteAppellF4₁Series_disc_c₂_sub_add` and
  `discreteAppellF4₁_disc_a_add_sub` through `discreteAppellF4₁_disc_c₂_sub_add`).
* Non-vacuity evaluation witnesses `Papers.arxiv_2402_18931.discreteAppellF4₁_disc_witness` and
  `Papers.arxiv_2402_18931.discreteAppellF4₁_disc_neg_nat_witness`.

## Source correspondence

* `main.tex` (`arXiv:2402.18931v2`, `namespace Papers.arxiv_2402_18931`):
  - Section 5 (`lines 581–588`): 8 simple difference relations for $\mathcal{F}_4^{(1)}$.
  - Section 5 (`lines 592–628`): 28 pairwise difference recursion relations for
    $\mathcal{F}_4^{(1)}$.

## Formalization Notes

None for the compiled equations in `lines 581–628` under the standard non-zero step
(`k₁, k₂ ≠ 0`) and non-pole denominator hypotheses (`c₁, c₂ ∉ -ℕ`), with analytic polynomial
equality holding across all terminating regimes (`t₁, t₂ ∈ ℕ` with `k₁, k₂ ≠ 0`, or `a, b ∈ -ℕ`
with `1 ≤ L` whenever `a + 1` resp. `b + 1` appears).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_18931

open Hypergeometric

open Complex Finset

/-! ### 1. Bivariate Discrete Euler Shift Operators and Analytic Transfer -/

section Operators

/-- Weighted bivariate discrete Euler shift operator
`(α * k₁⁻¹ * Θ₁ + β * k₂⁻¹ * Θ₂ + c) G s₁ s₂` on `G : ℂ → ℂ → M`. -/
@[expose] def bivDiscreteEulerShiftOp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ) : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M) where
  toFun G s₁ s₂ :=
    α • ((k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂))) +
      β • ((k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1)))) + c • G s₁ s₂
  map_add' G₁ G₂ := by
    ext s₁ s₂
    simp only [Pi.add_apply, add_sub_add_comm, smul_add]
    abel
  map_smul' r G := by
    ext s₁ s₂
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_add, smul_comm r]

/-- Definitional expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp`. -/
theorem bivDiscreteEulerShiftOp_def {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → M) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c G = fun s₁ s₂ ↦
      α • ((k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂))) +
        β • ((k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1)))) + c • G s₁ s₂ :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp`. -/
theorem bivDiscreteEulerShiftOp_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → M) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c G s₁ s₂ =
      α • ((k₁ : ℂ)⁻¹ • (s₁ • (G s₁ s₂ - G (s₁ - 1) s₂))) +
        β • ((k₂ : ℂ)⁻¹ • (s₂ • (G s₁ s₂ - G s₁ (s₂ - 1)))) + c • G s₁ s₂ :=
  rfl

/-- `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp 0 0` reduces to scalar multiplication. -/
@[simp, grind =]
theorem bivDiscreteEulerShiftOp_zero_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → M) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShiftOp 0 0 k₁ k₂ c G s₁ s₂ = c • G s₁ s₂ := by
  rw [bivDiscreteEulerShiftOp_apply]
  simp

/-- `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp 1 1` coincides with
`Papers.arxiv_2402_18931.bivDiscreteEulerShift`. -/
theorem bivDiscreteEulerShiftOp_one_one {M : Type*} [AddCommGroup M] [Module ℂ M]
    (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → M) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ c G = bivDiscreteEulerShift k₁ k₂ c G := by
  ext s₁ s₂
  rw [bivDiscreteEulerShiftOp_apply, bivDiscreteEulerShift_apply, one_smul, one_smul]

/-- Expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp` on `ℂ`-valued functions via
`DiscreteDiff.discreteTheta`. -/
theorem bivDiscreteEulerShiftOp_eq_discreteTheta (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ)
    (G : ℂ → ℂ → ℂ) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c G s₁ s₂ =
      α * (k₁ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun u ↦ G u s₂) s₁ +
        β * (k₂ : ℂ)⁻¹ * DiscreteDiff.discreteTheta (fun v ↦ G s₁ v) s₂ + c * G s₁ s₂ := by
  rw [bivDiscreteEulerShiftOp_apply, DiscreteDiff.discreteTheta_apply,
    DiscreteDiff.discreteTheta_apply]
  simp only [smul_eq_mul, mul_assoc]

/-- Expansion of `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp` on `MvPowerSeries` families via
`Papers.arxiv_2402_18931.seriesDiscreteTheta`. -/
theorem bivDiscreteEulerShiftOp_eq_seriesDiscreteTheta {σ : Type*}
    (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → MvPowerSeries σ ℂ) (s₁ s₂ : ℂ) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c G s₁ s₂ =
      (α * (k₁ : ℂ)⁻¹) • seriesDiscreteTheta (fun u ↦ G u s₂) s₁ +
        (β * (k₂ : ℂ)⁻¹) • seriesDiscreteTheta (fun v ↦ G s₁ v) s₂ + c • G s₁ s₂ := by
  rw [bivDiscreteEulerShiftOp_apply, seriesDiscreteTheta_apply, seriesDiscreteTheta_apply]
  simp only [smul_smul, mul_assoc]

/-- Coefficient extraction for `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp` on
`MvPowerSeries`. -/
@[simp, grind =]
theorem coeff_bivDiscreteEulerShiftOp {σ : Type*}
    (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ) (G : ℂ → ℂ → MvPowerSeries σ ℂ) (s₁ s₂ : ℂ)
    (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (bivDiscreteEulerShiftOp α β k₁ k₂ c G s₁ s₂) =
      bivDiscreteEulerShiftOp α β k₁ k₂ c (fun u v ↦ MvPowerSeries.coeff d (G u v)) s₁ s₂ := by
  rw [bivDiscreteEulerShiftOp_apply, bivDiscreteEulerShiftOp_apply]
  simp only [map_add, map_sub, map_smul]

/-- Any two `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp` operators commute pairwise. -/
theorem bivDiscreteEulerShiftOp_comm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α₁ β₁ α₂ β₂ : ℂ) (k₁ k₂ : ℕ) (c₁ c₂ : ℂ) (G : ℂ → ℂ → M) :
    bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ G) =
      bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ (bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁ G) := by
  ext s₁ s₂
  simp only [bivDiscreteEulerShiftOp_apply, smul_add, smul_sub, smul_smul]
  module


/-- Eigen-action of `Papers.arxiv_2402_18931.bivDiscreteEulerShiftOp` on `discreteAppellF4₁Series`.
-/
theorem coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series
    (a b c₁ c₂ α β c : ℂ) {k₁ k₂ : ℕ} (hα : α = 0 ∨ k₁ ≠ 0) (hβ : β = 0 ∨ k₂ ≠ 0)
    (s₁ s₂ : ℂ) (nu : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff nu (bivDiscreteEulerShiftOp α β k₁ k₂ c
        (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂) s₁ s₂) =
      (c + α * (nu 0 : ℂ) + β * (nu 1 : ℂ)) *
        discreteAppellF4₁Coeff a b c₁ c₂ s₁ s₂ k₁ k₂ (nu 0) (nu 1) := by
  rw [coeff_bivDiscreteEulerShiftOp, bivDiscreteEulerShiftOp_eq_discreteTheta]
  simp only [coeff_discreteAppellF4₁Series, discreteTheta_discreteAppellF4₁Coeff_fst,
    discreteTheta_discreteAppellF4₁Coeff_snd]
  rcases hα with rfl | hk₁ <;> rcases hβ with rfl | hk₂
  · simp
  · have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
    simp only [zero_mul, zero_add]
    field_simp [hk₂0]
    ring
  · have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
    simp only [zero_mul, add_zero]
    field_simp [hk₁0]
    ring
  · have hk₁0 : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₁
    have hk₂0 : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk₂
    field_simp [hk₁0, hk₂0]
    ring


private lemma bivOpPair_LL {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → ℂ → M}
    (hcomm : opB₂ (opB₁ f) = opB₁ (opB₂ f))
    (h₁ : ∀ u v, c₁ • f₁ u v = opB₁ f u v) (h₂ : ∀ u v, c₂ • f₂ u v = opB₂ f u v)
    (t₁ t₂ : ℂ) :
    c₁ • opB₂ f₁ t₁ t₂ - c₂ • opB₁ f₂ t₁ t₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id) opB₁
    (c₂ • LinearMap.id) opB₂ hcomm (funext fun u ↦ funext (h₁ u))
    (funext fun u ↦ funext (h₂ u))
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul] using congrFun (congrFun h t₁) t₂

private lemma bivOpPair_LR {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → ℂ → M}
    (h₁ : ∀ u v, c₁ • f₁ u v = opB₁ f u v) (h₂ : ∀ u v, opB₂ f₂ u v = c₂ • f u v)
    (t₁ t₂ : ℂ) :
    (c₁ * c₂) • f₁ t₁ t₂ - opB₁ (opB₂ f₂) t₁ t₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim (c₁ • LinearMap.id) opB₁
    opB₂ (c₂ • LinearMap.id) (by simp [map_smul])
    (funext fun u ↦ funext (h₁ u)) (funext fun u ↦ funext (h₂ u))
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_smul, mul_comm c₂ c₁] using congrFun (congrFun h t₁) t₂

private lemma bivOpPair_LR_comm {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → ℂ → M}
    (hcomm : ∀ g : ℂ → ℂ → M, opB₁ (opB₂ g) = opB₂ (opB₁ g))
    (h₁ : ∀ u v, c₁ • f₁ u v = opB₁ f u v) (h₂ : ∀ u v, opB₂ f₂ u v = c₂ • f u v)
    (t₁ t₂ : ℂ) :
    (c₁ * c₂) • f₁ t₁ t₂ - opB₂ (opB₁ f₂) t₁ t₂ = 0 := by
  rw [← hcomm]
  exact bivOpPair_LR opB₁ opB₂ h₁ h₂ t₁ t₂

private lemma bivOpPair_RL {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → ℂ → M}
    (hcomm : ∀ g : ℂ → ℂ → M, opB₂ (opB₁ g) = opB₁ (opB₂ g))
    (h₁ : ∀ u v, opB₁ f₁ u v = c₁ • f u v) (h₂ : ∀ u v, c₂ • f₂ u v = opB₂ f u v)
    (t₁ t₂ : ℂ) :
    opB₁ (opB₂ f₁) t₁ t₂ - (c₁ * c₂) • f₂ t₁ t₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim opB₁ (c₁ • LinearMap.id)
    (c₂ • LinearMap.id) opB₂ (by simp [map_smul])
    (funext fun u ↦ funext (h₁ u)) (funext fun u ↦ funext (h₂ u))
  rw [← hcomm]
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, smul_smul] using congrFun (congrFun h t₁) t₂

private lemma bivOpPair_RR {M : Type*} [AddCommGroup M] [Module ℂ M]
    (opB₁ opB₂ : (ℂ → ℂ → M) →ₗ[ℂ] (ℂ → ℂ → M)) {c₁ c₂ : ℂ} {f f₁ f₂ : ℂ → ℂ → M}
    (h₁ : ∀ u v, opB₁ f₁ u v = c₁ • f u v) (h₂ : ∀ u v, opB₂ f₂ u v = c₂ • f u v)
    (t₁ t₂ : ℂ) :
    c₂ • opB₁ f₁ t₁ t₂ - c₁ • opB₂ f₂ t₁ t₂ = 0 := by
  have h := MvPowerSeries.commuting_operator_pair_elim opB₁ (c₁ • LinearMap.id)
    opB₂ (c₂ • LinearMap.id) (by simp [smul_smul, mul_comm])
    (funext fun u ↦ funext (h₁ u)) (funext fun u ↦ funext (h₂ u))
  simpa only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply] using congrFun (congrFun h t₁) t₂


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

private lemma bivDiscreteEulerShiftOp_bivSeriesEval_natCast
    {T₁ T₂ : ℕ} (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ)
    (S : ℂ → ℂ → MvPowerSeries (Fin 2) ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ)
    (h : ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂,
      F (n₁ : ℂ) (n₂ : ℂ) = bivSeriesEval (T₁ + 1) (T₂ + 1) (S (n₁ : ℂ) (n₂ : ℂ)) x y)
    {n₁ n₂ : ℕ} (hn₁ : n₁ ≤ T₁) (hn₂ : n₂ ≤ T₂) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c F (n₁ : ℂ) (n₂ : ℂ) =
      bivSeriesEval (T₁ + 1) (T₂ + 1)
        (bivDiscreteEulerShiftOp α β k₁ k₂ c S (n₁ : ℂ) (n₂ : ℂ)) x y := by
  have h1 : DiscreteDiff.discreteTheta (fun u ↦ F u (n₂ : ℂ)) (n₁ : ℂ) =
      DiscreteDiff.discreteTheta (fun u ↦ bivSeriesEval (T₁ + 1) (T₂ + 1) (S u (n₂ : ℂ)) x y)
        (n₁ : ℂ) :=
    discreteTheta_eq_of_natCast_le_loc _ _ (fun m hm ↦ h m hm n₂ hn₂) n₁ hn₁
  have h2 : DiscreteDiff.discreteTheta (fun v ↦ F (n₁ : ℂ) v) (n₂ : ℂ) =
      DiscreteDiff.discreteTheta (fun v ↦ bivSeriesEval (T₁ + 1) (T₂ + 1) (S (n₁ : ℂ) v) x y)
        (n₂ : ℂ) :=
    discreteTheta_eq_of_natCast_le_loc _ _ (fun m hm ↦ h n₁ hn₁ m hm) n₂ hn₂
  rw [bivDiscreteEulerShiftOp_eq_discreteTheta, h1, h2, h n₁ hn₁ n₂ hn₂]
  simp only [bivSeriesEval_def, coeff_bivDiscreteEulerShiftOp,
    bivDiscreteEulerShiftOp_eq_discreteTheta, discreteTheta_bivariateFinsetSum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  ring

private lemma bivDiscreteEulerShiftOp_bivSeriesEval_all
    {M N : ℕ} (α β : ℂ) (k₁ k₂ : ℕ) (c : ℂ)
    (S : ℂ → ℂ → MvPowerSeries (Fin 2) ℂ) (F : ℂ → ℂ → ℂ) (x y : ℂ)
    (h : ∀ u v, F u v = bivSeriesEval M N (S u v) x y) (t₁ t₂ : ℂ) :
    bivDiscreteEulerShiftOp α β k₁ k₂ c F t₁ t₂ =
      bivSeriesEval M N (bivDiscreteEulerShiftOp α β k₁ k₂ c S t₁ t₂) x y := by
  rw [funext fun u ↦ funext (h u)]
  simp only [bivDiscreteEulerShiftOp_eq_discreteTheta, bivSeriesEval_def,
    discreteTheta_bivariateFinsetSum, coeff_bivDiscreteEulerShiftOp, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  ring


/-- Analytic simple discrete-Euler relation transfer for `discreteAppellF4₁` in the finite-support
polynomial regime (`M, N`). -/
theorem discreteAppellF4₁_bivDiscreteEulerShiftOp_eq {M N : ℕ} {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ → ℂ → ℂ} {S₁ S₂ : ℂ → ℂ → MvPowerSeries (Fin 2) ℂ}
    {α₁ β₁ c₁ α₂ β₂ c₂ : ℂ}
    (hf₁ : ∀ u v x y, f₁ u v x y = bivSeriesEval M N (S₁ u v) x y)
    (hf₂ : ∀ u v x y, f₂ u v x y = bivSeriesEval M N (S₂ u v) x y)
    (heq : bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁ S₁ t₁ t₂ =
      bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ S₂ t₁ t₂) (x y : ℂ) :
    bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁ (fun u v ↦ f₁ u v x y) t₁ t₂ =
      bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ (fun u v ↦ f₂ u v x y) t₁ t₂ := by
  rw [bivDiscreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ _ _ x y (fun u v ↦ hf₁ u v x y),
    bivDiscreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ _ _ x y (fun u v ↦ hf₂ u v x y), heq]

/-- Analytic pairwise discrete-Euler recursion transfer for `discreteAppellF4₁` in the
finite-support polynomial regime (`M, N`). -/
theorem discreteAppellF4₁_bivDiscreteEulerShiftOp_pair_eq_zero {M N : ℕ} {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {f₁ f₂ : ℂ → ℂ → ℂ → ℂ → ℂ} {S₁ S₂ : ℂ → ℂ → MvPowerSeries (Fin 2) ℂ}
    {α₁ β₁ c₁ α₂ β₂ c₂ γ₁ δ₁ d₁ γ₂ δ₂ d₂ : ℂ}
    (hf₁ : ∀ u v x y, f₁ u v x y = bivSeriesEval M N (S₁ u v) x y)
    (hf₂ : ∀ u v x y, f₂ u v x y = bivSeriesEval M N (S₂ u v) x y)
    (heq : bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁
        (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ S₁) t₁ t₂ -
      bivDiscreteEulerShiftOp γ₁ δ₁ k₁ k₂ d₁
        (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ d₂ S₂) t₁ t₂ = 0) (x y : ℂ) :
    bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ c₁
        (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ (fun u v ↦ f₁ u v x y)) t₁ t₂ -
      bivDiscreteEulerShiftOp γ₁ δ₁ k₁ k₂ d₁
        (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ d₂ (fun u v ↦ f₂ u v x y)) t₁ t₂ = 0 := by
  have h1 : ∀ u v, bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ (fun u' v' ↦ f₁ u' v' x y) u v =
      bivSeriesEval M N (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ c₂ S₁ u v) x y := fun u v ↦
    bivDiscreteEulerShiftOp_bivSeriesEval_all α₂ β₂ k₁ k₂ c₂ S₁ _ x y (fun a' b' ↦ hf₁ a' b' x y)
      u v
  have h2 : ∀ u v, bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ d₂ (fun u' v' ↦ f₂ u' v' x y) u v =
      bivSeriesEval M N (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ d₂ S₂ u v) x y := fun u v ↦
    bivDiscreteEulerShiftOp_bivSeriesEval_all γ₂ δ₂ k₁ k₂ d₂ S₂ _ x y (fun a' b' ↦ hf₂ a' b' x y)
      u v
  rw [bivDiscreteEulerShiftOp_bivSeriesEval_all α₁ β₁ k₁ k₂ c₁ _ _ x y h1,
    bivDiscreteEulerShiftOp_bivSeriesEval_all γ₁ δ₁ k₁ k₂ d₁ _ _ x y h2,
    ← bivSeriesEval_sub, heq, bivSeriesEval_zero]


end Operators

/-! ### 2. Formal Difference Contiguous Relations for `F₄⁽¹⁾` -/

section F4OneDiscSeries

variable (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}

/-- Simple `a + 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ =
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂) t₁ t₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inr hk₂)]
  simpa only [one_mul, add_assoc] using discreteAppellF4₁Coeff_a_add_one a b c₁ c₂ t₁ t₂ k₁ k₂
    (nu 0) (nu 1)

/-- Simple `a - 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ =
      (a - 1) • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inr hk₂)]
  rw [show a - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = a + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₁Coeff_a_sub_one]

/-- Simple `b + 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    b • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ =
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂) t₁ t₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inr hk₂)]
  simpa only [one_mul, add_assoc] using discreteAppellF4₁Coeff_b_add_one a b c₁ c₂ t₁ t₂ k₁ k₂
    (nu 0) (nu 1)

/-- Simple `b - 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_sub_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂) t₁ t₂ =
      (b - 1) • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inr hk₂)]
  rw [show b - 1 + 1 * (nu 0 : ℂ) + 1 * (nu 1 : ℂ) = b + (nu 0 : ℂ) + (nu 1 : ℂ) - 1 by ring,
    ← discreteAppellF4₁Coeff_b_sub_one]

/-- Simple `c₁ - 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_sub_one {c₁ : ℂ} (hk₁ : k₁ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ =
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂) t₁ t₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inl rfl)]
  rw [discreteAppellF4₁Coeff_c₁_sub_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₁ (nu 0))]
  ring

/-- Simple `c₁ + 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_add_one {c₁ : ℂ} (hk₁ : k₁ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂) t₁ t₂ =
      c₁ • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inr hk₁) (Or.inl rfl)]
  rw [← discreteAppellF4₁Coeff_c₁_add_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₁ 0) (hc₁ (nu 0))]
  ring

/-- Simple `c₂ - 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₂_sub_one {c₂ : ℂ} (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ - 1) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ =
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series a b c₁ c₂ u v k₁ k₂) t₁ t₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inl rfl) (Or.inr hk₂)]
  rw [discreteAppellF4₁Coeff_c₂_sub_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0)
    (by simpa only [sub_add_eq_add_sub] using hc₂ (nu 1))]
  ring

/-- Simple `c₂ + 1` discrete-Euler relation for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₂_add_one {c₂ : ℂ} (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂) t₁ t₂ =
      c₂ • discreteAppellF4₁Series a b c₁ c₂ t₁ t₂ k₁ k₂ := by
  ext nu
  rw [MvPowerSeries.coeff_smul, coeff_discreteAppellF4₁Series,
    coeff_bivDiscreteEulerShiftOp_discreteAppellF4₁Series _ _ _ _ _ _ _
      (Or.inl rfl) (Or.inr hk₂)]
  rw [← discreteAppellF4₁Coeff_c₂_add_one _ _ _ _ _ _ _ _ _
    (by simpa only [Nat.cast_zero, add_zero] using hc₂ 0) (hc₂ (nu 1))]
  ring

/-- Pairwise `(a + 1, a - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (a * (a - 1)) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(a + 1, b - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_b_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (a * (b - 1)) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(a + 1, c₁ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (a * c₁) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(a + 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (a * c₂) • discreteAppellF4₁Series (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(a + 1, b + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_b_add (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    a • bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series (a + 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      b • bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁Series a (b + 1) c₁ c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b)
    (bivDiscreteEulerShiftOp_comm 1 1 1 1 k₁ k₂ b a _)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(a + 1, c₁ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    a • bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series (a + 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (c₁ - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ - 1) c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp_comm 1 0 1 1 k₁ k₂ (c₁ - 1) a _)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(a + 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_add_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    a • bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series (a + 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (c₂ - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ - 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ a) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 1 k₁ k₂ (c₂ - 1) a _)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(a - 1, b + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_b_add (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂)) t₁ t₂ -
      (b * (a - 1)) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm b (a - 1)]
  exact bivOpPair_RL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1))
    (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp_comm 1 1 1 1 k₁ k₂ b (a - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(a - 1, c₁ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂)) t₁ t₂ -
      ((c₁ - 1) * (a - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₁ - 1) (a - 1)]
  exact bivOpPair_RL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1))
    (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp_comm 1 0 1 1 k₁ k₂ (c₁ - 1) (a - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(a - 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂)) t₁ t₂ -
      ((c₂ - 1) * (a - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₂ - 1) (a - 1)]
  exact bivOpPair_RL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1))
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 1 k₁ k₂ (c₂ - 1) (a - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(a - 1, b - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_b_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (a - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1))
    (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(a - 1, c₁ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (a - 1) • bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(a - 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_a_sub_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁Series (a - 1) b c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (a - 1) • bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(b + 1, b - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    (b * (b - 1)) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ b (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂) t₁ t₂

/-- Pairwise `(b + 1, c₁ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    b • bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b + 1) c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (c₁ - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ - 1) c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp_comm 1 0 1 1 k₁ k₂ (c₁ - 1) b _)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(b + 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    b • bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b + 1) c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (c₂ - 1) • bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ - 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 1 k₁ k₂ (c₂ - 1) b _)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(b + 1, c₁ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    (b * c₁) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁ (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR_comm (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (bivDiscreteEulerShiftOp_comm 1 1 1 0 k₁ k₂ b c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(b + 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_add_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (b * c₂) • discreteAppellF4₁Series a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂ (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂)) t₁ t₂ = 0 :=
  bivOpPair_LR_comm (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (bivDiscreteEulerShiftOp_comm 1 1 0 1 k₁ k₂ b c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(b - 1, c₁ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_sub_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂)) t₁ t₂ -
      ((c₁ - 1) * (b - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₁ - 1) (b - 1)]
  exact bivOpPair_RL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1))
    (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp_comm 1 0 1 1 k₁ k₂ (c₁ - 1) (b - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(b - 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_sub_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂)) t₁ t₂ -
      ((c₂ - 1) * (b - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 := by
  rw [mul_comm (c₂ - 1) (b - 1)]
  exact bivOpPair_RL (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1))
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 1 k₁ k₂ (c₂ - 1) (b - 1))
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(b - 1, c₁ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_sub_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) :
    c₁ • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (b - 1) • bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁) t₁ t₂

/-- Pairwise `(b - 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_b_sub_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁Series a (b - 1) c₁ c₂ u v k₁ k₂) t₁ t₂ -
      (b - 1) • bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

private lemma add_ne_zero_of_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    c + (n : ℂ) ≠ 0 := by
  simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hc (n + 1)

/-- Pairwise `(c₁ - 1, c₁ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_sub_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) :
    (c₁ * (c₁ - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂)) t₁ t₂ = 0 := by
  rw [mul_comm c₁ (c₁ - 1)]
  exact bivOpPair_LR (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁
      (add_ne_zero_of_sub_one hc₁)) t₁ t₂

/-- Pairwise `(c₁ - 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_sub_c₂_sub {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₁ - 1) • bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ - 1) c₂ u v k₁ k₂) t₁ t₂ -
      (c₂ - 1) • bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ - 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_LL (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 0 k₁ k₂ (c₂ - 1) (c₁ - 1) _)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(c₁ - 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_sub_c₂_add {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    (c₂ * (c₁ - 1)) • discreteAppellF4₁Series a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂)) t₁ t₂ = 0 := by
  rw [mul_comm c₂ (c₁ - 1)]
  exact bivOpPair_LR (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1))
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(c₁ + 1, c₂ - 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_add_c₂_sub {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁ (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂)) t₁ t₂ -
      (c₁ * (c₂ - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ = 0 :=
  bivOpPair_RL (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁)
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp_comm 0 1 1 0 k₁ k₂ (c₂ - 1) c₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(c₁ + 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₁_add_c₂_add {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) :
    c₂ • bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁Series a b (c₁ + 1) c₂ u v k₁ k₂) t₁ t₂ -
      c₁ • bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂) t₁ t₂ = 0 :=
  bivOpPair_RR (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂) t₁ t₂

/-- Pairwise `(c₂ - 1, c₂ + 1)` difference recursion for `discreteAppellF4₁Series`. -/
theorem discreteAppellF4₁Series_disc_c₂_sub_add {c₂ : ℂ} (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) :
    (c₂ * (c₂ - 1)) • discreteAppellF4₁Series a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁Series a b c₁ (c₂ + 1) u v k₁ k₂)) t₁ t₂ = 0 := by
  rw [mul_comm c₂ (c₂ - 1)]
  exact bivOpPair_LR (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1))
    (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂)
    (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂
      (add_ne_zero_of_sub_one hc₂)) t₁ t₂

end F4OneDiscSeries

/-! ### 3. Analytic Terminating Difference Relations for `F₄⁽¹⁾` -/

private lemma f41_eval_of_t_natCast {T₁ T₂ n₁ n₂ : ℕ} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hn₁ : n₁ ≤ T₁) (hn₂ : n₂ ≤ T₂)
    (a b c₁ c₂ x y : ℂ) :
    discreteAppellF4₁ a b c₁ c₂ (n₁ : ℂ) (n₂ : ℂ) k₁ k₂ x y =
      bivSeriesEval (T₁ + 1) (T₂ + 1)
        (discreteAppellF4₁Series a b c₁ c₂ (n₁ : ℂ) (n₂ : ℂ) k₁ k₂) x y :=
  discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ h ↦ h.elim
    (fun hm ↦ discreteAppellF4₁Coeff_eq_zero_of_t₁_natCast_le _ _ _ _ _ hk₁ rfl (by omega))
    (fun hn ↦ discreteAppellF4₁Coeff_eq_zero_of_t₂_natCast_le _ _ _ _ _ hk₂ rfl (by omega))) x y

private lemma f41_disc_L_term {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c α β d : ℂ} {x y : ℂ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ M : ℕ,
        (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
        (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)))
    (h : ∀ u v, c • discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ =
      bivDiscreteEulerShiftOp α β k₁ k₂ d
        (fun u' v' ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u' v' k₁ k₂) u v) :
    c * discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂ x y =
      bivDiscreteEulerShiftOp α β k₁ k₂ d
        (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y) t₁ t₂ := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, rfl, rfl⟩ | ⟨M, hf₁, hf₂⟩
  · rw [f41_eval_of_t_natCast hk₁ hk₂ le_rfl le_rfl,
      bivDiscreteEulerShiftOp_bivSeriesEval_natCast α β k₁ k₂ d
        (fun u v ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂)
        (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y) x y
        (fun _ hn₁ _ hn₂ ↦ f41_eval_of_t_natCast hk₁ hk₂ hn₁ hn₂ _ _ _ _ x y) le_rfl le_rfl,
      ← h, bivSeriesEval_smul]
  · rw [hf₁, bivDiscreteEulerShiftOp_bivSeriesEval_all _ _ _ _ _ _ _ x y hf₂, ← h,
      bivSeriesEval_smul]

private lemma f41_disc_R_term {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α β d c : ℂ} {x y : ℂ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ M : ℕ,
        (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
        (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)))
    (h : ∀ u v, bivDiscreteEulerShiftOp α β k₁ k₂ d
        (fun u' v' ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u' v' k₁ k₂) u v =
      c • discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) :
    bivDiscreteEulerShiftOp α β k₁ k₂ d
        (fun u v ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y) t₁ t₂ =
      c * discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂ x y :=
  (f41_disc_L_term (hterm.elim Or.inl fun ⟨M, h1, h2⟩ ↦ Or.inr ⟨M, h2, h1⟩)
    fun u v ↦ (h u v).symm).symm

private lemma f41_disc_pair_natCast {T₁ T₂ : ℕ} {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (ht₁ : t₁ = (T₁ : ℂ)) (ht₂ : t₂ = (T₂ : ℂ))
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ γ₁ δ₁ e₁ γ₂ δ₂ e₂ : ℂ}
    (h : bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂)) t₁ t₂ -
      bivDiscreteEulerShiftOp γ₁ δ₁ k₁ k₂ e₁ (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ e₂
        (fun u v ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂)) t₁ t₂ = 0)
    (x y : ℂ) :
    bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y)) t₁ t₂ -
      bivDiscreteEulerShiftOp γ₁ δ₁ k₁ k₂ e₁ (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ e₂
        (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y)) t₁ t₂ = 0 := by
  subst ht₁; subst ht₂
  have h1 : ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂,
      bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
          (fun u v ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y) (n₁ : ℂ) (n₂ : ℂ) =
        bivSeriesEval (T₁ + 1) (T₂ + 1) (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
          (fun u v ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) (n₁ : ℂ) (n₂ : ℂ))
          x y := fun _ hn₁ _ hn₂ ↦
    bivDiscreteEulerShiftOp_bivSeriesEval_natCast α₂ β₂ k₁ k₂ d₂ _ _ x y
      (fun _ hm₁ _ hm₂ ↦ f41_eval_of_t_natCast hk₁ hk₂ hm₁ hm₂ _ _ _ _ x y) hn₁ hn₂
  have h2 : ∀ n₁ ≤ T₁, ∀ n₂ ≤ T₂,
      bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ e₂
          (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y) (n₁ : ℂ) (n₂ : ℂ) =
        bivSeriesEval (T₁ + 1) (T₂ + 1) (bivDiscreteEulerShiftOp γ₂ δ₂ k₁ k₂ e₂
          (fun u v ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) (n₁ : ℂ) (n₂ : ℂ))
          x y := fun _ hn₁ _ hn₂ ↦
    bivDiscreteEulerShiftOp_bivSeriesEval_natCast γ₂ δ₂ k₁ k₂ e₂ _ _ x y
      (fun _ hm₁ _ hm₂ ↦ f41_eval_of_t_natCast hk₁ hk₂ hm₁ hm₂ _ _ _ _ x y) hn₁ hn₂
  rw [bivDiscreteEulerShiftOp_bivSeriesEval_natCast α₁ β₁ k₁ k₂ d₁ _ _ x y h1 le_rfl le_rfl,
    bivDiscreteEulerShiftOp_bivSeriesEval_natCast γ₁ δ₁ k₁ k₂ e₁ _ _ x y h2 le_rfl le_rfl,
    ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f41_disc_LR_term {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c α₁ β₁ d₁ α₂ β₂ d₂ : ℂ} {x y : ℂ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ M : ℕ,
        (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
        (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)))
    (h : c • discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂ -
      bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂)) t₁ t₂ = 0) :
    c * discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y)) t₁ t₂ = 0 := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨M, hf₁, hf₂⟩
  · have hp := f41_disc_pair_natCast (α₁ := 0) (β₁ := 0) (d₁ := c) (α₂ := 0) (β₂ := 0) (d₂ := 1)
      hk₁ hk₂ ht₁ ht₂ (by simpa only [bivDiscreteEulerShiftOp_zero_zero, one_smul] using h) x y
    simpa only [bivDiscreteEulerShiftOp_zero_zero, smul_eq_mul, one_mul] using hp
  · have h2 : ∀ u v, bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u' v' ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u' v' k₁ k₂ x y) u v =
        bivSeriesEval M M (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
          (fun u' v' ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u' v' k₁ k₂) u v) x y :=
      bivDiscreteEulerShiftOp_bivSeriesEval_all α₂ β₂ k₁ k₂ d₂ _ _ x y hf₂
    rw [hf₁, bivDiscreteEulerShiftOp_bivSeriesEval_all α₁ β₁ k₁ k₂ d₁ _ _ x y h2,
      ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f41_disc_RL_term {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ α₁ β₁ d₁ α₂ β₂ d₂ c : ℂ} {x y : ℂ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ M : ℕ,
        (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
        (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)))
    (h : bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂)) t₁ t₂ -
      c • discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂ = 0) :
    bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁ (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y)) t₁ t₂ -
      c * discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ t₁ t₂ k₁ k₂ x y = 0 := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨M, hf₁, hf₂⟩
  · have hp := f41_disc_pair_natCast (γ₁ := 0) (δ₁ := 0) (e₁ := c) (γ₂ := 0) (δ₂ := 0) (e₂ := 1)
      hk₁ hk₂ ht₁ ht₂ (by simpa only [bivDiscreteEulerShiftOp_zero_zero, one_smul] using h) x y
    simpa only [bivDiscreteEulerShiftOp_zero_zero, smul_eq_mul, one_mul] using hp
  · have h1 : ∀ u v, bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u' v' ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u' v' k₁ k₂ x y) u v =
        bivSeriesEval M M (bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
          (fun u' v' ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u' v' k₁ k₂) u v) x y :=
      bivDiscreteEulerShiftOp_bivSeriesEval_all α₂ β₂ k₁ k₂ d₂ _ _ x y hf₁
    rw [bivDiscreteEulerShiftOp_bivSeriesEval_all α₁ β₁ k₁ k₂ d₁ _ _ x y h1, hf₂,
      ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f41_disc_LL_term {k₁ k₂ : ℕ} {t₁ t₂ : ℂ}
    {a₁ b₁ c₁₁ c₁₂ a₂ b₂ c₂₁ c₂₂ c₁ α₁ β₁ d₁ c₂ α₂ β₂ d₂ : ℂ} {x y : ℂ}
    (hterm : (k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ M : ℕ,
        (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
        (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
          bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)))
    (h : c₁ • bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁
        (fun u v ↦ discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) t₁ t₂ -
      c₂ • bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) t₁ t₂ = 0) :
    c₁ * bivDiscreteEulerShiftOp α₁ β₁ k₁ k₂ d₁
        (fun u v ↦ discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y) t₁ t₂ -
      c₂ * bivDiscreteEulerShiftOp α₂ β₂ k₁ k₂ d₂
        (fun u v ↦ discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y) t₁ t₂ = 0 := by
  rcases hterm with ⟨hk₁, hk₂, T₁, T₂, ht₁, ht₂⟩ | ⟨M, hf₁, hf₂⟩
  · have hp := f41_disc_pair_natCast (α₁ := 0) (β₁ := 0) (d₁ := c₁)
      (γ₁ := 0) (δ₁ := 0) (e₁ := c₂) hk₁ hk₂ ht₁ ht₂
      (by simpa only [bivDiscreteEulerShiftOp_zero_zero] using h) x y
    simpa only [bivDiscreteEulerShiftOp_zero_zero, smul_eq_mul] using hp
  · rw [bivDiscreteEulerShiftOp_bivSeriesEval_all α₁ β₁ k₁ k₂ d₁ _ _ x y hf₁,
      bivDiscreteEulerShiftOp_bivSeriesEval_all α₂ β₂ k₁ k₂ d₂ _ _ x y hf₂,
      ← bivSeriesEval_smul, ← bivSeriesEval_smul, ← bivSeriesEval_sub, h, bivSeriesEval_zero]

private lemma f41_eval_aNeg {L : ℕ} {a a' : ℂ} (h : a' = a ∨ a' = a - 1 ∨ (1 ≤ L ∧ a' = a + 1))
    (ha : a = -(L : ℂ)) {b' c₁' c₂' : ℂ} {k₁ k₂ : ℕ} {x y : ℂ} :
    ∀ u v, discreteAppellF4₁ a' b' c₁' c₂' u v k₁ k₂ x y =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₁Series a' b' c₁' c₂' u v k₁ k₂) x y := by
  intro u v
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast _ _ _ _ _ ha (by omega)) x y
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast (L := L + 1) _ _ _ _ _
        (by push_cast; rw [ha]; ring) (by omega)) x y
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_a_neg_natCast (L := L - 1) _ _ _ _ _
        (by rw [Nat.cast_sub hL, ha]; ring) (by omega)) x y

private lemma f41_eval_bNeg {L : ℕ} {b b' : ℂ} (h : b' = b ∨ b' = b - 1 ∨ (1 ≤ L ∧ b' = b + 1))
    (hb : b = -(L : ℂ)) {a' c₁' c₂' : ℂ} {k₁ k₂ : ℕ} {x y : ℂ} :
    ∀ u v, discreteAppellF4₁ a' b' c₁' c₂' u v k₁ k₂ x y =
      bivSeriesEval (L + 2) (L + 2) (discreteAppellF4₁Series a' b' c₁' c₂' u v k₁ k₂) x y := by
  intro u v
  rcases h with rfl | rfl | ⟨hL, rfl⟩
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast _ _ _ _ _ hb (by omega)) x y
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast (L := L + 1) _ _ _ _ _
        (by push_cast; rw [hb]; ring) (by omega)) x y
  · exact discreteAppellF4₁_eq_bivSeriesEval_of_support (fun _ _ _ ↦
      discreteAppellF4₁Coeff_eq_zero_of_b_neg_natCast (L := L - 1) _ _ _ _ _
        (by rw [Nat.cast_sub hL, hb]; ring) (by omega)) x y

private lemma f41_ht0 {k₁ k₂ : ℕ} {a b a₁ a₂ b₁ b₂ c₁₁ c₁₂ c₂₁ c₂₂ : ℂ} {x y : ℂ}
    {P : Prop} (hterm : P ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (ha₁ : a₁ = a ∨ a₁ = a - 1) (ha₂ : a₂ = a ∨ a₂ = a - 1)
    (hb₁ : b₁ = b ∨ b₁ = b - 1) (hb₂ : b₂ = b ∨ b₂ = b - 1) :
    P ∨ (∃ M : ℕ,
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)) :=
  hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f41_eval_aNeg (ha₁.imp id Or.inl) ha,
      f41_eval_aNeg (ha₂.imp id Or.inl) ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f41_eval_bNeg (hb₁.imp id Or.inl) hb,
      f41_eval_bNeg (hb₂.imp id Or.inl) hb⟩)

private lemma f41_htA {k₁ k₂ : ℕ} {a b a₁ a₂ b₁ b₂ c₁₁ c₁₂ c₂₁ c₂₂ : ℂ} {x y : ℂ}
    {P : Prop} (hterm : P ∨ (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ)))
    (ha₁ : a₁ = a ∨ a₁ = a - 1 ∨ a₁ = a + 1) (ha₂ : a₂ = a ∨ a₂ = a - 1 ∨ a₂ = a + 1)
    (hb₁ : b₁ = b ∨ b₁ = b - 1) (hb₂ : b₂ = b ∨ b₂ = b - 1) :
    P ∨ (∃ M : ℕ,
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)) :=
  hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2,
      f41_eval_aNeg (ha₁.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) ha,
      f41_eval_aNeg (ha₂.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) ha⟩)
    (fun ⟨L, hb⟩ ↦ ⟨L + 2, f41_eval_bNeg (hb₁.imp id Or.inl) hb,
      f41_eval_bNeg (hb₂.imp id Or.inl) hb⟩)

private lemma f41_htB {k₁ k₂ : ℕ} {a b a₁ a₂ b₁ b₂ c₁₁ c₁₂ c₂₁ c₂₂ : ℂ} {x y : ℂ}
    {P : Prop} (hterm : P ∨ (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)))
    (ha₁ : a₁ = a ∨ a₁ = a - 1) (ha₂ : a₂ = a ∨ a₂ = a - 1)
    (hb₁ : b₁ = b ∨ b₁ = b - 1 ∨ b₁ = b + 1) (hb₂ : b₂ = b ∨ b₂ = b - 1 ∨ b₂ = b + 1) :
    P ∨ (∃ M : ℕ,
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)) :=
  hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, ha⟩ ↦ ⟨L + 2, f41_eval_aNeg (ha₁.imp id Or.inl) ha,
      f41_eval_aNeg (ha₂.imp id Or.inl) ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2,
      f41_eval_bNeg (hb₁.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) hb,
      f41_eval_bNeg (hb₂.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) hb⟩)

private lemma f41_htAB {k₁ k₂ : ℕ} {a b a₁ a₂ b₁ b₂ c₁₁ c₁₂ c₂₁ c₂₂ : ℂ} {x y : ℂ}
    {P : Prop} (hterm : P ∨ (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ)))
    (ha₁ : a₁ = a ∨ a₁ = a - 1 ∨ a₁ = a + 1) (ha₂ : a₂ = a ∨ a₂ = a - 1 ∨ a₂ = a + 1)
    (hb₁ : b₁ = b ∨ b₁ = b - 1 ∨ b₁ = b + 1) (hb₂ : b₂ = b ∨ b₂ = b - 1 ∨ b₂ = b + 1) :
    P ∨ (∃ M : ℕ,
      (∀ u v, discreteAppellF4₁ a₁ b₁ c₁₁ c₁₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₁ b₁ c₁₁ c₁₂ u v k₁ k₂) x y) ∧
      (∀ u v, discreteAppellF4₁ a₂ b₂ c₂₁ c₂₂ u v k₁ k₂ x y =
        bivSeriesEval M M (discreteAppellF4₁Series a₂ b₂ c₂₁ c₂₂ u v k₁ k₂) x y)) :=
  hterm.elim Or.inl fun h ↦ Or.inr <| h.elim
    (fun ⟨L, hL, ha⟩ ↦ ⟨L + 2,
      f41_eval_aNeg (ha₁.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) ha,
      f41_eval_aNeg (ha₂.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) ha⟩)
    (fun ⟨L, hL, hb⟩ ↦ ⟨L + 2,
      f41_eval_bNeg (hb₁.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) hb,
      f41_eval_bNeg (hb₂.imp id (Or.imp id fun hh ↦ ⟨hL, hh⟩)) hb⟩)

section F4OneDiscAnalytic

variable (a b c₁ c₂ t₁ t₂ : ℂ) {k₁ k₂ : ℕ}

/-- Analytic `a + 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ :=
  f41_disc_L_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_a_add_one a b c₁ c₂ u v hk₁ hk₂)

/-- Analytic `a - 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ =
      (a - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  f41_disc_R_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_a_sub_one a b c₁ c₂ u v hk₁ hk₂)

/-- Analytic `b + 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ :=
  f41_disc_L_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_b_add_one a b c₁ c₂ u v hk₁ hk₂)

/-- Analytic `b - 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_sub_one (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ =
      (b - 1) * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  f41_disc_R_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_b_sub_one a b c₁ c₂ u v hk₁ hk₂)

/-- Analytic `c₁ - 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_sub_one {c₁ : ℂ} (hk₁ : k₁ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ :=
  f41_disc_L_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_c₁_sub_one a b c₂ u v hk₁ hc₁)

/-- Analytic `c₁ + 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_add_one {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y) t₁ t₂ =
      c₁ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  f41_disc_R_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_c₁_add_one a b c₂ u v hk₁ hc₁)

/-- Analytic `c₂ - 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₂_sub_one {c₂ : ℂ} (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ a b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ :=
  f41_disc_L_term (f41_ht0 (hterm.imp_left fun ⟨h1, h⟩ ↦ ⟨h1, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_c₂_sub_one a b c₁ u v hk₂ hc₂)

/-- Analytic `c₂ + 1` discrete-Euler relation for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₂_add_one {c₂ : ℂ} (hk₂ : k₂ ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y) t₁ t₂ =
      c₂ * discreteAppellF4₁ a b c₁ c₂ t₁ t₂ k₁ k₂ x y :=
  f41_disc_R_term (f41_ht0 (hterm.imp_left fun ⟨h1, h⟩ ↦ ⟨h1, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (fun u v ↦ discreteAppellF4₁Series_disc_c₂_add_one a b c₁ u v hk₂ hc₂)

/-- Analytic `(a + 1, a - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * (a - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_sub a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(a + 1, b - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_b_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * (b - 1)) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_b_sub a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(a + 1, c₁ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * c₁) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_c₁_add a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(a + 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (a * c₂) * discreteAppellF4₁ (a + 1) b c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ a (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_c₂_add a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(a + 1, b + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_b_add (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    a * bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ (a + 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      b * bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁ a (b + 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_htAB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_b_add a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(a + 1, c₁ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ (a + 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (c₁ - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁ a b (c₁ - 1) c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_c₁_sub a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(a + 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_add_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, 1 ≤ L ∧ a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    a * bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ (a + 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ a
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ - 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_htA (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_add_c₂_sub a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(a - 1, b + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_b_add (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ -
      (b * (a - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_b_add a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(a - 1, c₁ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ -
      ((c₁ - 1) * (a - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_c₁_sub a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(a - 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ -
      ((c₂ - 1) * (a - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_c₂_sub a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(a - 1, b - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_b_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (b - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (a - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_b_sub a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(a - 1, c₁ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₁ * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (a - 1) * bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_c₁_add a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(a - 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_a_sub_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₂ * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (a - 1)
        (fun u v ↦ discreteAppellF4₁ (a - 1) b c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (a - 1) * bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_a_sub_c₂_add a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(b + 1, b - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_sub (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * (b - 1)) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 1 k₁ k₂ b (bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_add_sub a b c₁ c₂ t₁ t₂ hk₁ hk₂)

/-- Analytic `(b + 1, c₁ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ a (b + 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (c₁ - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ a b (c₁ - 1) c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_add_c₁_sub a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(b + 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    b * bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ a (b + 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ - 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_add_c₂_sub a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(b + 1, c₁ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * c₁) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁ (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_add_c₁_add a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(b + 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_add_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, 1 ≤ L ∧ b = -(L : ℂ))) (x y : ℂ) :
    (b * c₂) * discreteAppellF4₁ a (b + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂ (bivDiscreteEulerShiftOp 1 1 k₁ k₂ b
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_htB (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_add_c₂_add a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(b - 1, c₁ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_sub_c₁_sub {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ -
      ((c₁ - 1) * (b - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_sub_c₁_sub a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(b - 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_sub_c₂_sub {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y)) t₁ t₂ -
      ((c₂ - 1) * (b - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_sub_c₂_sub a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(b - 1, c₁ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_sub_c₁_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₁ * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (b - 1) * bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_sub_c₁_add a b c₂ t₁ t₂ hk₁ hk₂ hc₁)

/-- Analytic `(b - 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_b_sub_c₂_add {c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₂ * bivDiscreteEulerShiftOp 1 1 k₁ k₂ (b - 1)
        (fun u v ↦ discreteAppellF4₁ a (b - 1) c₁ c₂ u v k₁ k₂ x y) t₁ t₂ -
      (b - 1) * bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_b_sub_c₂_add a b c₁ t₁ t₂ hk₁ hk₂ hc₂)

/-- Analytic `(c₁ - 1, c₁ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_sub_add {c₁ : ℂ} (hk₁ : k₁ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0)
    (hterm : (k₂ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₁ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1) (bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₁_sub_add a b c₂ t₁ t₂ hk₁ hc₁)

/-- Analytic `(c₁ - 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_sub_c₂_sub {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₁ - 1) * bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ a b (c₁ - 1) c₂ u v k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1)
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ - 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₁_sub_c₂_sub a b t₁ t₂ hk₁ hk₂ hc₁ hc₂)

/-- Analytic `(c₁ - 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_sub_c₂_add {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ - 1 + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₂ * (c₁ - 1)) * discreteAppellF4₁ a b (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 1 0 k₁ k₂ (c₁ - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₁_sub_c₂_add a b t₁ t₂ hk₁ hk₂ hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ - 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_add_c₂_sub {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁ (bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1)
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y)) t₁ t₂ -
      (c₁ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 :=
  f41_disc_RL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₁_add_c₂_sub a b t₁ t₂ hk₁ hk₂ hc₁ hc₂)

/-- Analytic `(c₁ + 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₁_add_c₂_add {c₁ c₂ : ℂ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hc₁ : ∀ n : ℕ, c₁ + (n : ℂ) ≠ 0) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (hterm : (∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    c₂ * bivDiscreteEulerShiftOp 1 0 k₁ k₂ c₁
        (fun u v ↦ discreteAppellF4₁ a b (c₁ + 1) c₂ u v k₁ k₂ x y) t₁ t₂ -
      c₁ * bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y) t₁ t₂ = 0 :=
  f41_disc_LL_term (f41_ht0 (hterm.imp_left fun h ↦ ⟨hk₁, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₁_add_c₂_add a b t₁ t₂ hk₁ hk₂ hc₁ hc₂)

/-- Analytic `(c₂ - 1, c₂ + 1)` difference recursion for terminating `discreteAppellF4₁`. -/
theorem discreteAppellF4₁_disc_c₂_sub_add {c₂ : ℂ} (hk₂ : k₂ ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (hterm : (k₁ ≠ 0 ∧ ∃ T₁ T₂ : ℕ, t₁ = (T₁ : ℂ) ∧ t₂ = (T₂ : ℂ)) ∨
      (∃ L : ℕ, a = -(L : ℂ)) ∨ (∃ L : ℕ, b = -(L : ℂ))) (x y : ℂ) :
    (c₂ * (c₂ - 1)) * discreteAppellF4₁ a b c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      bivDiscreteEulerShiftOp 0 1 k₁ k₂ (c₂ - 1) (bivDiscreteEulerShiftOp 0 1 k₁ k₂ c₂
        (fun u v ↦ discreteAppellF4₁ a b c₁ (c₂ + 1) u v k₁ k₂ x y)) t₁ t₂ = 0 :=
  f41_disc_LR_term (f41_ht0 (hterm.imp_left fun ⟨h1, h⟩ ↦ ⟨h1, hk₂, h⟩) (by simp) (by simp)
    (by simp) (by simp)) (discreteAppellF4₁Series_disc_c₂_sub_add a b c₁ t₁ t₂ hk₂ hc₂)

end F4OneDiscAnalytic

/-! ### 4. Non-Vacuity Evaluation Witnesses -/

/-- Non-vacuity witness showing the hypotheses of the analytic difference recursion relations for
`discreteAppellF4₁` are jointly inhabited inside Horn's domain with nontrivial non-zero evaluations
at `(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (2, 3, 2, 3, 1, 1, 1, 1, 1 / 9, 1 / 9)`. -/
theorem discreteAppellF4₁_disc_witness :
    (2 * ((2 : ℂ) - 1)) * discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) -
      bivDiscreteEulerShiftOp 1 1 1 1 2 (bivDiscreteEulerShiftOp 1 1 1 1 (2 - 1)
        (fun u v ↦ discreteAppellF4₁ (2 - 1) 3 2 3 u v 1 1 (1 / 9) (1 / 9))) 1 1 = 0 ∧
      discreteAppellF4₁ (2 + 1) 3 2 3 1 1 1 1 (1 / 9) (1 / 9) ≠ 0 := by
  have heq := discreteAppellF4₁_disc_a_add_sub 2 3 2 3 (1 : ℂ) 1 (k₁ := 1) (k₂ := 1)
    one_ne_zero one_ne_zero (Or.inl ⟨1, 1, by norm_num, by norm_num⟩) (1 / 9) (1 / 9)
  refine ⟨heq, ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_t_natCast (T₁ := 1) (T₂ := 1) (k₁ := 1) (k₂ := 1) (2 + 1) 3 2 3
    one_ne_zero one_ne_zero (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

/-- Non-vacuity witness showing the `a ∈ -ℕ` polynomial regime of `discreteAppellF4₁_disc_*` is
inhabited for non-integer `(t₁, t₂) = (1 / 2, 1 / 3)` outside Horn's domain at
`(a, b, c₁, c₂, t₁, t₂, k₁, k₂, x, y) = (-2, 3, 2, 3, 1 / 2, 1 / 3, 1, 1, 1, 1)`. -/
theorem discreteAppellF4₁_disc_neg_nat_witness :
    ((-2 : ℂ) * ((-2 : ℂ) - 1)) * discreteAppellF4₁ (-2 + 1) 3 2 3 (1 / 2) (1 / 3) 1 1 1 1 -
      bivDiscreteEulerShiftOp 1 1 1 1 (-2) (bivDiscreteEulerShiftOp 1 1 1 1 (-2 - 1)
        (fun u v ↦ discreteAppellF4₁ (-2 - 1) 3 2 3 u v 1 1 1 1)) (1 / 2) (1 / 3) = 0 ∧
      discreteAppellF4₁ (-2 + 1) 3 2 3 (1 / 2) (1 / 3) 1 1 1 1 ≠ 0 := by
  have ha : (-2 : ℂ) = -((2 : ℕ) : ℂ) := by norm_num
  refine ⟨discreteAppellF4₁_disc_a_add_sub (-2) 3 2 3 (1 / 2) (1 / 3) one_ne_zero one_ne_zero
    (Or.inr (Or.inl ⟨2, by decide, ha⟩)) 1 1, ?_⟩
  rw [discreteAppellF4₁_eq_sum_of_a_neg_natCast (L := 1) 3 2 3 (1 / 2) (1 / 3) (by norm_num)]
  simp only [Nat.reduceAdd, sum_range_succ, sum_range_zero, zero_add, one_pow, mul_one,
    discreteAppellF4₁Coeff_def, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one,
    Polynomial.eval_X, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
  norm_num [ascPochhammer_succ_right]

end Papers.arxiv_2402_18931
