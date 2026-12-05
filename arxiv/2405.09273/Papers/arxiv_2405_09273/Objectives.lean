module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, João Vitor Pamplona,
   "Fair Generalized Linear Mixed Models", arXiv:2405.09273 (v1),
   https://arxiv.org/abs/2405.09273. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import PaperLib.Statistics.LinearModel.LinearEqualityKKT
public import Papers.arxiv_2405_09273.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair Logistic Regression and Penalized Fair GLMM Objectives

Objective functionals, covariance-based fairness constraints, convexity, exact gradients,
and constraint-tightening monotonicity for Fair Logistic Regression and the penalized Fair
Generalized Linear Mixed Model objective in Jan Pablo Burgard and João Vitor Pamplona,
*Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`).

## Main declarations

1. **Fair Logistic Regression**:
   - `Papers.arxiv_2405_09273.fairLogitObj`,
     `Papers.arxiv_2405_09273.fairLogitCovariance`,
     `Papers.arxiv_2405_09273.fairLogitConstraintVec`,
     `Papers.arxiv_2405_09273.fairLogitCovariance_eq_inner`,
     `Papers.arxiv_2405_09273.fairLogitFeasibleSet`.
   - `Papers.arxiv_2405_09273.zero_mem_fairLogitFeasibleSet`,
     `Papers.arxiv_2405_09273.convex_fairLogitFeasibleSet`,
     `Papers.arxiv_2405_09273.isClosed_fairLogitFeasibleSet`,
     `Papers.arxiv_2405_09273.fairLogitFeasibleSet_zero_eq_linearEqFeasibleSet`,
     `Papers.arxiv_2405_09273.convexOn_univ_fairLogitObj`,
     `Papers.arxiv_2405_09273.hasGradientAt_fairLogitObj`,
     `Papers.arxiv_2405_09273.fairLogitOptimalValue_antitone`.
2. **Penalized Fair GLMM objective**:
   - `Papers.arxiv_2405_09273.penalizedFairGLMMObj`,
     `Papers.arxiv_2405_09273.inner_fairnessPenaltyVec_packCombinedParam_eq_sum_centered`,
     `Papers.arxiv_2405_09273.convexOn_univ_penalizedFairGLMMObj`.

## Source correspondence

Anchored to `arXiv:2405.09273v1`:
- `chapter1.tex` (Section 2.3, `\label{ret2222}`–`\label{ret22222}`): `fairLogitObj`,
  `fairLogitCovariance`, `fairLogitConstraintVec`, `fairLogitFeasibleSet`,
  `convexOn_univ_fairLogitObj`, `hasGradientAt_fairLogitObj`, `fairLogitOptimalValue_antitone`.
- `chapter1.tex` (Section 2.4): `penalizedFairGLMMObj`,
  `inner_fairnessPenaltyVec_packCombinedParam_eq_sum_centered`,
  `convexOn_univ_penalizedFairGLMMObj`.

## Formalization Notes

- Empirical covariances are totalized cleanly via real division by `0` (`0 / 0 = 0`) when
  `N = 0` or `S.totalSize = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2405_09273

open PaperLib Optimization

/-- Canonical Bernoulli negative log-likelihood `\log(1 + e^\eta) - y \eta`. -/
noncomputable def bernoulliNLL (y η : ℝ) : ℝ :=
  Real.log (1 + Real.exp η) - y * η

/-- Nonnegativity of `bernoulliNLL y η` for responses `y ∈ [0, 1]`. -/
theorem bernoulliNLL_nonneg {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) :
    0 ≤ bernoulliNLL y η := by
  unfold bernoulliNLL
  by_cases hη : 0 ≤ η
  · have h1 : y * η ≤ η := by nlinarith [hy.2]
    have h2 : η ≤ Real.log (1 + Real.exp η) := by
      calc η = Real.log (Real.exp η) := (Real.log_exp η).symm
        _ ≤ Real.log (1 + Real.exp η) := Real.log_le_log (Real.exp_pos η) (by linarith)
    linarith
  · have hη' : η ≤ 0 := le_of_not_ge hη
    have h1 : y * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.1 hη'
    have h2 : 0 ≤ Real.log (1 + Real.exp η) :=
      Real.log_nonneg (by linarith [Real.exp_pos η])
    linarith

/-- Derivative of `bernoulliNLL y` at `η`: `Real.sigmoid η - y`. -/
theorem hasDerivAt_bernoulliNLL (y η : ℝ) :
    HasDerivAt (bernoulliNLL y) (Real.sigmoid η - y) η := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp η) η :=
    (Real.hasDerivAt_exp η).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp t))
      (Real.exp η / (1 + Real.exp η)) η :=
    h1.log (by positivity)
  have h3 : HasDerivAt (fun t : ℝ ↦ y * t) y η := by
    simpa using (hasDerivAt_id η).const_mul y
  have hsig : Real.exp η / (1 + Real.exp η) = Real.sigmoid η := by
    rw [Real.sigmoid_def, Real.exp_neg]
    field_simp
    ring
  rw [← hsig]
  exact h2.fun_sub h3

/-- Global convexity of `bernoulliNLL y` on `ℝ`. -/
theorem convexOn_univ_bernoulliNLL (y : ℝ) : ConvexOn ℝ Set.univ (bernoulliNLL y) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun η ↦ Real.sigmoid η - y)
    (f'' := fun η ↦ Real.sigmoid η * (1 - Real.sigmoid η))
    convex_univ
    (fun η _ ↦ (hasDerivAt_bernoulliNLL y η).continuousAt.continuousWithinAt)
    (fun η _ ↦ (hasDerivAt_bernoulliNLL y η).hasDerivWithinAt)
    (fun η _ ↦ ((Real.hasDerivAt_sigmoid η).sub_const y).hasDerivWithinAt)
    (fun η _ ↦ mul_nonneg (Real.sigmoid_nonneg η) (sub_nonneg.mpr (Real.sigmoid_le_one η)))

/-- Global convexity of `θ ↦ bernoulliNLL y (L θ + c)` for any linear map `L`. -/
theorem convexOn_univ_bernoulliNLL_comp_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (y : ℝ) (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ bernoulliNLL y (L θ + c)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hlin : L (a • u + b • v) + c = a * (L u + c) + b * (L v + c) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination c * hab.symm
  simpa only [hlin, smul_eq_mul] using
    (convexOn_univ_bernoulliNLL y).2 (Set.mem_univ (L u + c)) (Set.mem_univ (L v + c)) ha hb hab

/-- Global convexity of `θ ↦ bernoulliNLL y (inner ℝ a θ)` on a real inner product space. -/
theorem convexOn_univ_bernoulliNLL_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y : ℝ) (a : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ bernoulliNLL y (inner ℝ a θ)) := by
  simpa using convexOn_univ_bernoulliNLL_comp_affine y (innerSL ℝ a).toLinearMap 0

private lemma piLp_sum_apply {ι κ : Type*} [Fintype κ] (f : κ → EuclideanSpace ℝ ι) (r : ι) :
    (∑ k : κ, f k) r = ∑ k : κ, f k r := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

private lemma convexOn_univ_sum_finset {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) (convex_univ (E := E))
  | insert i t hi ih =>
    have heq :
        (fun x : E ↦ ∑ j ∈ insert i t, f j x) =
          (fun x : E ↦ f i x) + (fun x : E ↦ ∑ j ∈ t, f j x) := by
      ext x
      simp [Finset.sum_insert hi]
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma convexOn_univ_sq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ (inner ℝ a θ) ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hlin : inner ℝ a (t₁ • u + t₂ • v) = t₁ * inner ℝ a u + t₂ * inner ℝ a v := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  change (inner ℝ a (t₁ • u + t₂ • v)) ^ 2 ≤ t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2
  rw [hlin]
  have hdiff :
      t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2 -
          (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2 =
        t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by
    calc
      t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2 -
          (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2
        = (t₁ + t₂) * (t₁ * (inner ℝ a u) ^ 2 + t₂ * (inner ℝ a v) ^ 2) -
            (t₁ * inner ℝ a u + t₂ * inner ℝ a v) ^ 2 := by rw [hsum, one_mul]
      _ = t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by ring
  have hnn : 0 ≤ t₁ * t₂ * (inner ℝ a u - inner ℝ a v) ^ 2 := by positivity
  linarith

/-! ### 1. Fair Logistic Regression -/

section FairLogisticRegression

/-- Logistic regression negative log-likelihood objective
`∑_{\ell=1}^N \ell_{\mathrm{Bern}}(y_\ell, \langle x^\ell, \beta \rangle)` on a flat sample `D`. -/
noncomputable def fairLogitObj {N p : ℕ} (D : FlatSample N p) (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ l : Fin N, bernoulliNLL (D.response l) (inner ℝ (D.covariates l) β)

/-- Definitional expansion of `fairLogitObj`. -/
theorem fairLogitObj_def {N p : ℕ} (D : FlatSample N p) :
    fairLogitObj D =
      fun β ↦ ∑ l : Fin N, bernoulliNLL (D.response l) (inner ℝ (D.covariates l) β) := rfl

@[simp, grind =]
theorem fairLogitObj_apply {N p : ℕ} (D : FlatSample N p) (β : EuclideanSpace ℝ (Fin p)) :
    fairLogitObj D β = ∑ l : Fin N, bernoulliNLL (D.response l) (inner ℝ (D.covariates l) β) := rfl

/-- Empirical covariance `(1 / N) ∑_{\ell=1}^N (s_\ell - \bar{s}) \langle x^\ell, \beta \rangle`
between the sensitive attribute and the linear predictor in Fair Logistic Regression. -/
noncomputable def fairLogitCovariance {N p : ℕ} (D : FlatSample N p)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (∑ l : Fin N, D.centeredSensitive l * inner ℝ (D.covariates l) β) / (N : ℝ)

/-- Definitional expansion of `fairLogitCovariance`. -/
theorem fairLogitCovariance_def {N p : ℕ} (D : FlatSample N p) :
    fairLogitCovariance D =
      fun β ↦ (∑ l : Fin N, D.centeredSensitive l * inner ℝ (D.covariates l) β) / (N : ℝ) := rfl

@[simp, grind =]
theorem fairLogitCovariance_apply {N p : ℕ} (D : FlatSample N p)
    (β : EuclideanSpace ℝ (Fin p)) :
    fairLogitCovariance D β =
      (∑ l : Fin N, D.centeredSensitive l * inner ℝ (D.covariates l) β) / (N : ℝ) := rfl

/-- Riesz representation vector `(1 / N) ∑_{\ell=1}^N (s_\ell - \bar{s}) x^\ell` in
`EuclideanSpace ℝ (Fin p)` for `fairLogitCovariance D`. -/
noncomputable def fairLogitConstraintVec {N p : ℕ} (D : FlatSample N p) :
    EuclideanSpace ℝ (Fin p) :=
  (1 / (N : ℝ)) • ∑ l : Fin N, D.centeredSensitive l • D.covariates l

/-- Definitional expansion of `fairLogitConstraintVec`. -/
theorem fairLogitConstraintVec_def {N p : ℕ} (D : FlatSample N p) :
    fairLogitConstraintVec D =
      (1 / (N : ℝ)) • ∑ l : Fin N, D.centeredSensitive l • D.covariates l := rfl

@[simp, grind =]
theorem fairLogitConstraintVec_apply {N p : ℕ} (D : FlatSample N p) (r : Fin p) :
    fairLogitConstraintVec D r =
      (1 / (N : ℝ)) * ∑ l : Fin N, D.centeredSensitive l * D.covariates l r := by
  rw [fairLogitConstraintVec_def, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply]
  congr 1

/-- `fairLogitCovariance D β` equals the Euclidean inner product
`inner ℝ (fairLogitConstraintVec D) β`. -/
theorem fairLogitCovariance_eq_inner {N p : ℕ} (D : FlatSample N p)
    (β : EuclideanSpace ℝ (Fin p)) :
    fairLogitCovariance D β = inner ℝ (fairLogitConstraintVec D) β := by
  rw [fairLogitCovariance_apply, fairLogitConstraintVec_def, real_inner_smul_left, sum_inner]
  have hsum :
      (∑ l : Fin N, inner ℝ (D.centeredSensitive l • D.covariates l) β) =
        ∑ l : Fin N, D.centeredSensitive l * inner ℝ (D.covariates l) β := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left]
  rw [hsum, one_div_mul_eq_div]

/-- Feasible parameter set `{β | |fairLogitCovariance D β| ≤ c}` for Fair Logistic Regression
with threshold `c`. -/
def fairLogitFeasibleSet {N p : ℕ} (D : FlatSample N p) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {β | |fairLogitCovariance D β| ≤ c}

/-- Definitional expansion of `fairLogitFeasibleSet`. -/
theorem fairLogitFeasibleSet_def {N p : ℕ} (D : FlatSample N p) (c : ℝ) :
    fairLogitFeasibleSet D c = {β | |fairLogitCovariance D β| ≤ c} := rfl

@[simp, grind =]
theorem mem_fairLogitFeasibleSet_iff {N p : ℕ} {D : FlatSample N p} {c : ℝ}
    {β : EuclideanSpace ℝ (Fin p)} :
    β ∈ fairLogitFeasibleSet D c ↔ |fairLogitCovariance D β| ≤ c := Iff.rfl

/-- For any nonnegative threshold `c`, `0` is feasible for Fair Logistic Regression. -/
theorem zero_mem_fairLogitFeasibleSet {N p : ℕ} (D : FlatSample N p) {c : ℝ} (hc : 0 ≤ c) :
    (0 : EuclideanSpace ℝ (Fin p)) ∈ fairLogitFeasibleSet D c := by
  rw [mem_fairLogitFeasibleSet_iff, fairLogitCovariance_eq_inner, inner_zero_right, abs_zero]
  exact hc

/-- `fairLogitFeasibleSet D c` is convex for every threshold `c : ℝ`. -/
theorem convex_fairLogitFeasibleSet {N p : ℕ} (D : FlatSample N p) (c : ℝ) :
    Convex ℝ (fairLogitFeasibleSet D c) := by
  intro u hu v hv a b ha hb hab
  rw [mem_fairLogitFeasibleSet_iff, fairLogitCovariance_eq_inner] at hu hv ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc
    |a * inner ℝ (fairLogitConstraintVec D) u + b * inner ℝ (fairLogitConstraintVec D) v|
      ≤ |a * inner ℝ (fairLogitConstraintVec D) u| +
          |b * inner ℝ (fairLogitConstraintVec D) v| := abs_add_le _ _
    _ = a * |inner ℝ (fairLogitConstraintVec D) u| +
          b * |inner ℝ (fairLogitConstraintVec D) v| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * c + b * c := by gcongr
    _ = c := by linear_combination c * hab

/-- `fairLogitFeasibleSet D c` is closed in `EuclideanSpace ℝ (Fin p)`. -/
theorem isClosed_fairLogitFeasibleSet {N p : ℕ} (D : FlatSample N p) (c : ℝ) :
    IsClosed (fairLogitFeasibleSet D c) := by
  have heq :
      fairLogitFeasibleSet D c =
        {β : EuclideanSpace ℝ (Fin p) | |inner ℝ (fairLogitConstraintVec D) β| ≤ c} := by
    ext β
    rw [mem_fairLogitFeasibleSet_iff, fairLogitCovariance_eq_inner]
    rfl
  rw [heq]
  exact isClosed_le (continuous_abs.comp (innerSL ℝ (fairLogitConstraintVec D)).continuous)
    continuous_const

/-- At `c = 0`, `fairLogitFeasibleSet D 0` coincides with the linear-equality hyperplane
`linearEqFeasibleSet (fun _ : Unit ↦ fairLogitConstraintVec D) (fun _ : Unit ↦ 0)`. -/
theorem fairLogitFeasibleSet_zero_eq_linearEqFeasibleSet {N p : ℕ} (D : FlatSample N p) :
    fairLogitFeasibleSet D 0 =
      linearEqFeasibleSet (fun _ : Unit ↦ fairLogitConstraintVec D) (fun _ : Unit ↦ 0) := by
  ext β
  rw [mem_fairLogitFeasibleSet_iff, fairLogitCovariance_eq_inner, mem_linearEqFeasibleSet_iff]
  simp

/-- `fairLogitObj D` is globally convex on `EuclideanSpace ℝ (Fin p)`. -/
theorem convexOn_univ_fairLogitObj {N p : ℕ} (D : FlatSample N p) :
    ConvexOn ℝ Set.univ (fairLogitObj D) := by
  rw [fairLogitObj_def]
  exact convexOn_univ_sum_finset Finset.univ _ fun l _ ↦
    convexOn_univ_bernoulliNLL_inner (D.response l) (D.covariates l)

/-- Exact Euclidean gradient of `fairLogitObj D` at `β`:
`∇ fairLogitObj D β = ∑_{\ell=1}^N (Real.sigmoid ⟪x^\ell, β⟫ - y_\ell) x^\ell`. -/
theorem hasGradientAt_fairLogitObj {N p : ℕ} (D : FlatSample N p)
    (β : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fairLogitObj D)
      (∑ l : Fin N, (Real.sigmoid (inner ℝ (D.covariates l) β) - D.response l) • D.covariates l)
      β := by
  rw [fairLogitObj_def, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin N)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin p) ↦
          bernoulliNLL (D.response l) (inner ℝ (D.covariates l) w))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)))
          ((Real.sigmoid (inner ℝ (D.covariates l) β) - D.response l) •
            D.covariates l)) β := by
    intro l _
    have hd := (hasDerivAt_bernoulliNLL (D.response l)
      (inner ℝ (D.covariates l) β)).comp_hasFDerivAt β (innerSL ℝ (D.covariates l)).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext v
    simp
  simpa only [map_sum] using HasFDerivAt.fun_sum hterm

/-- Constraint-tightening monotonicity for Fair Logistic Regression: for `0 ≤ c₁ ≤ c₂` and
responses `D.response l ∈ [0, 1]`, tightening the fairness bound `c` cannot decrease the
minimum training objective. -/
theorem fairLogitOptimalValue_antitone {N p : ℕ} (D : FlatSample N p)
    (hy : ∀ l : Fin N, D.response l ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) :
    sInf (fairLogitObj D '' fairLogitFeasibleSet D c₂) ≤
      sInf (fairLogitObj D '' fairLogitFeasibleSet D c₁) := by
  have hset : ∀ c : ℝ, fairLogitFeasibleSet D c =
      {β : EuclideanSpace ℝ (Fin p) | |inner ℝ (fairLogitConstraintVec D) β| ≤ c} := by
    intro c
    ext β
    rw [mem_fairLogitFeasibleSet_iff, fairLogitCovariance_eq_inner]
    rfl
  rw [hset c₂, hset c₁]
  refine symmBoxOptimalValue_antitone (fairLogitObj D) (fairLogitConstraintVec D) hc₁ hc ?_
  refine ⟨0, ?_⟩
  rintro _ ⟨β, _, rfl⟩
  rw [fairLogitObj_apply]
  exact Finset.sum_nonneg fun l _ ↦ bernoulliNLL_nonneg (hy l) _

end FairLogisticRegression

/-! ### 2. Penalized Fair GLMM Objective -/

section PenalizedFairGLMM

/-- Penalized Fair GLMM objective function:
`∑_{i,j} \ell_{\mathrm{Bern}}(y_{ij}, \beta_0 + \langle x^{ij}, \beta \rangle + b_i) +
\lambda ∑_i b_i^2 + (\rho / N) \langle a, \delta \rangle^2`. -/
noncomputable def penalizedFairGLMMObj {n p : ℕ} (S : StratifiedSample n p) (lam ρ : ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
      bernoulliNLL (S.response i j) (β₀ + inner ℝ (S.fixedCovariates i j) β + b i)) +
    lam * ∑ i : Fin n, (b i) ^ 2 +
    (ρ / (S.totalSize : ℝ)) * (inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b)) ^ 2

/-- Definitional expansion of `penalizedFairGLMMObj`. -/
theorem penalizedFairGLMMObj_def {n p : ℕ} (S : StratifiedSample n p) (lam ρ : ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    penalizedFairGLMMObj S lam ρ β₀ β b =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          bernoulliNLL (S.response i j) (β₀ + inner ℝ (S.fixedCovariates i j) β + b i)) +
        lam * ∑ i : Fin n, (b i) ^ 2 +
        (ρ / (S.totalSize : ℝ)) *
          (inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b)) ^ 2 := rfl

@[simp, grind =]
theorem penalizedFairGLMMObj_apply {n p : ℕ} (S : StratifiedSample n p) (lam ρ : ℝ)
    (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    penalizedFairGLMMObj S lam ρ β₀ β b =
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          bernoulliNLL (S.response i j) (β₀ + inner ℝ (S.fixedCovariates i j) β + b i)) +
        lam * ∑ i : Fin n, (b i) ^ 2 +
        (ρ / (S.totalSize : ℝ)) *
          (inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b)) ^ 2 := rfl

/-- When `0 < S.totalSize`, `⟪fairnessPenaltyVec S, packCombinedParam β₀ β b⟫` equals
`∑_{i,j} (s_{ij} - \bar{s}) (\langle x^{ij}, \beta \rangle + b_i)` (independent of `β₀`). -/
theorem inner_fairnessPenaltyVec_packCombinedParam_eq_sum_centered {n p : ℕ}
    (S : StratifiedSample n p) (hN : 0 < S.totalSize) (β₀ : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fairnessPenaltyVec S) (packCombinedParam β₀ β b) =
      ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
        S.centeredSensitive i j * (inner ℝ (S.fixedCovariates i j) β + b i) := by
  rw [inner_fairnessPenaltyVec_packCombinedParam]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          S.centeredSensitive i j * (β₀ + inner ℝ (S.fixedCovariates i j) β + b i)) =
        (∑ i : Fin n, ∑ j : Fin (S.clusterSize i), S.centeredSensitive i j) * β₀ +
          ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
            S.centeredSensitive i j * (inner ℝ (S.fixedCovariates i j) β + b i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, S.sum_centeredSensitive_eq_zero hN, zero_mul, zero_add]

/-- Global convexity of the penalized Fair GLMM objective in
`δ ∈ EuclideanSpace ℝ (Fin (1 + p + n))` whenever `0 ≤ lam` and `0 ≤ ρ`. -/
theorem convexOn_univ_penalizedFairGLMMObj {n p : ℕ} (S : StratifiedSample n p)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ
      (fun δ : EuclideanSpace ℝ (Fin (1 + p + n)) ↦
        penalizedFairGLMMObj S lam ρ
          (δ (Fin.castAdd n (Fin.castAdd p 0)))
          (WithLp.toLp 2 fun r : Fin p ↦ δ (Fin.castAdd n (Fin.natAdd 1 r)))
          (WithLp.toLp 2 fun i : Fin n ↦ δ (Fin.natAdd (1 + p) i))) := by
  have hpack : ∀ δ : EuclideanSpace ℝ (Fin (1 + p + n)),
      packCombinedParam
        (δ (Fin.castAdd n (Fin.castAdd p 0)))
        (WithLp.toLp 2 fun r : Fin p ↦ δ (Fin.castAdd n (Fin.natAdd 1 r)))
        (WithLp.toLp 2 fun i : Fin n ↦ δ (Fin.natAdd (1 + p) i)) = δ := by
    intro δ
    ext k
    rw [packCombinedParam_apply]
    split_ifs with h0 h1
    · exact congrArg δ (Fin.ext h0.symm)
    · rw [PiLp.toLp_apply]
      exact congrArg δ (Fin.ext (by simp; omega))
    · rw [PiLp.toLp_apply]
      exact congrArg δ (Fin.ext (by simp; omega))
  let obsVec : ∀ i : Fin n, Fin (S.clusterSize i) → EuclideanSpace ℝ (Fin (1 + p + n)) :=
    fun i j ↦ WithLp.toLp 2 fun k ↦ S.fullDesignMatrix ⟨i, j⟩ k
  let reVec : Fin n → EuclideanSpace ℝ (Fin (1 + p + n)) :=
    fun i ↦ WithLp.toLp 2 (Pi.single (Fin.natAdd (1 + p) i) (1 : ℝ))
  have heq :
      (fun δ : EuclideanSpace ℝ (Fin (1 + p + n)) ↦
        penalizedFairGLMMObj S lam ρ
          (δ (Fin.castAdd n (Fin.castAdd p 0)))
          (WithLp.toLp 2 fun r : Fin p ↦ δ (Fin.castAdd n (Fin.natAdd 1 r)))
          (WithLp.toLp 2 fun i : Fin n ↦ δ (Fin.natAdd (1 + p) i))) =
        fun δ ↦
          ((∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
              bernoulliNLL (S.response i j) (inner ℝ (obsVec i j) δ)) +
            lam * ∑ i : Fin n, (inner ℝ (reVec i) δ) ^ 2) +
            (ρ / (S.totalSize : ℝ)) * (inner ℝ (fairnessPenaltyVec S) δ) ^ 2 := by
    ext δ
    rw [penalizedFairGLMMObj_apply, hpack δ]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hmul := fullDesignMatrix_mulVec S
        (δ (Fin.castAdd n (Fin.castAdd p 0)))
        (WithLp.toLp 2 fun r : Fin p ↦ δ (Fin.castAdd n (Fin.natAdd 1 r)))
        (WithLp.toLp 2 fun i : Fin n ↦ δ (Fin.natAdd (1 + p) i)) ⟨i, j⟩
      rw [hpack δ] at hmul
      rw [← hmul, Matrix.mulVec, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [obsVec, RCLike.inner_apply, mul_comm]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [PiLp.inner_apply, Finset.sum_eq_single (Fin.natAdd (1 + p) i)]
      · simp [reVec, RCLike.inner_apply]
      · intro k _ hk
        simp [reVec, Pi.single_eq_of_ne hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  have hc1 :
      ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin (1 + p + n)) ↦
        ∑ i : Fin n, ∑ j : Fin (S.clusterSize i),
          bernoulliNLL (S.response i j) (inner ℝ (obsVec i j) δ)) := by
    refine convexOn_univ_sum_finset Finset.univ _ fun i _ ↦ ?_
    exact convexOn_univ_sum_finset Finset.univ _ fun j _ ↦
      convexOn_univ_bernoulliNLL_inner (S.response i j) (obsVec i j)
  have hc2 :
      ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin (1 + p + n)) ↦
        lam * ∑ i : Fin n, (inner ℝ (reVec i) δ) ^ 2) :=
    (convexOn_univ_sum_finset Finset.univ _ fun i _ ↦ convexOn_univ_sq_inner (reVec i)).smul hlam
  have hc3 :
      ConvexOn ℝ Set.univ (fun δ : EuclideanSpace ℝ (Fin (1 + p + n)) ↦
        (ρ / (S.totalSize : ℝ)) * (inner ℝ (fairnessPenaltyVec S) δ) ^ 2) :=
    (convexOn_univ_sq_inner (fairnessPenaltyVec S)).smul (by positivity)
  exact (hc1.add hc2).add hc3

end PenalizedFairGLMM

end Papers.arxiv_2405_09273
