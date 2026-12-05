module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs
public import Papers.arxiv_2409_13300.RegInference

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import Papers.arxiv_2409_13300.RegAsymptotics
import Papers.arxiv_2409_13300.RegLeverage
import Papers.arxiv_2409_13300.RemInference
import Papers.arxiv_2409_13300.RemMoments
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Regression-Adjusted Variance Consistency and Proposition 1 (Section 6)

Formalizes Proposition 1 and the regression-adjusted variance
consistency bounds of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean axioms
for all HC weights `m : ℕ` (`m = 0` EHW, `1` HC2, `2` HC3) under both ReM and CRE:
* Limiting scaled variance bound `cond3LimPopVarAReg` and the inequality
  `cond3LimPopResVarA ≤ cond3LimPopVarAReg`.
* Proposition 1 (`tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot`,
  `tendsto_remMeasure_card_mul_regVarEst_adjPot`, `rem_regVarEst_asymptotic_conservative`,
  `cre_regVarEst_asymptotic_conservative`).
* First-stage `W` variance stochastic boundedness (`tendsto_*_card_mul_regVarEst_wReal_bound`) and
  plug-in variance convergence (`tendsto_*_card_mul_regVarEst_hat`).

Theorem 8, Section 6.2 FAR confidence sets, and Theorem 9 continue in
`Papers.arxiv_2409_13300.RegTwoStage`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Limiting Regression-Adjusted Variance Bound and Proposition 1 -/

section Proposition1

/-- Limiting scaled regression-adjusted variance bound `lim_{n → ∞} n V_A^†` extracted from
`Condition3`. -/
def cond3LimPopVarAReg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : ℝ :=
  (hc3.var_A₁_limit.choose -
      hc3.cov_A₁X_limit.choose ⬝ᵥ
        (hc3.cov_X_limit.choose⁻¹ *ᵥ hc3.cov_A₁X_limit.choose)) /
    hc3.prop_limit.choose +
  (hc3.var_A₀_limit.choose -
      hc3.cov_A₀X_limit.choose ⬝ᵥ
        (hc3.cov_X_limit.choose⁻¹ *ᵥ hc3.cov_A₀X_limit.choose)) /
    (1 - hc3.prop_limit.choose)

lemma cond3LimPopVarAReg_def {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) :
    cond3LimPopVarAReg hc3 =
      (hc3.var_A₁_limit.choose -
          hc3.cov_A₁X_limit.choose ⬝ᵥ
            (hc3.cov_X_limit.choose⁻¹ *ᵥ hc3.cov_A₁X_limit.choose)) /
        hc3.prop_limit.choose +
      (hc3.var_A₀_limit.choose -
          hc3.cov_A₀X_limit.choose ⬝ᵥ
            (hc3.cov_X_limit.choose⁻¹ *ᵥ hc3.cov_A₀X_limit.choose)) /
        (1 - hc3.prop_limit.choose) := by rfl

private lemma sub_quadForm_nonneg_of_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (q : ∀ n, ι n → ℝ) {s : ℝ} (hs : Tendsto (fun n ↦ fpVar (q n)) atTop (𝓝 s))
    {sx : Fin K → ℝ} (hsx : Tendsto (fun n ↦ fpCovQX (q n) (x n)) atTop (𝓝 sx)) :
    0 ≤ s - sx ⬝ᵥ (Sxx⁻¹ *ᵥ sx) := by
  have hSxx_inv : Tendsto (fun n ↦ (covMatrixX (x n))⁻¹) atTop (𝓝 Sxx⁻¹) :=
    (continuousAt_matrix_inv Sxx (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx_pd.det_pos.ne')).tendsto.comp
      hSxx_lim
  have hquad : Tendsto (fun n ↦ fpVarProj (q n) (x n)) atTop (𝓝 (sx ⬝ᵥ (Sxx⁻¹ *ᵥ sx))) := by
    simp only [fpVarProj_def, dotProduct, Matrix.mulVec]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    refine ((continuous_apply k).continuousAt.tendsto.comp hsx).mul ?_
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    exact (((continuous_apply j).comp (continuous_apply k) :
        Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ M k j).continuousAt.tendsto.comp
      hSxx_inv).mul ((continuous_apply j).continuousAt.tendsto.comp hsx)
  exact ge_of_tendsto (hs.sub hquad)
    (.of_forall fun n ↦ sub_nonneg.mpr (fpVarProj_le_fpVar (q n) (x n)))

/-- Nonnegativity of `cond3LimPopVarAReg hc3`. -/
theorem cond3LimPopVarAReg_nonneg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ}
    {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) : 0 ≤ cond3LimPopVarAReg hc3 := by
  set p₁ := hc3.prop_limit.choose
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := hc3.prop_limit.choose_spec.1
  set Sxx := hc3.cov_X_limit.choose
  have hSxx_pd : Sxx.PosDef := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx) :=
    hc3.cov_X_limit.choose_spec.2
  have h1 := sub_quadForm_nonneg_of_tendsto hSxx_pd hSxx_lim _
    hc3.var_A₁_limit.choose_spec hc3.cov_A₁X_limit.choose_spec
  have h0 := sub_quadForm_nonneg_of_tendsto hSxx_pd hSxx_lim _
    hc3.var_A₀_limit.choose_spec hc3.cov_A₀X_limit.choose_spec
  rw [cond3LimPopVarAReg_def]
  exact add_nonneg (div_nonneg h1 hp₁.1.le) (div_nonneg h0 (sub_pos.mpr hp₁.2).le)

/-- Ordering `cond3LimPopResVarA hc3 ≤ cond3LimPopVarAReg hc3` between the limiting residual
variance `lim n 𝕍_A (1 - ℝ_A^2)` and the regression-adjusted variance estimator limit. -/
theorem cond3LimPopResVarA_le_cond3LimPopVarAReg {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) :
    cond3LimPopResVarA hc3 ≤ cond3LimPopVarAReg hc3 := by
  set p₁ := hc3.prop_limit.choose
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := hc3.prop_limit.choose_spec.1
  set Sxx := hc3.cov_X_limit.choose
  have hSxx_pd : Sxx.PosDef := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx) :=
    hc3.cov_X_limit.choose_spec.2
  let τ : ℕ → ℝ := fun n ↦ complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  have hsx_sub : Tendsto (fun n ↦ fpCovQX (fun i ↦
      adjPot (Y₁ n) (W₁ n) (τ n) i - adjPot (Y₀ n) (W₀ n) (τ n) i) (x n))
      atTop (𝓝 (hc3.cov_A₁X_limit.choose - hc3.cov_A₀X_limit.choose)) := by
    have heq : ∀ n, fpCovQX (fun i ↦
        adjPot (Y₁ n) (W₁ n) (τ n) i - adjPot (Y₀ n) (W₀ n) (τ n) i) (x n) =
        fpCovQX (adjPot (Y₁ n) (W₁ n) (τ n)) (x n) -
          fpCovQX (adjPot (Y₀ n) (W₀ n) (τ n)) (x n) := fun n ↦ by
      ext k; simp only [fpCovQX_apply, Pi.sub_apply, fpCov_def, fpMean_sub]
      rw [← sub_div, ← sum_sub_distrib]
      exact congrArg (· / ((Fintype.card (ι n) : ℝ) - 1))
        (sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [heq]
    exact hc3.cov_A₁X_limit.choose_spec.sub hc3.cov_A₀X_limit.choose_spec
  have hsd_nn := sub_quadForm_nonneg_of_tendsto hSxx_pd hSxx_lim _
    hc3.var_Adiff_limit.choose_spec hsx_sub
  have halt := limPopVarAx_eq_alt hp₁ hSxx_pd hc3.cov_A₁X_limit.choose hc3.cov_A₀X_limit.choose
  rw [cond3LimPopResVarA_def, limPopVarA_def, halt, cond3LimPopVarAReg_def]
  simp only [p₁, Sxx, div_eq_inv_mul, mul_sub] at hsd_nn ⊢
  linarith

private lemma armCovariateCov_eq_armCovX_regp {ι : Type*} [Fintype ι] {K : ℕ}
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovariateCov Z x z = armCovX Z x z := by
  ext a b; rw [armCovariateCov_apply, armCovX_apply, armCov_def, olsArmSet_def, ← armSet_def]
  simp_rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]

private lemma armCrossCov_obsValue_eq_regp {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (q₁ q₀ : ι → ℝ) (z : Bool) :
    armCrossCov Z x (obsValue Z q₁ q₀) z = armCovQX Z (if z then q₁ else q₀) x z := by
  ext k; rw [armCrossCov_apply, armCovQX_apply, armCov_def, armMeanX_apply]
  have hm : olsArmMean Z (obsValue Z q₁ q₀) z = armMean Z (if z then q₁ else q₀) z := by
    rw [olsArmMean_apply, olsArmSet_def, ← armSet_def, armMean_def]; congr 1
    exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]
  rw [hm, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]; congr 1
  exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]

private lemma armOutcomeVar_obsValue_eq_regp {ι : Type*} [Fintype ι] (Z : ι → Bool)
    (q₁ q₀ : ι → ℝ) (z : Bool) :
    armOutcomeVar Z (obsValue Z q₁ q₀) z = armVar Z (if z then q₁ else q₀) z := by
  rw [armOutcomeVar_apply, armVar_eq_sum_sq, olsArmSet_def, ← armSet_def]
  have hm : olsArmMean Z (obsValue Z q₁ q₀) z = armMean Z (if z then q₁ else q₀) z := by
    rw [olsArmMean_apply, olsArmSet_def, ← armSet_def, armMean_def]; congr 1
    exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]
  rw [hm]; congr 1
  exact sum_congr rfl fun i hi ↦ by cases z <;> simp [obsValue_apply, mem_armSet.mp hi]

private lemma armOutcomeVar_armSlopeAdjusted_obsValue_eq {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hcov : IsUnit (armCovX Z x z).det) (q₁ q₀ : ι → ℝ) :
    armOutcomeVar Z (armSlopeAdjusted Z x (obsValue Z q₁ q₀) z) z =
      armVar Z (if z then q₁ else q₀) z -
        armCovQX Z (if z then q₁ else q₀) x z ⬝ᵥ
          ((armCovX Z x z)⁻¹ *ᵥ armCovQX Z (if z then q₁ else q₀) x z) := by
  have hS : IsUnit (armCovariateCov Z x z).det :=
    (armCovariateCov_eq_armCovX_regp Z x z).symm ▸ hcov
  have hss := sum_sq_armSlopeAdjusted_eq hcard2 hS (obsValue Z q₁ q₀)
  have hm1 : (((olsArmSet Z z).card : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  rw [armOutcomeVar_apply, hss, mul_div_cancel_left₀ _ hm1, armOutcomeVar_obsValue_eq_regp,
    armCrossCov_obsValue_eq_regp, armCovariateCov_eq_armCovX_regp]

private lemma armOutcomeVar_armSlopeAdjusted_obsValue_le {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hcov : IsUnit (armCovX Z x z).det) (q₁ q₀ : ι → ℝ) :
    armOutcomeVar Z (armSlopeAdjusted Z x (obsValue Z q₁ q₀) z) z ≤
      armVar Z (if z then q₁ else q₀) z := by
  have hS : IsUnit (armCovariateCov Z x z).det :=
    (armCovariateCov_eq_armCovX_regp Z x z).symm ▸ hcov
  have hz : IsUnit (gramMatrix (armDesign Z x z)).det :=
    isUnit_det_gramMatrix_armDesign_of_cov hcard2 hS
  have hm1 : (0 : ℝ) < ((olsArmSet Z z).card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((olsArmSet Z z).card : ℝ) := by exact_mod_cast hcard2
    linarith
  rw [armOutcomeVar_apply, ← armOutcomeVar_obsValue_eq_regp, armOutcomeVar_apply]
  exact div_le_div_of_nonneg_right (sum_sq_armSlopeAdjusted_le hz _) hm1.le

private lemma tendsto_prop_compl_regp {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_regp {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCards_eventually_regp {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  ⟨tendsto_armCard_atTop_regp n₁ hnN hp₁.1 hprop,
    tendsto_armCard_atTop_regp _ hnN (sub_pos.mpr hp₁.2)
      (tendsto_prop_compl_regp hnN hle hprop)⟩

private lemma tendsto_op_add_regp {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → ℝ} {x₀ y₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |Y n Z - y₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |(X n Z + Y n Z) - (x₀ + y₀)|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  rw [show X n Z + Y n Z - (x₀ + y₀) = (X n Z - x₀) + (Y n Z - y₀) by ring] at hZ
  linarith [abs_add_le (X n Z - x₀) (Y n Z - y₀)]

private lemma tendsto_op_sub_regp {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {X Y : ∀ n, (ι n → Bool) → ℝ} {x₀ y₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |Y n Z - y₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |(X n Z - Y n Z) - (x₀ - y₀)|}) atTop (𝓝 0) := by
  refine tendsto_op_add_regp hX (fun _ hδ ↦ ?_) hε
  refine (hY _ hδ).congr fun n ↦ congrArg ((P n).real ·) ?_
  ext Z; simp only [Set.mem_ofPred_eq]
  rw [show -Y n Z - -y₀ = -(Y n Z - y₀) by ring, abs_neg]

private lemma tendsto_op_det_mul_regp {ι : ℕ → Type*} {P : ∀ n, Measure (ι n → Bool)}
    [∀ n, IsFiniteMeasure (P n)] {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {X : ∀ n, (ι n → Bool) → ℝ} {x₀ : ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ |X n Z - x₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |a n * X n Z - a₀ * x₀|}) atTop (𝓝 0) := by
  let B : ℝ := |a₀| + 1
  let δ : ℝ := (ε / 2) / B
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  let η : ℝ := (ε / 2) / (|x₀| + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have ha_ev := (Metric.tendsto_nhds.mp ha (min 1 η) (lt_min one_pos hη)).mono fun n hn ↦ by
    rwa [Real.dist_eq] at hn
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX δ hδ)
  filter_upwards [ha_ev] with n hna
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  by_contra! hlt
  have ha1 : |a n| ≤ B := by
    have hsub := (abs_sub_abs_le_abs_sub (a n) a₀).trans_lt (hna.trans_le (min_le_left _ _))
    dsimp only [B]; linarith
  have ha2 : |a n - a₀| < η := hna.trans_le (min_le_right _ _)
  have hterm1 : |a n * (X n Z - x₀)| < ε / 2 := by
    rw [abs_mul]
    calc |a n| * |X n Z - x₀| ≤ B * |X n Z - x₀| :=
          mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
      _ < B * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  have hterm2 : |(a n - a₀) * x₀| < ε / 2 := by
    rw [abs_mul]
    calc |a n - a₀| * |x₀| ≤ |a n - a₀| * (|x₀| + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
      _ < η * (|x₀| + 1) := mul_lt_mul_of_pos_right ha2 (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have htri := abs_add_le (a n * (X n Z - x₀)) ((a n - a₀) * x₀)
  rw [show a n * (X n Z - x₀) + (a n - a₀) * x₀ = a n * X n Z - a₀ * x₀ by ring] at htri
  linarith

open scoped Matrix.Norms.Elementwise in
private lemma abs_dotProduct_mulVec_le_regp {K : ℕ} (u : Fin K → ℝ)
    (A : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ i : Fin K, ∑ j : Fin K, u i * (A i j * v j)|
      ≤ ∑ i : Fin K, |∑ j : Fin K, u i * (A i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin K, ∑ j : Fin K, |u i * (A i j * v j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin K, ∑ _ : Fin K, ‖u‖ * ‖A‖ * ‖v‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul, ← mul_assoc]
          exact mul_le_mul (mul_le_mul (norm_le_pi_norm u i)
            ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j)
            (abs_nonneg _) (norm_nonneg _)) (norm_le_pi_norm v j) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_op_quadForm_rand_regp {ι : ℕ → Type*} {K : ℕ}
    {P : ∀ n, Measure (ι n → Bool)} [∀ n, IsFiniteMeasure (P n)]
    (v : ∀ n, (ι n → Bool) → Fin K → ℝ) (v₀ : Fin K → ℝ)
    (M : ∀ n, (ι n → Bool) → Matrix (Fin K) (Fin K) ℝ) (M₀ : Matrix (Fin K) (Fin K) ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖v n Z - v₀‖}) atTop (𝓝 0))
    (hM : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {Z | ε ≤ ‖M n Z - M₀‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {Z | ε ≤ |v n Z ⬝ᵥ (M n Z *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀)|})
      atTop (𝓝 0) := by
  let C : ℝ := (K : ℝ) ^ 2 + 1
  let Bv : ℝ := ‖v₀‖ + 1
  let Bm : ℝ := ‖M₀‖ + 1
  let δ : ℝ := min 1 ((ε / 3) / (C * Bm * Bv + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by positivity) (by positivity))
  let η : ℝ := min 1 ((ε / 3) / (C * Bv ^ 2 + 1))
  have hη : 0 < η := lt_min one_pos (div_pos (by positivity) (by positivity))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using (hv δ hδ).add (hM η hη))
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  rcases hnot with ⟨hv_lt, hM_lt⟩
  have hv_le : ‖v n Z‖ ≤ Bv := by
    have := norm_sub_norm_le (v n Z) v₀
    have : ‖v n Z - v₀‖ < 1 := hv_lt.trans_le (min_le_left _ _)
    linarith
  have hM_le : ‖M n Z‖ ≤ Bm := by
    have := norm_sub_norm_le (M n Z) M₀
    have : ‖M n Z - M₀‖ < 1 := hM_lt.trans_le (min_le_left _ _)
    linarith
  have hdecomp : v n Z ⬝ᵥ (M n Z *ᵥ v n Z) - v₀ ⬝ᵥ (M₀ *ᵥ v₀) =
      (v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z) + v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z) +
        v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)) := by
    simp only [sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub]; ring
  have h1 : |(v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le_regp _ _ _).trans_lt ?_
    have hlt1 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v n Z - v₀‖ * ‖M n Z‖ * ‖v n Z‖
        ≤ C * ‖v n Z - v₀‖ * Bm * Bv := by gcongr; linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt1
  have h2 : |v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z)| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le_regp _ _ _).trans_lt ?_
    have hlt2 : ‖M n Z - M₀‖ < (ε / 3) / (C * Bv ^ 2 + 1) := hM_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M n Z - M₀‖ * ‖v n Z‖
        ≤ C * Bv * ‖M n Z - M₀‖ * Bv := by gcongr <;> linarith
      _ = ‖M n Z - M₀‖ * (C * Bv ^ 2) := by ring
      _ ≤ ‖M n Z - M₀‖ * (C * Bv ^ 2 + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt2
  have h3 : |v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀))| < ε / 3 := by
    refine (abs_dotProduct_mulVec_le_regp _ _ _).trans_lt ?_
    have hlt3 : ‖v n Z - v₀‖ < (ε / 3) / (C * Bm * Bv + 1) := hv_lt.trans_le (min_le_right _ _)
    calc (K : ℝ) ^ 2 * ‖v₀‖ * ‖M₀‖ * ‖v n Z - v₀‖
        ≤ C * Bv * Bm * ‖v n Z - v₀‖ := by gcongr <;> linarith
      _ = ‖v n Z - v₀‖ * (C * Bm * Bv) := by ring
      _ ≤ ‖v n Z - v₀‖ * (C * Bm * Bv + 1) := by gcongr; linarith
      _ < ε / 3 := (lt_div_iff₀ (by positivity)).mp hlt3
  rw [hdecomp] at hZ
  have htri1 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z) + v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z))
    (v₀ ⬝ᵥ (M₀ *ᵥ (v n Z - v₀)))
  have htri2 := abs_add_le ((v n Z - v₀) ⬝ᵥ (M n Z *ᵥ v n Z)) (v₀ ⬝ᵥ ((M n Z - M₀) *ᵥ v n Z))
  linarith

private lemma tendsto_creSubsetMeasure_armVar_adjPot_limit {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool) (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armVar Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z -
          (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)|})
      atTop (𝓝 0) := by
  have h1 := tendsto_creSubsetMeasure_armVar_adjPot_sub z hc3 hnN hle (half_pos hε)
  have hdet : ∀ᶠ n in atTop,
      |fpVar (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) -
        (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose)| < ε / 2 := by
    cases z
    · exact Metric.tendsto_nhds.mp hc3.var_A₀_limit.choose_spec (ε / 2) (half_pos hε)
    · exact Metric.tendsto_nhds.mp hc3.var_A₁_limit.choose_spec (ε / 2) (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h1
  filter_upwards [hdet] with n hn; refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  linarith [abs_sub_le
    (armVar Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) z)
    (fpVar (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))))
    (if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose), abs_lt.mp hn]

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_creSubsetMeasure_armCovQX_adjPot_limit_regp {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ ‖armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
            (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z -
          (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖})
      atTop (𝓝 0) := by
  have h1 := tendsto_creSubsetMeasure_armCovQX_adjPot_sub z hc3 hnN hle (half_pos hε)
  have hdet : ∀ᶠ n in atTop,
      ‖fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
          (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) -
        (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)‖ < ε / 2 := by
    cases z
    · simpa only [dist_eq_norm, Bool.false_eq_true, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₀X_limit.choose_spec (ε / 2) (half_pos hε)
    · simpa only [dist_eq_norm, ↓reduceIte] using
        Metric.tendsto_nhds.mp hc3.cov_A₁X_limit.choose_spec (ε / 2) (half_pos hε)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ h1
  filter_upwards [hdet] with n hn; refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (armCovQX Z (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) z)
    (fpCovQX (adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n))
    (if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose)]

private lemma tendsto_creSubsetMeasure_armOutcomeVar_armSlopeAdjusted_adjPot {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool} (z : Bool)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    let τ : ℕ → ℝ := fun n ↦ complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    let q : ∀ n, (ι n → Bool) → ι n → ℝ := fun n Z ↦
      obsValue Z (adjPot (Y₁ n) (W₁ n) (τ n)) (adjPot (Y₀ n) (W₀ n) (τ n))
    let s_z := if z then hc3.var_A₁_limit.choose else hc3.var_A₀_limit.choose
    let sx_z := if z then hc3.cov_A₁X_limit.choose else hc3.cov_A₀X_limit.choose
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) z) z -
        (s_z - sx_z ⬝ᵥ (hc3.cov_X_limit.choose⁻¹ *ᵥ sx_z))|}) atTop (𝓝 0) := by
  intro τ q s_z sx_z
  set p₁ := hc3.prop_limit.choose
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := hc3.prop_limit.choose_spec.1
  have hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁) :=
    hc3.prop_limit.choose_spec.2
  set Sxx := hc3.cov_X_limit.choose
  have hSxx_pd : Sxx.PosDef := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx) :=
    hc3.cov_X_limit.choose_spec.2
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regp hnN hle hp₁ hprop
  let A_z : ∀ n, ι n → ℝ := fun n ↦
    adjPot (if z then Y₁ n else Y₀ n) (if z then W₁ n else W₀ n) (τ n)
  let W : ∀ n, (ι n → Bool) → ℝ := fun n Z ↦
    armVar Z (A_z n) z -
      armCovQX Z (A_z n) (x n) z ⬝ᵥ ((armCovX Z (x n) z)⁻¹ *ᵥ armCovQX Z (A_z n) (x n) z)
  have hquad := fun δ hδ ↦ tendsto_op_quadForm_rand_regp
    (fun n Z ↦ armCovQX Z (A_z n) (x n) z) sx_z
    (fun n Z ↦ (armCovX Z (x n) z)⁻¹) Sxx⁻¹
    (fun _ h ↦ tendsto_creSubsetMeasure_armCovQX_adjPot_limit_regp z hc3 hnN hle h)
    (fun _ h ↦ tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x z hnN hle ⟨p₁, hp₁, hprop⟩
      hSxx_pd hSxx_lim hcent hc3.max_X_decay h)
    (ε := δ) hδ
  have hW_lim : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |W n Z - (s_z - sx_z ⬝ᵥ (Sxx⁻¹ *ᵥ sx_z))|}) atTop (𝓝 0) :=
    tendsto_op_sub_regp (fun _ h ↦ tendsto_creSubsetMeasure_armVar_adjPot_limit z hc3 hnN hle h)
      hquad hε
  have hdet := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x z hnN hle
    ⟨p₁, hp₁, hprop⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hc3.max_X_decay
  have hcard_ev : ∀ᶠ n in atTop, 2 ≤ if z then n₁ n else Fintype.card (ι n) - n₁ n := by
    cases z
    · exact hn₀.eventually (eventually_ge_atTop 2)
    · exact hn₁.eventually (eventually_ge_atTop 2)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hdet.add hW_lim)
  filter_upwards [hcard_ev] with n hcn
  rw [show (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) z) z -
        (s_z - sx_z ⬝ᵥ (Sxx⁻¹ *ᵥ sx_z))|} =
      (creSubsetMeasure (ι n) (n₁ n)).real
        ({Z | ε ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) z) z -
          (s_z - sx_z ⬝ᵥ (Sxx⁻¹ *ᵥ sx_z))|} ∩ creAssignmentSet (ι n) (n₁ n)) by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro Z ⟨hZ, hZcre⟩; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le] at hnot hZ
  have hcard2 : 2 ≤ (olsArmSet Z z).card := by
    rw [olsArmSet_def, ← armSet_def]
    cases z
    · exact (card_armSet_false_of_mem_creAssignmentSet hZcre).symm ▸ hcn
    · exact (mem_creAssignmentSet.mp hZcre).symm ▸ hcn
  have heq_arm : armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) z) z = W n Z := by
    dsimp only [q, W, A_z]
    rw [armOutcomeVar_armSlopeAdjusted_obsValue_eq hcard2 hnot.1]
    cases z <;> rfl
  rw [heq_arm] at hZ
  exact hnot.2.not_ge hZ

/-- Proposition 1, convergence of `(card ι) * regVarEst m` for true
adjusted outcomes `A(z; τ)` under `creSubsetMeasure` for every `m : ℕ`. -/
theorem tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        regVarEst m Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
  set p₁ := hc3.prop_limit.choose
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := hc3.prop_limit.choose_spec.1
  have hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁) :=
    hc3.prop_limit.choose_spec.2
  set Sxx := hc3.cov_X_limit.choose
  have hSxx_pd : Sxx.PosDef := hc3.cov_X_limit.choose_spec.1
  have hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx) :=
    hc3.cov_X_limit.choose_spec.2
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regp hnN hle hp₁ hprop
  let τ : ℕ → ℝ := fun n ↦ complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  let q : ∀ n, (ι n → Bool) → ι n → ℝ := fun n Z ↦
    obsValue Z (adjPot (Y₁ n) (W₁ n) (τ n)) (adjPot (Y₀ n) (W₀ n) (τ n))
  let L₁ : ℝ := hc3.var_A₁_limit.choose -
    hc3.cov_A₁X_limit.choose ⬝ᵥ (Sxx⁻¹ *ᵥ hc3.cov_A₁X_limit.choose)
  let L₀ : ℝ := hc3.var_A₀_limit.choose -
    hc3.cov_A₀X_limit.choose ⬝ᵥ (Sxx⁻¹ *ᵥ hc3.cov_A₀X_limit.choose)
  have hV₁ : ∀ δ > 0, Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | δ ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true - L₁|})
      atTop (𝓝 0) := fun _ hδ ↦ by
    simpa only [↓reduceIte] using
      tendsto_creSubsetMeasure_armOutcomeVar_armSlopeAdjusted_adjPot true hc3 hcent hnN hle hδ
  have hV₀ : ∀ δ > 0, Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | δ ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false - L₀|})
      atTop (𝓝 0) := fun _ hδ ↦ by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      tendsto_creSubsetMeasure_armOutcomeVar_armSlopeAdjusted_adjPot false hc3 hcent hnN hle hδ
  have hbd : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
        M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} < δ := by
    intro δ hδ
    let M : ℝ := max |L₁| |L₀| + 1
    refine ⟨M, by positivity, ?_⟩
    filter_upwards [(tendsto_order.1 (hV₁ 1 one_pos)).2 (δ / 2) (half_pos hδ),
      (tendsto_order.1 (hV₀ 1 one_pos)).2 (δ / 2) (half_pos hδ)] with n h1n h0n
    have hsub : {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
          M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} ⊆
        {Z | 1 ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true - L₁|} ∪
          {Z | 1 ≤ |armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false - L₀|} := by
      intro Z hZ; simp only [Set.mem_ofPred_eq, Set.mem_union] at hZ ⊢
      rcases hZ with hZ1 | hZ0
      · left; linarith [le_abs_self L₁, le_max_left |L₁| |L₀|,
          le_abs_self (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true - L₁)]
      · right; linarith [le_abs_self L₀, le_max_right |L₁| |L₀|,
          le_abs_self (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false - L₀)]
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  have heqv := tendsto_creSubsetMeasure_card_mul_regVarEst_sub_armOutcomeVar m n₁ x q hbd
    hnN hle ⟨p₁, hp₁, hprop⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hc3.max_X_decay (half_pos hε)
  have hr₁ : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) atTop (𝓝 p₁⁻¹) :=
    (hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hr₀ : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 (1 - p₁)⁻¹) :=
    ((tendsto_prop_compl_regp hnN hle hprop).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _
  have hsum : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε / 2 ≤ |(Fintype.card (ι n) : ℝ) *
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
    have hadd := tendsto_op_add_regp
      (fun _ hδ ↦ tendsto_op_det_mul_regp hr₁ hV₁ hδ)
      (fun _ hδ ↦ tendsto_op_det_mul_regp hr₀ hV₀ hδ) (half_pos hε)
    refine hadd.congr' ((hn₁.eventually (eventually_ge_atTop 1)).and
      (hn₀.eventually (eventually_ge_atTop 1)) |>.mono fun n ⟨h1n, h0n⟩ ↦ ?_)
    have h1_ne : (n₁ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0_ne : ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1; ext Z; simp only [Set.mem_ofPred_eq]
    have heqL : p₁⁻¹ * L₁ + (1 - p₁)⁻¹ * L₀ = cond3LimPopVarAReg hc3 := by
      rw [cond3LimPopVarAReg_def]; simp only [L₁, L₀, p₁, Sxx, div_eq_inv_mul]
    rw [heqL, show (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) *
        armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true +
        (Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) *
        armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false =
      (Fintype.card (ι n) : ℝ) *
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) by field_simp [h1_ne, h0_ne]]
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
    (by simpa only [add_zero] using heqv.add hsum)
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro Z hZ; by_contra hnot
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le] at hnot hZ
  set vD := armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
    armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
      ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
  have h1 : |(Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z) -
      (Fintype.card (ι n) : ℝ) * vD| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (ι n)))]
    exact hnot.1
  have htri := abs_sub_le ((Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z))
    ((Fintype.card (ι n) : ℝ) * vD) (cond3LimPopVarAReg hc3)
  linarith [hnot.2]

/-- Proposition 1, convergence of `(card ι) * regVarEst m` for true
adjusted outcomes `A(z; τ)` under Mahalanobis rerandomization `remMeasure`. -/
theorem tendsto_remMeasure_card_mul_regVarEst_adjPot {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        regVarEst m Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot m hc3 hcent hnN hle hε)

private lemma tendsto_card_mul_popResVarA_limit_only {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
          popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (𝓝 (cond3LimPopResVarA hc3)) := by
  set p₁ := hc3.prop_limit.choose
  have hp₁ : p₁ ∈ Ioo (0 : ℝ) 1 := hc3.prop_limit.choose_spec.1
  have hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁) :=
    hc3.prop_limit.choose_spec.2
  have h1 := ((hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _).mul hc3.var_A₁_limit.choose_spec
  have h0 := (((tendsto_prop_compl_regp hnN hle hprop).inv₀
    (sub_pos.mpr hp₁.2).ne').congr fun _ ↦ inv_div _ _).mul hc3.var_A₀_limit.choose_spec
  have hA : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) atTop
      (𝓝 (limPopVarA p₁ hc3.var_A₁_limit.choose hc3.var_A₀_limit.choose
        hc3.var_Adiff_limit.choose)) := by
    rw [limPopVarA_def]
    refine ((h1.add h0).sub hc3.var_Adiff_limit.choose_spec).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ ?_)
    dsimp only; rw [popVarA_def, neymanVar_def]; field_simp [(Nat.cast_pos.mpr hNn).ne']
  have hAx := (tendsto_card_mul_popVarAx n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hc3.cov_X_limit.choose_spec.1
    hc3.cov_X_limit.choose_spec.2 hc3.cov_A₁X_limit.choose_spec hc3.cov_A₀X_limit.choose_spec
    hnN hle).1
  rw [cond3LimPopResVarA_def]
  simpa only [mul_sub] using hA.sub hAx

private lemma regVarEst_asymptotic_conservative_of_measure {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (P : ∀ n, Measure (ι n → Bool)) [∀ n, IsFiniteMeasure (P n)]
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hV : ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {Z | δ ≤ |(Fintype.card (ι n) : ℝ) *
        regVarEst m Z (x n) (obsValue Z
          (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
          (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {Z | (Fintype.card (ι n) : ℝ) *
        (regVarEst m Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ≤ -ε})
      atTop (𝓝 0) := by
  have hres_lim := tendsto_card_mul_popResVarA_limit_only hc3 hnN hle
  have hle_lim := cond3LimPopResVarA_le_cond3LimPopVarAReg hc3
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ (hV (ε / 2) (half_pos hε))
  filter_upwards [(Metric.tendsto_nhds.mp hres_lim (ε / 2) (half_pos hε))] with n hn
  rw [Real.dist_eq] at hn
  refine measureReal_mono fun Z hZ ↦ ?_
  simp only [Set.mem_ofPred_eq] at hZ ⊢
  rw [mul_sub] at hZ
  have h1 := (abs_lt.mp hn).2
  linarith [neg_abs_le ((Fintype.card (ι n) : ℝ) *
    regVarEst m Z (x n) (obsValue Z
      (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
    cond3LimPopVarAReg hc3)]

/-- Proposition 1: under `Condition3` and ReM,
`(Fintype.card (ι n) : ℝ) * regVarEst m` is asymptotically conservative for
`(Fintype.card (ι n) : ℝ) * (popVarA - popVarAx)`. -/
theorem rem_regVarEst_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n)) (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | (Fintype.card (ι n) : ℝ) *
        (regVarEst m Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ≤ -ε})
      atTop (𝓝 0) := by
  have : ∀ n, IsFiniteMeasure (remMeasure (n₁ n) (x n) a) := fun n ↦ by
    rw [remMeasure_def]; infer_instance
  exact regVarEst_asymptotic_conservative_of_measure m (fun n ↦ remMeasure (n₁ n) (x n) a)
    hc3 hnN hle
    (fun _ hδ ↦ tendsto_remMeasure_card_mul_regVarEst_adjPot m hc3 hcent hK ha hnN hle hδ) hε

/-- Proposition 1: under `Condition3` and CRE,
`(Fintype.card (ι n) : ℝ) * regVarEst m` is asymptotically conservative for
`(Fintype.card (ι n) : ℝ) * (popVarA - popVarAx)`. -/
theorem cre_regVarEst_asymptotic_conservative {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)} {Y₁ Y₀ : ∀ n, ι n → ℝ}
    {W₁ W₀ : ∀ n, ι n → Bool} (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀)
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | (Fintype.card (ι n) : ℝ) *
        (regVarEst m Z (x n) (obsValue Z
            (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
            (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) -
          (popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) -
            popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) ≤ -ε})
      atTop (𝓝 0) :=
  regVarEst_asymptotic_conservative_of_measure m (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
    hc3 hnN hle
    (fun _ hδ ↦ tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot m hc3 hcent hnN hle hδ) hε

private lemma tendsto_remMeasure_real_lt_of_creSubsetMeasure {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ}
    (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (B : ∀ n, Set (ι n → Bool))
    (hB : ∀ δ' > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real (B n) < δ')
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (remMeasure (n₁ n) (x n) a).real (B n) < δ := by
  have hpa_ev : ∀ᶠ n in atTop,
      p_a / 2 ≤ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a) :=
    ((tendsto_order.1 hpa).1 (p_a / 2) (half_lt_self hp_a)).mono fun _ h ↦ h.le
  filter_upwards [hpa_ev, hB (δ * (p_a / 2)) (by positivity)] with n hpa_n hB_n
  set P := creSubsetMeasure (ι n) (n₁ n)
  set E := remEvent (n₁ n) (x n) a
  have hE_pos : 0 < P.real E := (half_pos hp_a).trans_le hpa_n
  rw [remMeasure_def, Measure.real_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def]
  calc (P.real E)⁻¹ * P.real (E ∩ B n)
      ≤ (P.real E)⁻¹ * P.real (B n) :=
        mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right)
          (inv_nonneg.mpr measureReal_nonneg)
    _ ≤ (p_a / 2)⁻¹ * P.real (B n) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (half_pos hp_a) hpa_n) measureReal_nonneg
    _ < (p_a / 2)⁻¹ * (δ * (p_a / 2)) :=
        mul_lt_mul_of_pos_left hB_n (inv_pos.mpr (half_pos hp_a))
    _ = δ := by field_simp [hp_a.ne']

/-- Stochastic boundedness `(card ι) * regVarEst m Z (x n) Wobs = O_p(1)` under
`creSubsetMeasure` whenever `prop_limit`, `cov_X_limit`, `hcent`, and `max_X_decay` hold. -/
theorem tendsto_creSubsetMeasure_card_mul_regVarEst_wReal_bound {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} (m : ℕ) (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    ∃ C > 0, ∀ δ > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | C ≤ (Fintype.card (ι n) : ℝ) *
        regVarEst m Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))} < δ := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  obtain ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regp hnN hle hp₁ hprop_lim
  let q : ∀ n, (ι n → Bool) → ι n → ℝ := fun n Z ↦
    obsValue Z (wReal (W₁ n)) (wReal (W₀ n))
  have hbd : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
        M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} < δ := by
    intro δ hδ
    have hdetT := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x true hnN hle
      ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
    have hdetF := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x false hnN hle
      ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
    refine ⟨3, by norm_num, ?_⟩
    filter_upwards [hn₁.eventually (eventually_ge_atTop 2),
      hn₀.eventually (eventually_ge_atTop 2),
      (tendsto_order.1 hdetT).2 (δ / 2) (half_pos hδ),
      (tendsto_order.1 hdetF).2 (δ / 2) (half_pos hδ)] with n h1n h0n hdT hdF
    rw [show (creSubsetMeasure (ι n) (n₁ n)).real
        {Z | 3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
          3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} =
        (creSubsetMeasure (ι n) (n₁ n)).real
          ({Z | 3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
            3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} ∩
            creAssignmentSet (ι n) (n₁ n)) by
      rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
        uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
    have hsub : {Z | 3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
          3 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} ∩
        creAssignmentSet (ι n) (n₁ n) ⊆
        {Z | ¬ IsUnit (armCovX Z (x n) true).det} ∪
          {Z | ¬ IsUnit (armCovX Z (x n) false).det} := by
      rintro Z ⟨hZ, hZcre⟩; by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hnot hZ
      have hcT : 2 ≤ (olsArmSet Z true).card := by
        rw [olsArmSet_def, ← armSet_def, mem_creAssignmentSet.mp hZcre]; exact h1n
      have hcF : 2 ≤ (olsArmSet Z false).card := by
        rw [olsArmSet_def, ← armSet_def, card_armSet_false_of_mem_creAssignmentSet hZcre]
        exact h0n
      have hleT : armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ≤ 2 := by
        have h1 := armOutcomeVar_armSlopeAdjusted_obsValue_le hcT hnot.1 (wReal (W₁ n))
          (wReal (W₀ n))
        exact h1.trans (by simpa only [↓reduceIte] using armVar_wReal_le_two_rem Z (W₁ n) true)
      have hleF : armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false ≤ 2 := by
        have h0 := armOutcomeVar_armSlopeAdjusted_obsValue_le hcF hnot.2 (wReal (W₁ n))
          (wReal (W₀ n))
        exact h0.trans (by
          simpa only [Bool.false_eq_true, ↓reduceIte] using armVar_wReal_le_two_rem Z (W₀ n) false)
      rcases hZ with hZ | hZ <;> linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  have heqv := tendsto_creSubsetMeasure_card_mul_regVarEst_sub_armOutcomeVar m n₁ x q hbd
    hnN hle ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX one_pos
  have hr₁ : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) atTop (𝓝 p₁⁻¹) :=
    (hprop_lim.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hr₀ : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 (1 - p₁)⁻¹) :=
    ((tendsto_prop_compl_regp hnN hle hprop_lim).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _
  let C : ℝ := 2 * (p₁⁻¹ + (1 - p₁)⁻¹) + 2
  have hp₁_pos : 0 < p₁ := hp₁.1
  have h1p₁_pos : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
  refine ⟨C, by positivity, fun δ hδ ↦ ?_⟩
  have hdetT := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x true hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hdetF := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x false hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hsum_lim : Tendsto (fun n ↦ 2 * ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) +
      2 * ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)))
      atTop (𝓝 (2 * (p₁⁻¹ + (1 - p₁)⁻¹))) := by
    simpa only [mul_add] using (hr₁.const_mul 2).add (hr₀.const_mul 2)
  have hsum_ev : ∀ᶠ n in atTop,
      2 * ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) +
        2 * ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ≤ C - 1 :=
    ((tendsto_order.1 hsum_lim).2 (C - 1) (by dsimp only [C]; linarith)).mono fun _ h ↦ h.le
  filter_upwards [hn₁.eventually (eventually_ge_atTop 2), hn₀.eventually (eventually_ge_atTop 2),
    hsum_ev, (tendsto_order.1 heqv).2 (δ / 3) (by positivity),
    (tendsto_order.1 hdetT).2 (δ / 3) (by positivity),
    (tendsto_order.1 hdetF).2 (δ / 3) (by positivity)] with
    n h1n h0n hsum_n heqvn hdTn hdFn
  rw [show (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | C ≤ (Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z)} =
      (creSubsetMeasure (ι n) (n₁ n)).real
        ({Z | C ≤ (Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z)} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  have hsub : {Z | C ≤ (Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z)} ∩
        creAssignmentSet (ι n) (n₁ n) ⊆
      {Z | 1 ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} ∪
        {Z | ¬ IsUnit (armCovX Z (x n) true).det} ∪
        {Z | ¬ IsUnit (armCovX Z (x n) false).det} := by
    rintro Z ⟨hZ, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le] at hnot hZ
    rcases hnot with ⟨⟨heqv_lt, huT⟩, huF⟩
    have hcT : 2 ≤ (olsArmSet Z true).card := by
      rw [olsArmSet_def, ← armSet_def, mem_creAssignmentSet.mp hZcre]; exact h1n
    have hcF : 2 ≤ (olsArmSet Z false).card := by
      rw [olsArmSet_def, ← armSet_def, card_armSet_false_of_mem_creAssignmentSet hZcre]; exact h0n
    have hleT : armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ≤ 2 :=
      (armOutcomeVar_armSlopeAdjusted_obsValue_le hcT huT (wReal (W₁ n)) (wReal (W₀ n))).trans
        (by simpa only [↓reduceIte] using armVar_wReal_le_two_rem Z (W₁ n) true)
    have hleF : armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false ≤ 2 :=
      (armOutcomeVar_armSlopeAdjusted_obsValue_le hcF huF (wReal (W₁ n)) (wReal (W₀ n))).trans
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using
          armVar_wReal_le_two_rem Z (W₀ n) false)
    set vD := armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
      armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
        ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
    have hvD_le : (Fintype.card (ι n) : ℝ) * vD ≤ C - 1 := by
      dsimp only [vD]; rw [mul_add]
      have h1 : (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ)) ≤
          2 * ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) := by
        rw [show (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ)) =
            armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true *
              ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hleT (by positivity)
      have h0 : (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
              ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ≤
          2 * ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) := by
        rw [show (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
              ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) =
            armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false *
              ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hleF (by positivity)
      linarith
    have h1 : (Fintype.card (ι n) : ℝ) * regVarEst m Z (x n) (q n Z) -
        (Fintype.card (ι n) : ℝ) * vD < 1 := by
      have hle_abs := le_abs_self ((Fintype.card (ι n) : ℝ) * (regVarEst m Z (x n) (q n Z) - vD))
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hle_abs
      linarith
    linarith
  have hmeas := (measureReal_mono (μ := creSubsetMeasure (ι n) (n₁ n)) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  linarith

/-- Stochastic boundedness `(card ι) * regVarEst m Z (x n) Wobs = O_p(1)` under `remMeasure`
whenever `prop_limit`, `cov_X_limit`, `hcent`, and `max_X_decay` hold. -/
theorem tendsto_remMeasure_card_mul_regVarEst_wReal_bound {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} (m : ℕ) (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (a : ℝ) {p_a : ℝ} (hp_a : 0 < p_a)
    (hpa : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 p_a)) (W₁ W₀ : ∀ n, ι n → Bool)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    ∃ C > 0, ∀ δ > 0, ∀ᶠ n in atTop, (remMeasure (n₁ n) (x n) a).real
      {Z | C ≤ (Fintype.card (ι n) : ℝ) *
        regVarEst m Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))} < δ := by
  obtain ⟨C, hC, hcre⟩ := tendsto_creSubsetMeasure_card_mul_regVarEst_wReal_bound
    m n₁ x W₁ W₀ hnN hle hprop hSxx hcent hmaxX
  exact ⟨C, hC, fun _ hδ ↦
    tendsto_remMeasure_real_lt_of_creSubsetMeasure n₁ x a hp_a hpa _ hcre hδ⟩

/-- Proposition 1, plug-in variance convergence
`(card ι) * V̂_A^† →_p cond3LimPopVarAReg hc3` under `creSubsetMeasure`. -/
theorem tendsto_creSubsetMeasure_card_mul_regVarEst_hat {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        (regVarEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) -
          2 * tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) *
            regCovEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n))
              (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) +
          tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ^ 2 *
            regVarEst m Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
  let L : ℝ := cond3LimPopVarAReg hc3
  have hL_nn : 0 ≤ L := cond3LimPopVarAReg_nonneg hc3
  obtain ⟨C, hC, hW_bd⟩ := tendsto_creSubsetMeasure_card_mul_regVarEst_wReal_bound
    m n₁ x W₁ W₀ hnN hle hc3.prop_limit hc3.cov_X_limit hcent hc3.max_X_decay
  let B_A : ℝ := L + 1
  have hBA : 0 < B_A := by positivity
  let K_bd : ℝ := 2 * √B_A * √C + C + 1
  have hKbd : 0 < K_bd := by positivity
  let δ : ℝ := min 1 ((ε / 2) / K_bd)
  have hδ : 0 < δ := lt_min one_pos (div_pos (half_pos hε) hKbd)
  have hA_lim1 := tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot
    m hc3 hcent hnN hle (half_pos hε)
  have hA_lim2 := tendsto_creSubsetMeasure_card_mul_regVarEst_adjPot
    m hc3 hcent hnN hle one_pos
  have hτ_lim := tendsto_creSubsetMeasure_tauHatWaldReg_sub hA hc1 hc3 hcent hnN hle hδ
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [(tendsto_order.1 hA_lim1).2 (η / 4) (by positivity),
    (tendsto_order.1 hA_lim2).2 (η / 4) (by positivity),
    hW_bd (η / 4) (by positivity),
    (tendsto_order.1 hτ_lim).2 (η / 4) (by positivity)] with n h1n h2n hWn hτn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set P := creSubsetMeasure (ι n) (n₁ n)
  set N : ℝ := (Fintype.card (ι n) : ℝ)
  set τ : ℝ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
  let Aobs : (ι n → Bool) → ι n → ℝ := fun Z ↦
    obsValue Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ)
  let Wobs : (ι n → Bool) → ι n → ℝ := fun Z ↦
    obsValue Z (wReal (W₁ n)) (wReal (W₀ n))
  let E₁ : Set (ι n → Bool) := {Z | ε / 2 ≤ |N * regVarEst m Z (x n) (Aobs Z) - L|}
  let E₂ : Set (ι n → Bool) := {Z | 1 ≤ |N * regVarEst m Z (x n) (Aobs Z) - L|}
  let E₃ : Set (ι n → Bool) := {Z | C ≤ N * regVarEst m Z (x n) (Wobs Z)}
  let E₄ : Set (ι n → Bool) :=
    {Z | δ ≤ |tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) - τ|}
  have hsub : {Z | ε ≤ |N * (regVarEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) -
        2 * tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) *
          regCovEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) (Wobs Z) +
        tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ^ 2 *
          regVarEst m Z (x n) (Wobs Z)) - L|} ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro Z hZ; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, E₁, E₂, E₃, E₄] at hnot hZ
    rcases hnot with ⟨⟨⟨hA1, hA2⟩, hWlt⟩, hτlt⟩
    set τHat := tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
    set AhatObs : ι n → ℝ := obsValue Z (adjPot (Y₁ n) (W₁ n) τHat) (adjPot (Y₀ n) (W₀ n) τHat)
    have hhat_eq : regVarEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) -
        2 * τHat * regCovEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) (Wobs Z) +
        τHat ^ 2 * regVarEst m Z (x n) (Wobs Z) = regVarEst m Z (x n) AhatObs :=
      (regVarEst_adjPot_eq m Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) τHat).symm
    have hobs_sub : AhatObs = Aobs Z - (τHat - τ) • Wobs Z := by
      ext i; by_cases hi : Z i <;> simp [AhatObs, Aobs, Wobs, hi] <;> split_ifs <;> ring
    have hexp : regVarEst m Z (x n) AhatObs - regVarEst m Z (x n) (Aobs Z) =
        -2 * (τHat - τ) * regCovEst m Z (x n) (Aobs Z) (Wobs Z) +
          (τHat - τ) ^ 2 * regVarEst m Z (x n) (Wobs Z) := by
      rw [regVarEst_def, hobs_sub, hcCovMatrix_sub_smul]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        ← regVarEst_def, ← regCovEst_def]
      ring
    have hvA_nn : 0 ≤ regVarEst m Z (x n) (Aobs Z) := regVarEst_nonneg m Z (x n) (Aobs Z)
    have hvW_nn : 0 ≤ regVarEst m Z (x n) (Wobs Z) := regVarEst_nonneg m Z (x n) (Wobs Z)
    have hcs : N * |regCovEst m Z (x n) (Aobs Z) (Wobs Z)| ≤
        √(N * regVarEst m Z (x n) (Aobs Z)) * √(N * regVarEst m Z (x n) (Wobs Z)) := by
      have h1 : |regCovEst m Z (x n) (Aobs Z) (Wobs Z)| ≤
          √(regVarEst m Z (x n) (Aobs Z)) * √(regVarEst m Z (x n) (Wobs Z)) := by
        rw [← Real.sqrt_mul hvA_nn]
        exact Real.abs_le_sqrt (sq_regCovEst_le m Z (x n) (Aobs Z) (Wobs Z))
      have hN_nn : 0 ≤ N := Nat.cast_nonneg _
      rw [Real.sqrt_mul hN_nn, Real.sqrt_mul hN_nn]
      calc N * |regCovEst m Z (x n) (Aobs Z) (Wobs Z)|
          ≤ N * (√(regVarEst m Z (x n) (Aobs Z)) * √(regVarEst m Z (x n) (Wobs Z))) :=
            mul_le_mul_of_nonneg_left h1 hN_nn
        _ = (√N * √N) * (√(regVarEst m Z (x n) (Aobs Z)) * √(regVarEst m Z (x n) (Wobs Z))) := by
            rw [Real.mul_self_sqrt hN_nn]
        _ = (√N * √(regVarEst m Z (x n) (Aobs Z))) * (√N * √(regVarEst m Z (x n) (Wobs Z))) := by
            ring
    have hvA_bd : N * regVarEst m Z (x n) (Aobs Z) < B_A := by
      linarith [(abs_lt.mp hA2).2]
    have hprod_bd : √(N * regVarEst m Z (x n) (Aobs Z)) * √(N * regVarEst m Z (x n) (Wobs Z)) ≤
        √B_A * √C :=
      mul_le_mul (Real.sqrt_le_sqrt hvA_bd.le) (Real.sqrt_le_sqrt hWlt.le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hδ1 : |τHat - τ| ≤ 1 := hτlt.le.trans (min_le_left _ _)
    have hδ2 : |τHat - τ| < (ε / 2) / K_bd := hτlt.trans_le (min_le_right _ _)
    have hsq_le : (τHat - τ) ^ 2 ≤ |τHat - τ| := by
      rw [← sq_abs, sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ1 (abs_nonneg _)
    have hdiff_lt : |N * regVarEst m Z (x n) AhatObs - N * regVarEst m Z (x n) (Aobs Z)| <
        ε / 2 := by
      rw [← mul_sub, hexp, abs_mul, abs_of_nonneg (Nat.cast_nonneg (Fintype.card (ι n)))]
      have htri := abs_add_le (-2 * (τHat - τ) * regCovEst m Z (x n) (Aobs Z) (Wobs Z))
        ((τHat - τ) ^ 2 * regVarEst m Z (x n) (Wobs Z))
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_mul, abs_sq, abs_of_nonneg hvW_nn] at htri
      have hmul_tri := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (Fintype.card (ι n)))
      have hterm1 : N * (2 * |τHat - τ| * |regCovEst m Z (x n) (Aobs Z) (Wobs Z)|) ≤
          2 * |τHat - τ| * (√B_A * √C) := by
        calc N * (2 * |τHat - τ| * |regCovEst m Z (x n) (Aobs Z) (Wobs Z)|)
            = 2 * |τHat - τ| * (N * |regCovEst m Z (x n) (Aobs Z) (Wobs Z)|) := by ring
          _ ≤ 2 * |τHat - τ| *
              (√(N * regVarEst m Z (x n) (Aobs Z)) * √(N * regVarEst m Z (x n) (Wobs Z))) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ 2 * |τHat - τ| * (√B_A * √C) := mul_le_mul_of_nonneg_left hprod_bd (by positivity)
      have hterm2 : N * ((τHat - τ) ^ 2 * regVarEst m Z (x n) (Wobs Z)) ≤ |τHat - τ| * C := by
        calc N * ((τHat - τ) ^ 2 * regVarEst m Z (x n) (Wobs Z))
            = (τHat - τ) ^ 2 * (N * regVarEst m Z (x n) (Wobs Z)) := by ring
          _ ≤ |τHat - τ| * C :=
              mul_le_mul hsq_le hWlt.le (mul_nonneg (Nat.cast_nonneg _) hvW_nn) (abs_nonneg _)
      have hcomb : 2 * |τHat - τ| * (√B_A * √C) + |τHat - τ| * C ≤ |τHat - τ| * K_bd := by
        dsimp only [K_bd]; linarith [abs_nonneg (τHat - τ)]
      have hfinal : |τHat - τ| * K_bd < ε / 2 := (lt_div_iff₀ hKbd).mp hδ2
      linarith
    rw [hhat_eq] at hZ
    have htri := abs_sub_le (N * regVarEst m Z (x n) AhatObs) (N * regVarEst m Z (x n) (Aobs Z)) L
    linarith
  have hmeas := (measureReal_mono (μ := P) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  dsimp only [E₁, E₂, E₃, E₄] at hmeas
  linarith

/-- Proposition 1, plug-in variance convergence
`(card ι) * V̂_A^† →_p cond3LimPopVarAReg hc3` under Mahalanobis rerandomization `remMeasure`. -/
theorem tendsto_remMeasure_card_mul_regVarEst_hat {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (m : ℕ) {n₁ : ℕ → ℕ} {x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)}
    {Y₁ Y₀ : ∀ n, ι n → ℝ} {W₁ W₀ : ∀ n, ι n → Bool}
    (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hc1 : Condition1 W₁ W₀)
    (hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀) (hcent : ∀ n, IsCenteredCovariates (x n))
    (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (remMeasure (n₁ n) (x n) a).real
      {Z | ε ≤ |(Fintype.card (ι n) : ℝ) *
        (regVarEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n)) -
          2 * tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) *
            regCovEst m Z (x n) (obsValue Z (Y₁ n) (Y₀ n))
              (obsValue Z (wReal (W₁ n)) (wReal (W₀ n))) +
          tauHatWaldReg Z (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) ^ 2 *
            regVarEst m Z (x n) (obsValue Z (wReal (W₁ n)) (wReal (W₀ n)))) -
        cond3LimPopVarAReg hc3|}) atTop (𝓝 0) := by
  obtain ⟨hpa, hpa_pos⟩ := tendsto_remEvent_of_cond3 hc3 hK ha hnN hle
  exact tendsto_remMeasure_real_of_creSubsetMeasure n₁ x a hpa_pos hpa _
    (tendsto_creSubsetMeasure_card_mul_regVarEst_hat m hA hc1 hc3 hcent hnN hle hε)

end Proposition1

end Papers.arxiv_2409_13300

end

