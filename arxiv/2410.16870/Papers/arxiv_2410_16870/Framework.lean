module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Khellaf, Aurélien Bellet, Julie Josse,
   "Federated Causal Inference: Multi-Study ATE Estimation beyond Meta-Analysis",
   arXiv:2410.16870 (v1), https://arxiv.org/abs/2410.16870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.PotentialOutcome
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Papers.arxiv_2410_16870.MomentMatrices

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# General Multi-Study RCT Framework, Rank Conditions, and Asymptotic Variance Functionals

This module formalizes Section 2 (`sec:framework`) and the core population, design-matrix, and
asymptotic variance definitions of `arXiv:2410.16870v1`:

1. **Population multi-study RCT identities**: `pooledTreatProb`, `armProb`, `armStudyWeight`,
   law of total probability `prob_treat_eq_pooledTreatProb`, expected sample proportion
   `integral_studyProportion_eq`, linear potential-outcome ATE identities on
   `ProbabilityTheory.avgTreatmentEffect` (`avgTreatmentEffect_linearModel`,
   `avgTreatmentEffect_studyEffectModel`, `globalATE_eq_sum_localATE`).
2. **Sample estimators primitives, design slices, and study-effect basis change**:
   `plugInGFormula` (`def:g-formula`), `diffInMeans`, `localArmDesign`, `pooledArmDesign`,
   `adjustedArmDesign`, `oneHotArmDesign`, invertible linear basis change between reference-study
   dummy coding and one-hot study indicators, and exact study partition identities
   `gramMatrix_pooledArmDesign_eq_sum` and `transpose_mulVec_pooledArmOutcome_eq_sum`.
3. **Full-rank conditions**: `IsLocalFullRank` (Condition 1, `cond:local_large_sample_size`),
   `IsFederatedFullRank` (Condition 2, `cond:federated_large_sample_size`), rank-to-cardinality
   implications, and `IsLocalFullRank.isFederatedFullRank`.
4. **Exact asymptotic variance functionals**: `quadForm`, `aVarLocal`, `aVarPooledHomog`,
   `aVarMetaSW`, `aVarMetaIVW`, `aVarPooledHetero`, `aVarOneShotSWHetero`, `aVarAdjustedPooled`,
   and the exact identity `aVarAdjustedPooled_eq_aVarMetaSW`.

## Main declarations

- `Papers.arxiv_2410_16870.pooledTreatProb`, `Papers.arxiv_2410_16870.armStudyWeight`,
  `Papers.arxiv_2410_16870.prob_treat_eq_pooledTreatProb`,
  `Papers.arxiv_2410_16870.avgTreatmentEffect_linearModel`,
  `Papers.arxiv_2410_16870.avgTreatmentEffect_studyEffectModel`.
- `Papers.arxiv_2410_16870.plugInGFormula`, `Papers.arxiv_2410_16870.diffInMeans`,
  `Papers.arxiv_2410_16870.localArmDesign`, `Papers.arxiv_2410_16870.pooledArmDesign`,
  `Papers.arxiv_2410_16870.adjustedArmDesign`, `Papers.arxiv_2410_16870.oneHotArmDesign`,
  `Papers.arxiv_2410_16870.card_pooledArm_eq_sum_localArm`,
  `Papers.arxiv_2410_16870.card_univ_eq_sum_study`,
  `Papers.arxiv_2410_16870.gramMatrix_pooledArmDesign_eq_sum`,
  `Papers.arxiv_2410_16870.transpose_mulVec_pooledArmOutcome_eq_sum`.
- `Papers.arxiv_2410_16870.IsLocalFullRank`, `Papers.arxiv_2410_16870.IsFederatedFullRank`,
  `Papers.arxiv_2410_16870.IsLocalFullRank.card_le`,
  `Papers.arxiv_2410_16870.IsLocalFullRank.isFederatedFullRank`.
- `Papers.arxiv_2410_16870.aVarLocal`, `Papers.arxiv_2410_16870.aVarPooledHomog`,
  `Papers.arxiv_2410_16870.aVarMetaSW`, `Papers.arxiv_2410_16870.aVarMetaIVW`,
  `Papers.arxiv_2410_16870.aVarPooledHetero`, `Papers.arxiv_2410_16870.aVarOneShotSWHetero`,
  `Papers.arxiv_2410_16870.aVarAdjustedPooled`,
  `Papers.arxiv_2410_16870.aVarAdjustedPooled_eq_aVarMetaSW`.

## Source correspondence

Source: `main_aistats.tex` (`arXiv:2410.16870v1`) and
`appendix.tex`:

- Section 2 (`\label{sec:framework}`, `main_aistats.tex:376-416`): `pooledTreatProb`,
  `plugInGFormula`, `diffInMeans`, `IsLocalFullRank`, `IsFederatedFullRank`.
- Section 3 (`\label{sec:homo}`, `main_aistats.tex:458-516`): `avgTreatmentEffect_linearModel`,
  `aVarLocal`, `aVarPooledHomog`, `aVarMetaSW`,
  `aVarMetaIVW`.
- Section 4 (`\label{sec:hetero}`, `main_aistats.tex:1145-1291`):
  `avgTreatmentEffect_studyEffectModel`, `adjustedArmDesign`,
  `aVarPooledHetero`, `aVarOneShotSWHetero`, `aVarAdjustedPooled`,
  `aVarAdjustedPooled_eq_aVarMetaSW`.
- Appendix B.1.1 (`\label{proof:p_pool_is_weighted_avg_of_pk}`, `appendix.tex:130-131`):
  `prob_treat_eq_pooledTreatProb`, `integral_studyProportion_eq`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide statement notes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_16870

/-! ### 1. Population Multi-Study RCT Identities -/

section PopulationRCT

variable {κ : Type*}

/-- Pooled treatment probability $p = \sum_{k \in \kappa} \rho_k p_k$. -/
def pooledTreatProb [Fintype κ] (ρ p : κ → ℝ) : ℝ :=
  ∑ k : κ, ρ k * p k

lemma pooledTreatProb_def [Fintype κ] (ρ p : κ → ℝ) :
    pooledTreatProb ρ p = ∑ k : κ, ρ k * p k := rfl

/-- Arm-specific treatment probability $p^{(1)} = p$, $p^{(0)} = 1 - p$. -/
def armProb (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

@[simp, grind =] lemma armProb_true (p : ℝ) : armProb p true = p := rfl
@[simp, grind =] lemma armProb_false (p : ℝ) : armProb p false = 1 - p := rfl

lemma pooledTreatProb_pos [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hp : ∀ k, 0 < p k) : 0 < pooledTreatProb ρ p := by
  rw [pooledTreatProb_def]
  exact Finset.sum_pos (fun k _ ↦ mul_pos (hρ k) (hp k)) Finset.univ_nonempty

lemma pooledTreatProb_lt_one [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρsum : ∑ k : κ, ρ k = 1) (hp : ∀ k, p k < 1) :
    pooledTreatProb ρ p < 1 := by
  rw [pooledTreatProb_def, ← hρsum]
  exact Finset.sum_lt_sum (fun k _ ↦ mul_le_of_le_one_right (hρ k).le (hp k).le)
    ⟨Classical.arbitrary κ, Finset.mem_univ _, mul_lt_of_lt_one_right (hρ _) (hp _)⟩

lemma one_sub_pooledTreatProb [Fintype κ] {ρ p : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1) :
    1 - pooledTreatProb ρ p = ∑ k : κ, ρ k * (1 - p k) := by
  have h1 : (1 : ℝ) - pooledTreatProb ρ p = (∑ k : κ, ρ k) - ∑ k : κ, ρ k * p k := by
    rw [hρsum, pooledTreatProb_def]
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

lemma armProb_pooledTreatProb [Fintype κ] {ρ p : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1) (w : Bool) :
    armProb (pooledTreatProb ρ p) w = ∑ k : κ, ρ k * armProb (p k) w := by
  cases w with
  | true => rfl
  | false => exact one_sub_pooledTreatProb hρsum

/-- Posterior study probability given treatment arm $w$:
$\rho_k^{(w)} = \mathbb{P}(H = k \mid W = w) = \frac{\rho_k p_k^{(w)}}{p^{(w)}}$. -/
noncomputable def armStudyWeight [Fintype κ] (ρ p : κ → ℝ) (w : Bool) (k : κ) : ℝ :=
  ρ k * armProb (p k) w / armProb (pooledTreatProb ρ p) w

lemma armStudyWeight_def [Fintype κ] (ρ p : κ → ℝ) (w : Bool) (k : κ) :
    armStudyWeight ρ p w k = ρ k * armProb (p k) w / armProb (pooledTreatProb ρ p) w := rfl

lemma armStudyWeight_pos [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (w : Bool) (k : κ) :
    0 < armStudyWeight ρ p w k := by
  rw [armStudyWeight_def]
  cases w with
  | true => exact div_pos (mul_pos (hρ k) (hp0 k)) (pooledTreatProb_pos hρ hp0)
  | false =>
    exact div_pos (mul_pos (hρ k) (sub_pos.mpr (hp1 k)))
      (sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1))

lemma sum_armStudyWeight [Fintype κ] [Nonempty κ] {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1) (w : Bool) :
    ∑ k : κ, armStudyWeight ρ p w k = 1 := by
  simp_rw [armStudyWeight_def, ← Finset.sum_div, ← armProb_pooledTreatProb hρsum w]
  have hpos : 0 < armProb (pooledTreatProb ρ p) w := by
    cases w with
    | true => exact pooledTreatProb_pos hρ hp0
    | false => exact sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)
  exact div_self hpos.ne'

/-- Law of total probability for pooled treatment assignment (`proof:p_pool_is_weighted_avg_of_pk`):
if `P.real {H = k ∧ W = true} = ρ k * p k`, then `P.real {W = true} = pooledTreatProb ρ p`. -/
theorem prob_treat_eq_pooledTreatProb [Fintype κ] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → κ} {W : Ω → Bool} (hH : ∀ k, MeasurableSet {ω | H ω = k})
    (hW : MeasurableSet {ω | W ω = true}) {ρ p : κ → ℝ}
    (hjoint : ∀ k, P.real {ω | H ω = k ∧ W ω = true} = ρ k * p k) :
    P.real {ω | W ω = true} = pooledTreatProb ρ p := by
  have hunion : {ω | W ω = true} = ⋃ k : κ, {ω | H ω = k ∧ W ω = true} := by
    ext ω; simp
  have hdisj : Pairwise fun k l : κ ↦
      Disjoint {ω | H ω = k ∧ W ω = true} {ω | H ω = l ∧ W ω = true} := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hkl (h1.1.symm.trans h2.1)
  rw [hunion, pooledTreatProb_def]
  have hmeas : ∀ k : κ, MeasurableSet {ω | H ω = k ∧ W ω = true} :=
    fun k ↦ (hH k).inter hW
  rw [Measure.real, measure_iUnion hdisj hmeas, tsum_fintype,
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _)]
  exact Finset.sum_congr rfl fun k _ ↦ hjoint k

/-- Under study membership indicators with `P.real {H_i = k} = ρ k`, the expected sample
proportion $\mathbb{E}[n_k / n]$ equals $\rho_k$ (`proof:p_pool_is_weighted_avg_of_pk`). -/
theorem integral_studyProportion_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ι → Ω → κ}
    (hH : ∀ i k, MeasurableSet {ω | H i ω = k}) {ρ : κ → ℝ}
    (hprob : ∀ i k, P.real {ω | H i ω = k} = ρ k) (k : κ) :
    ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ({ω' | H i ω' = k}.indicator (1 : Ω → ℝ) ω)) ∂P =
      ρ k := by
  have hint : ∀ i : ι, Integrable ({ω' | H i ω' = k}.indicator (1 : Ω → ℝ)) P :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hH i k)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hint i)]
  have hterm : ∀ i : ι, ∫ ω, {ω' | H i ω' = k}.indicator (1 : Ω → ℝ) ω ∂P = ρ k := fun i ↦ by
    rw [integral_indicator_one (hH i k), hprob i k]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- Under linear potential-outcome Model (1)
$Y(w) = c^{(w)} + X \cdot \beta^{(w)} + \varepsilon(w)$ with $\mathbb{E}[\varepsilon(w)] = 0$,
the population ATE equals $(c^{(1)} - c^{(0)}) + \mathbb{E}[X] \cdot (\beta^{(1)} - \beta^{(0)})$
(`eq:tau`). -/
theorem avgTreatmentEffect_linearModel {γ Ω : Type*} [Fintype γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → γ → ℝ} {ε : Bool → Ω → ℝ} {c : Bool → ℝ} {β : Bool → γ → ℝ}
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) P) (hε : ∀ w, Integrable (ε w) P)
    (hε0 : ∀ w, ∫ ω, ε w ω ∂P = 0) :
    avgTreatmentEffect (fun w ω ↦ c w + X ω ⬝ᵥ β w + ε w ω) P =
      augmentVec (fun j ↦ ∫ ω, X ω j ∂P) ⬝ᵥ
        (paramVec (c true) (β true) - paramVec (c false) (β false)) := by
  rw [avgTreatmentEffect_def, paramVec_sub, dotProduct_augmentVec_paramVec]
  have hsub : ∀ ω, (c true + X ω ⬝ᵥ β true + ε true ω) - (c false + X ω ⬝ᵥ β false + ε false ω) =
      ((c true - c false) + (∑ j : γ, X ω j * (β true j - β false j))) +
        (ε true ω - ε false ω) := fun ω ↦ by
    have hdot : X ω ⬝ᵥ β true - X ω ⬝ᵥ β false = ∑ j : γ, X ω j * (β true j - β false j) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  simp_rw [hsub]
  have hint_sum : Integrable (fun ω ↦ ∑ j : γ, X ω j * (β true j - β false j)) P :=
    integrable_finsetSum _ fun j _ ↦ (hX j).mul_const _
  have h1 : Integrable (fun ω ↦ c true - c false + ∑ j : γ, X ω j * (β true j - β false j)) P :=
    (integrable_const _).add hint_sum
  have h2 : Integrable (fun ω ↦ ε true ω - ε false ω) P := (hε true).sub (hε false)
  rw [integral_add h1 h2, integral_add (integrable_const _) hint_sum,
    integral_sub (hε true) (hε false), hε0 true, hε0 false, sub_self, add_zero, integral_const,
    probReal_univ, one_smul, integral_finsetSum _ (fun j _ ↦ (hX j).mul_const _)]
  congr 1
  simp only [dotProduct, Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _

/-- Under study-effects Model (2)
$Y(w) = c^{(w)} + h_{H} + X \cdot \beta^{(w)} + \varepsilon(w)$, the study effects $h_H$ cancel
identically in $Y(1) - Y(0)$, yielding the same ATE formula (`model:model2`). -/
theorem avgTreatmentEffect_studyEffectModel {γ Ω : Type*} [Fintype γ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → κ} {h : κ → ℝ} {X : Ω → γ → ℝ} {ε : Bool → Ω → ℝ}
    {c : Bool → ℝ} {β : Bool → γ → ℝ}
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) P) (hε : ∀ w, Integrable (ε w) P)
    (hε0 : ∀ w, ∫ ω, ε w ω ∂P = 0) :
    avgTreatmentEffect (fun w ω ↦ c w + h (H ω) + X ω ⬝ᵥ β w + ε w ω) P =
      augmentVec (fun j ↦ ∫ ω, X ω j ∂P) ⬝ᵥ
        (paramVec (c true) (β true) - paramVec (c false) (β false)) := by
  have heq : (fun ω ↦ (c true + h (H ω) + X ω ⬝ᵥ β true + ε true ω) -
      (c false + h (H ω) + X ω ⬝ᵥ β false + ε false ω)) =
      (fun ω ↦ (c true + X ω ⬝ᵥ β true + ε true ω) -
        (c false + X ω ⬝ᵥ β false + ε false ω)) := by
    ext ω; ring
  have h1 := avgTreatmentEffect_linearModel (c := c) (β := β) hX hε hε0
  rw [avgTreatmentEffect_def] at h1 ⊢
  rwa [heq]

/-- Decomposition of global ATE into study-weighted local ATEs: $\tau = \sum_k \rho_k \tau_k$. -/
theorem globalATE_eq_sum_localATE [Fintype κ] {γ : Type*} [Fintype γ]
    {ρ : κ → ℝ} (hρsum : ∑ k : κ, ρ k = 1) (μ : κ → γ → ℝ) (c : Bool → ℝ) (β : Bool → γ → ℝ) :
    augmentVec (mixtureMean ρ μ) ⬝ᵥ (paramVec (c true) (β true) - paramVec (c false) (β false)) =
      ∑ k : κ, ρ k * (augmentVec (μ k) ⬝ᵥ
        (paramVec (c true) (β true) - paramVec (c false) (β false))) := by
  rw [paramVec_sub, dotProduct_augmentVec_paramVec]
  simp_rw [dotProduct_augmentVec_paramVec]
  simp only [dotProduct, mixtureMean_apply, Pi.sub_apply]
  have h1 : ∑ k : κ, ρ k * (c true - c false + ∑ j : γ, μ k j * (β true j - β false j)) =
      (∑ k : κ, ρ k) * (c true - c false) +
        ∑ j : γ, (∑ k : κ, ρ k * μ k j) * (β true j - β false j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, hρsum, one_mul]

end PopulationRCT

/-! ### 2. Finite-Sample Estimator Primitives, Design Matrices, and Basis Change -/

section SampleDesignDefs

/-- Plug-in G-formula estimator (`def:g-formula`):
$\hat\tau = \frac{1}{n} \sum_{i=1}^n (\hat\mu_1(X_i) - \hat\mu_0(X_i))$. -/
noncomputable def plugInGFormula {ι γ : Type*} [Fintype ι] (X : ι → γ → ℝ)
    (μHat : Bool → (γ → ℝ) → ℝ) : ℝ :=
  scalarMean fun i ↦ μHat true (X i) - μHat false (X i)

lemma plugInGFormula_def {ι γ : Type*} [Fintype ι] (X : ι → γ → ℝ) (μHat : Bool → (γ → ℝ) → ℝ) :
    plugInGFormula X μHat = scalarMean fun i ↦ μHat true (X i) - μHat false (X i) := rfl

/-- Difference-in-Means estimator on a finite sample:
$\hat\tau_{\mathrm{DM}} = \frac{1}{n^{(1)}} \sum_{i : W_i = 1} Y_i -
\frac{1}{n^{(0)}} \sum_{i : W_i = 0} Y_i$. -/
noncomputable def diffInMeans {ι : Type*} [Fintype ι] (W : ι → Bool) (Y : ι → ℝ) : ℝ :=
  scalarMean (fun i : {i : ι // W i = true} ↦ Y i.1) -
    scalarMean (fun i : {i : ι // W i = false} ↦ Y i.1)

lemma diffInMeans_def {ι : Type*} [Fintype ι] (W : ι → Bool) (Y : ι → ℝ) :
    diffInMeans W Y =
      scalarMean (fun i : {i : ι // W i = true} ↦ Y i.1) -
        scalarMean (fun i : {i : ι // W i = false} ↦ Y i.1) := rfl

/-- Augmented design matrix for study `k` and treatment arm `w`. -/
def localArmDesign {ι κ γ : Type*} (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (k : κ) (w : Bool) :
    Matrix {i : ι // H i = k ∧ W i = w} (Option γ) ℝ :=
  Matrix.of fun i o ↦ augmentVec (X i.1) o

lemma localArmDesign_def {ι κ γ : Type*} (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (k : κ) (w : Bool) :
    localArmDesign H W X k w = Matrix.of fun i o ↦ augmentVec (X i.1) o := rfl

@[simp, grind =]
lemma localArmDesign_apply {ι κ γ : Type*} (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ)
    (k : κ) (w : Bool) (i : {i : ι // H i = k ∧ W i = w}) (o : Option γ) :
    localArmDesign H W X k w i o = augmentVec (X i.1) o := rfl

/-- Augmented design matrix for the pooled sample in treatment arm `w`. -/
def pooledArmDesign {ι γ : Type*} (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    Matrix {i : ι // W i = w} (Option γ) ℝ :=
  Matrix.of fun i o ↦ augmentVec (X i.1) o

lemma pooledArmDesign_def {ι γ : Type*} (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    pooledArmDesign W X w = Matrix.of fun i o ↦ augmentVec (X i.1) o := rfl

@[simp, grind =]
lemma pooledArmDesign_apply {ι γ : Type*} (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool)
    (i : {i : ι // W i = w}) (o : Option γ) :
    pooledArmDesign W X w i o = augmentVec (X i.1) o := rfl

/-- Outcome vector for study `k` and treatment arm `w`. -/
def localArmOutcome {ι κ : Type*} (H : ι → κ) (W : ι → Bool) (Y : ι → ℝ) (k : κ) (w : Bool) :
    {i : ι // H i = k ∧ W i = w} → ℝ :=
  fun i ↦ Y i.1

@[simp, grind =]
lemma localArmOutcome_apply {ι κ : Type*} (H : ι → κ) (W : ι → Bool) (Y : ι → ℝ) (k : κ)
    (w : Bool) (i : {i : ι // H i = k ∧ W i = w}) :
    localArmOutcome H W Y k w i = Y i.1 := rfl

/-- Outcome vector for the pooled sample in treatment arm `w`. -/
def pooledArmOutcome {ι : Type*} (W : ι → Bool) (Y : ι → ℝ) (w : Bool) :
    {i : ι // W i = w} → ℝ :=
  fun i ↦ Y i.1

@[simp, grind =]
lemma pooledArmOutcome_apply {ι : Type*} (W : ι → Bool) (Y : ι → ℝ) (w : Bool)
    (i : {i : ι // W i = w}) :
    pooledArmOutcome W Y w i = Y i.1 := rfl

/-- Reference-study dummy-augmented covariate vector
$\tilde X'_{k,i} = (1, X_{k,i}, H_{k_1,i}, \dots)$ indexed by `Option (γ ⊕ {k : κ // k ≠ k₀})`
(`def:GD_adj`). -/
def adjustedAugmentVec {κ γ : Type*} [DecidableEq κ] (k₀ : κ) (h : κ) (x : γ → ℝ) :
    Option (γ ⊕ {k : κ // k ≠ k₀}) → ℝ
  | none => 1
  | some (Sum.inl j) => x j
  | some (Sum.inr k) => if h = k.1 then 1 else 0

lemma adjustedAugmentVec_def {κ γ : Type*} [DecidableEq κ] (k₀ : κ) (h : κ) (x : γ → ℝ) :
    adjustedAugmentVec k₀ h x = fun o ↦
      match o with
      | none => 1
      | some (Sum.inl j) => x j
      | some (Sum.inr k) => if h = k.1 then 1 else 0 := rfl

/-- Adjusted pooled design matrix with $K - 1$ study membership dummy columns (`def:GD_adj`). -/
def adjustedArmDesign {ι κ γ : Type*} [DecidableEq κ] (k₀ : κ) (H : ι → κ) (W : ι → Bool)
    (X : ι → γ → ℝ) (w : Bool) :
    Matrix {i : ι // W i = w} (Option (γ ⊕ {k : κ // k ≠ k₀})) ℝ :=
  Matrix.of fun i o ↦ adjustedAugmentVec k₀ (H i.1) (X i.1) o

/-- One-hot study + covariate vector `(H_1, ..., H_K, X)` indexed by `κ ⊕ γ`. -/
def oneHotStudyVec {κ γ : Type*} [DecidableEq κ] (h : κ) (x : γ → ℝ) : κ ⊕ γ → ℝ
  | Sum.inl k => if h = k then 1 else 0
  | Sum.inr j => x j

/-- One-hot study + covariate pooled design matrix in arm `w`. -/
def oneHotArmDesign {ι κ γ : Type*} [DecidableEq κ] (H : ι → κ) (W : ι → Bool)
    (X : ι → γ → ℝ) (w : Bool) : Matrix {i : ι // W i = w} (κ ⊕ γ) ℝ :=
  Matrix.of fun i o ↦ oneHotStudyVec (H i.1) (X i.1) o

/-- Linear change-of-basis matrix mapping one-hot parameters `(a_1, ..., a_K, β)` to
reference-study dummy parameters `(a_{k₀}, β, (a_k - a_{k₀})_{k ≠ k₀})`. -/
def oneHotToAdjustedMatrix {κ γ : Type*} [DecidableEq κ] [DecidableEq γ] (k₀ : κ) :
    Matrix (Option (γ ⊕ {k : κ // k ≠ k₀})) (κ ⊕ γ) ℝ :=
  Matrix.of fun o s ↦
    match o, s with
    | none, Sum.inl k => if k = k₀ then 1 else 0
    | none, Sum.inr _ => 0
    | some (Sum.inl _), Sum.inl _ => 0
    | some (Sum.inl j), Sum.inr j' => if j = j' then 1 else 0
    | some (Sum.inr k), Sum.inl k' => if k' = k.1 then 1 else if k' = k₀ then -1 else 0
    | some (Sum.inr _), Sum.inr _ => 0

lemma oneHotToAdjustedMatrix_def {κ γ : Type*} [DecidableEq κ] [DecidableEq γ] (k₀ : κ) :
    oneHotToAdjustedMatrix (γ := γ) k₀ =
      Matrix.of fun o s ↦
        match o, s with
        | none, Sum.inl k => if k = k₀ then 1 else 0
        | none, Sum.inr _ => 0
        | some (Sum.inl _), Sum.inl _ => 0
        | some (Sum.inl j), Sum.inr j' => if j = j' then 1 else 0
        | some (Sum.inr k), Sum.inl k' => if k' = k.1 then 1 else if k' = k₀ then -1 else 0
        | some (Sum.inr _), Sum.inr _ => 0 := rfl

/-- Inverse linear change-of-basis matrix mapping reference-study dummy parameters
`(c, β, (h_k)_{k ≠ k₀})` to one-hot study parameters `(c + h_k, β)`. -/
def adjustedToOneHotMatrix {κ γ : Type*} [DecidableEq κ] [DecidableEq γ] (k₀ : κ) :
    Matrix (κ ⊕ γ) (Option (γ ⊕ {k : κ // k ≠ k₀})) ℝ :=
  Matrix.of fun s o ↦
    match s, o with
    | Sum.inl _, none => 1
    | Sum.inl _, some (Sum.inl _) => 0
    | Sum.inl k, some (Sum.inr k') => if k = k'.1 then 1 else 0
    | Sum.inr _, none => 0
    | Sum.inr j, some (Sum.inl j') => if j = j' then 1 else 0
    | Sum.inr _, some (Sum.inr _) => 0

lemma adjustedToOneHotMatrix_def {κ γ : Type*} [DecidableEq κ] [DecidableEq γ] (k₀ : κ) :
    adjustedToOneHotMatrix (γ := γ) k₀ =
      Matrix.of fun s o ↦
        match s, o with
        | Sum.inl _, none => 1
        | Sum.inl _, some (Sum.inl _) => 0
        | Sum.inl k, some (Sum.inr k') => if k = k'.1 then 1 else 0
        | Sum.inr _, none => 0
        | Sum.inr j, some (Sum.inl j') => if j = j' then 1 else 0
        | Sum.inr _, some (Sum.inr _) => 0 := rfl

lemma oneHotStudyVec_eq_mulVec_adjusted {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (k₀ : κ) (h : κ) (x : γ → ℝ) :
    (adjustedToOneHotMatrix k₀)ᵀ *ᵥ oneHotStudyVec h x = adjustedAugmentVec k₀ h x := by
  ext o
  cases o with
  | none =>
    simp [mulVec, dotProduct, adjustedToOneHotMatrix, oneHotStudyVec, adjustedAugmentVec,
      Fintype.sum_sum_type]
  | some s =>
    cases s with
    | inl j =>
      simp [mulVec, dotProduct, adjustedToOneHotMatrix, oneHotStudyVec, adjustedAugmentVec,
        Fintype.sum_sum_type, eq_comm]
    | inr k =>
      simp [mulVec, dotProduct, adjustedToOneHotMatrix, oneHotStudyVec, adjustedAugmentVec,
        Fintype.sum_sum_type]

lemma oneHotToAdjusted_mul_adjustedToOneHot {κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (k₀ : κ) :
    oneHotToAdjustedMatrix (γ := γ) k₀ * adjustedToOneHotMatrix (γ := γ) k₀ = 1 := by
  ext a b
  cases a with
  | none =>
    cases b with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix, adjustedToOneHotMatrix]
    | some s =>
      cases s with
      | inl _ =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
          adjustedToOneHotMatrix]
      | inr k =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
          adjustedToOneHotMatrix, k.2]
  | some sa =>
    cases sa with
    | inl _ =>
      cases b with
      | none =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
          adjustedToOneHotMatrix]
      | some sb =>
        cases sb with
        | inl _ =>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
            adjustedToOneHotMatrix, Matrix.one_apply]
        | inr _ =>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
            adjustedToOneHotMatrix]
    | inr ka =>
      cases b with
      | none =>
        have hne : ka.1 ≠ k₀ := ka.2
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
          adjustedToOneHotMatrix, Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero,
          add_zero, Matrix.one_apply_ne (by simp : some (Sum.inr ka) ≠ none)]
        have hsplit : ∀ x : κ, (if x = ka.1 then (1 : ℝ) else if x = k₀ then -1 else 0) =
            (if x = ka.1 then 1 else 0) + (if x = k₀ then -1 else 0) := fun x ↦ by
          by_cases h1 : x = ka.1
          · subst h1; simp [hne]
          · simp [h1]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      | some sb =>
        cases sb with
        | inl _ =>
          simp [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
            adjustedToOneHotMatrix]
        | inr kb =>
          have hneb : kb.1 ≠ k₀ := kb.2
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, oneHotToAdjustedMatrix,
            adjustedToOneHotMatrix, Matrix.of_apply, mul_zero, Finset.sum_const_zero, add_zero,
            Matrix.one_apply, Option.some.injEq, Sum.inr.injEq, Subtype.ext_iff]
          have hterm : ∀ x : κ,
              (if x = ka.1 then (1 : ℝ) else if x = k₀ then -1 else 0) *
                (if x = kb.1 then 1 else 0) =
              if x = kb.1 then (if kb.1 = ka.1 then 1 else 0) else 0 := fun x ↦ by
            by_cases hxb : x = kb.1
            · subst hxb; simp [hneb]
            · simp [hxb]
          simp_rw [hterm]
          simp [eq_comm]

lemma adjustedArmDesign_eq_oneHotArmDesign_mul {ι κ γ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype γ] [DecidableEq γ] (k₀ : κ) (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    adjustedArmDesign k₀ H W X w = oneHotArmDesign H W X w * adjustedToOneHotMatrix k₀ := by
  ext i o
  have h := congr_fun (oneHotStudyVec_eq_mulVec_adjusted k₀ (H i.1) (X i.1)) o
  rw [adjustedArmDesign, Matrix.of_apply, ← h, Matrix.mul_apply]
  simp only [mulVec, dotProduct, Matrix.transpose_apply, oneHotArmDesign, Matrix.of_apply,
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end SampleDesignDefs

/-! ### 3. Study Partition Identities and Full-Rank Conditions -/

section PartitionAndRank

private lemma sum_subtype_eq_sum_ite {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℝ) : (∑ i : {i : ι // p i}, f i.1) = ∑ i : ι, if p i then f i else 0 := by
  have h1 : (∑ i : {i : ι // p i}, f i.1) = ∑ i ∈ Finset.univ.filter p, f i := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) (fun i ↦ f i)]
  rw [h1, Finset.sum_filter]

/-- Partitioning a sum over `{i : ι // W i = w}` by study membership `H i = k`. -/
lemma sum_pooledArm_eq_sum_localArm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : ι → κ) (W : ι → Bool) (w : Bool) (f : ι → ℝ) :
    (∑ i : {i : ι // W i = w}, f i.1) =
      ∑ k : κ, ∑ i : {i : ι // H i = k ∧ W i = w}, f i.1 := by
  rw [sum_subtype_eq_sum_ite (fun i ↦ W i = w) f]
  simp_rw [sum_subtype_eq_sum_ite (fun i ↦ H i = _ ∧ W i = w) f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : W i = w <;> simp [hw]

/-- Partitioning a sum over `ι` by study membership `H i = k`. -/
lemma sum_univ_eq_sum_study {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : ι → κ) (f : ι → ℝ) :
    (∑ i : ι, f i) = ∑ k : κ, ∑ i : {i : ι // H i = k}, f i.1 := by
  simp_rw [sum_subtype_eq_sum_ite (fun i ↦ H i = _) f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ by simp

/-- Study arm counts sum to the pooled arm count: $\sum_k n_k^{(w)} = n^{(w)}$. -/
lemma card_pooledArm_eq_sum_localArm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : ι → κ) (W : ι → Bool) (w : Bool) :
    (Fintype.card {i : ι // W i = w} : ℝ) =
      ∑ k : κ, (Fintype.card {i : ι // H i = k ∧ W i = w} : ℝ) := by
  simpa using sum_pooledArm_eq_sum_localArm H W w (fun _ ↦ (1 : ℝ))

/-- Study counts sum to the total sample size: $\sum_k n_k = n$. -/
lemma card_univ_eq_sum_study {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (H : ι → κ) :
    (Fintype.card ι : ℝ) = ∑ k : κ, (Fintype.card {i : ι // H i = k} : ℝ) := by
  simpa using sum_univ_eq_sum_study H (fun _ ↦ (1 : ℝ))

/-- Partition identity: the pooled arm Gram matrix equals the sum of local study arm Gram
matrices, ${X'^{(w)}}^{\mathsf{T}} X'^{(w)} = \sum_{k \in \kappa} {X'_k^{(w)}}^{\mathsf{T}}
X'_k^{(w)}$. -/
theorem gramMatrix_pooledArmDesign_eq_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (w : Bool) :
    gramMatrix (pooledArmDesign W X w) = ∑ k : κ, gramMatrix (localArmDesign H W X k w) := by
  ext a b
  simp only [gramMatrix_apply, Matrix.sum_apply, pooledArmDesign_apply, localArmDesign_apply]
  exact sum_pooledArm_eq_sum_localArm H W w fun i ↦ augmentVec (X i) a * augmentVec (X i) b

/-- Partition identity for the normal-equation right-hand side:
${X'^{(w)}}^{\mathsf{T}} Y^{(w)} = \sum_{k \in \kappa} {X'_k^{(w)}}^{\mathsf{T}} Y_k^{(w)}$. -/
theorem transpose_mulVec_pooledArmOutcome_eq_sum {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) (Y : ι → ℝ) (w : Bool) :
    (pooledArmDesign W X w)ᵀ *ᵥ pooledArmOutcome W Y w =
      ∑ k : κ, (localArmDesign H W X k w)ᵀ *ᵥ localArmOutcome H W Y k w := by
  ext a
  simp only [mulVec, dotProduct, Matrix.transpose_apply, pooledArmDesign_apply,
    localArmDesign_apply, pooledArmOutcome, localArmOutcome, Finset.sum_apply]
  exact sum_pooledArm_eq_sum_localArm H W w fun i ↦ augmentVec (X i) a * Y i

/-- **Condition 1 (Local Full Rank)** (`cond:local_large_sample_size`): for every study `k` and
treatment arm `w`, the local augmented design matrix `localArmDesign H W X k w` has full column
rank (equivalently its Gram matrix is positive definite / invertible). -/
def IsLocalFullRank {ι κ γ : Type*} [Fintype γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) : Prop :=
  ∀ k : κ, ∀ w : Bool, Function.Injective (localArmDesign H W X k w).mulVec

lemma isLocalFullRank_def {ι κ γ : Type*} [Fintype γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) :
    IsLocalFullRank H W X =
      ∀ k : κ, ∀ w : Bool, Function.Injective (localArmDesign H W X k w).mulVec := rfl

lemma isLocalFullRank_iff_posDef {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) :
    IsLocalFullRank H W X ↔ ∀ k : κ, ∀ w : Bool, (gramMatrix (localArmDesign H W X k w)).PosDef :=
  forall₂_congr fun k w ↦ (posDef_gramMatrix_iff_injective (localArmDesign H W X k w)).symm

lemma isLocalFullRank_iff_isUnit_det {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    [DecidableEq γ] (H : ι → κ) (W : ι → Bool) (X : ι → γ → ℝ) :
    IsLocalFullRank H W X ↔
      ∀ k : κ, ∀ w : Bool, IsUnit (gramMatrix (localArmDesign H W X k w)).det :=
  forall₂_congr fun k w ↦ (isUnit_det_gramMatrix_iff_injective (localArmDesign H W X k w)).symm

/-- **Condition 2 (Federated Full Rank)** (`cond:federated_large_sample_size`): for each treatment
arm `w`, the pooled augmented design matrix `pooledArmDesign W X w` has full column rank. -/
def IsFederatedFullRank {ι γ : Type*} [Fintype γ] (W : ι → Bool) (X : ι → γ → ℝ) : Prop :=
  ∀ w : Bool, Function.Injective (pooledArmDesign W X w).mulVec

lemma isFederatedFullRank_def {ι γ : Type*} [Fintype γ] (W : ι → Bool) (X : ι → γ → ℝ) :
    IsFederatedFullRank W X = ∀ w : Bool, Function.Injective (pooledArmDesign W X w).mulVec := rfl

lemma isFederatedFullRank_iff_posDef {ι γ : Type*} [Fintype ι] [Fintype γ]
    (W : ι → Bool) (X : ι → γ → ℝ) :
    IsFederatedFullRank W X ↔ ∀ w : Bool, (gramMatrix (pooledArmDesign W X w)).PosDef :=
  forall_congr' fun w ↦ (posDef_gramMatrix_iff_injective (pooledArmDesign W X w)).symm

lemma isFederatedFullRank_iff_isUnit_det {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (W : ι → Bool) (X : ι → γ → ℝ) :
    IsFederatedFullRank W X ↔ ∀ w : Bool, IsUnit (gramMatrix (pooledArmDesign W X w)).det :=
  forall_congr' fun w ↦ (isUnit_det_gramMatrix_iff_injective (pooledArmDesign W X w)).symm

/-- Local Full Rank implies the sample-size bound $d + 1 \le n_k^{(w)}$ for every study and arm
(`cond:local_large_sample_size`). -/
theorem IsLocalFullRank.card_le {ι κ γ : Type*} [Fintype ι] [DecidableEq κ] [Fintype γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (h : IsLocalFullRank H W X) (k : κ) (w : Bool) :
    Fintype.card (Option γ) ≤ Fintype.card {i : ι // H i = k ∧ W i = w} := by
  have hlin : Function.Injective (Matrix.mulVecLin (localArmDesign H W X k w)) := h k w
  have hle := LinearMap.finrank_le_finrank_of_injective hlin
  simpa [Module.finrank_pi] using hle

/-- Federated Full Rank implies the pooled sample-size bound $d + 1 \le n^{(w)}$ for each arm
(`cond:federated_large_sample_size`). -/
theorem IsFederatedFullRank.card_le {ι γ : Type*} [Fintype ι] [Fintype γ]
    {W : ι → Bool} {X : ι → γ → ℝ} (h : IsFederatedFullRank W X) (w : Bool) :
    Fintype.card (Option γ) ≤ Fintype.card {i : ι // W i = w} := by
  have hlin : Function.Injective (Matrix.mulVecLin (pooledArmDesign W X w)) := h w
  have hle := LinearMap.finrank_le_finrank_of_injective hlin
  simpa [Module.finrank_pi] using hle

/-- Local Full Rank (Condition 1) implies every local study arm is nonempty ($n_k^{(w)} > 0$). -/
theorem IsLocalFullRank.nonempty_localArm {ι κ γ : Type*} [Finite ι] [Fintype γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (h : IsLocalFullRank H W X) (k : κ) (w : Bool) :
    Nonempty {i : ι // H i = k ∧ W i = w} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hpos : 0 < Fintype.card {i : ι // H i = k ∧ W i = w} :=
    lt_of_lt_of_le Fintype.card_pos (h.card_le k w)
  exact Fintype.card_pos_iff.mp hpos

/-- Local Full Rank implies every study is nonempty ($n_k > 0$). -/
theorem IsLocalFullRank.nonempty_study {ι κ γ : Type*} [Finite ι] [Fintype γ]
    {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (h : IsLocalFullRank H W X) (k : κ) :
    Nonempty {i : ι // H i = k} := by
  obtain ⟨⟨i, hik, _⟩⟩ := h.nonempty_localArm k true
  exact ⟨⟨i, hik⟩⟩

/-- Local Full Rank implies Federated Full Rank when there is at least one study (`[Nonempty κ]`).
-/
theorem IsLocalFullRank.isFederatedFullRank {ι κ γ : Type*} [Finite ι] [Finite κ] [Nonempty κ]
    [Fintype γ] {H : ι → κ} {W : ι → Bool} {X : ι → γ → ℝ} (h : IsLocalFullRank H W X) :
    IsFederatedFullRank W X := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  rw [isFederatedFullRank_iff_posDef]
  rw [isLocalFullRank_iff_posDef] at h
  intro w
  rw [gramMatrix_pooledArmDesign_eq_sum H W X w]
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  exact (h k₀ w).add_posSemidef <| posSemidef_finset_sum fun k _ ↦ (h k w).posSemidef

end PartitionAndRank

/-! ### 4. Exact Asymptotic Variance Functionals -/

section AsymptoticVarianceFunctionals

variable {κ γ : Type*}

/-- Mahalanobis squared norm $\|v\|_S^2 = v^{\mathsf{T}} S v$. -/
def quadForm [Fintype γ] (S : Matrix γ γ ℝ) (v : γ → ℝ) : ℝ :=
  v ⬝ᵥ (S *ᵥ v)

lemma quadForm_def [Fintype γ] (S : Matrix γ γ ℝ) (v : γ → ℝ) : quadForm S v = v ⬝ᵥ (S *ᵥ v) := rfl

lemma quadForm_nonneg [Fintype γ] {S : Matrix γ γ ℝ} (hS : S.PosSemidef) (v : γ → ℝ) :
    0 ≤ quadForm S v := by
  simpa [quadForm_def, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 v

/-- Local ATE asymptotic variance ($n_k$-scaled Gaussian limit variance in `eq:avar_local`):
$V_{\mathrm{local}}(\sigma, p_k, S_k, \Delta\beta) = \frac{\sigma^2}{p_k(1-p_k)} +
\|\Delta\beta\|_{S_k}^2$. -/
noncomputable def aVarLocal [Fintype γ] (σ p_k : ℝ) (S_k : Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  σ ^ 2 / (p_k * (1 - p_k)) + quadForm S_k dβ

lemma aVarLocal_def [Fintype γ] (σ p_k : ℝ) (S_k : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarLocal σ p_k S_k dβ = σ ^ 2 / (p_k * (1 - p_k)) + quadForm S_k dβ := rfl

/-- Homogeneous pooled / federated asymptotic variance ($n$-scaled Gaussian limit variance in
`eq:asymp_ols` and `tab:taus_var`):
$V_{\mathrm{pool}}^{\mathrm{hom}}(\sigma, p, S, \Delta\beta) =
\frac{\sigma^2}{p(1-p)} + \|\Delta\beta\|_S^2$. -/
noncomputable def aVarPooledHomog [Fintype γ] (σ p : ℝ) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  σ ^ 2 / (p * (1 - p)) + quadForm S dβ

lemma aVarPooledHomog_def [Fintype γ] (σ p : ℝ) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarPooledHomog σ p S dβ = σ ^ 2 / (p * (1 - p)) + quadForm S dβ := rfl

/-- Meta-SW asymptotic variance ($n$-scaled Gaussian limit variance in `tab:taus_var` and
`proof:meta_sw_diff_means`):
$V_{\mathrm{Meta\text{-}SW}} = \sigma^2 \sum_{k \in \kappa} \frac{\rho_k}{p_k(1-p_k)} +
\|\Delta\beta\|_{S_{\mathrm{total}}}^2$. -/
noncomputable def aVarMetaSW [Fintype κ] [Fintype γ] (σ : ℝ) (ρ p : κ → ℝ)
    (S_total : Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  σ ^ 2 * (∑ k : κ, ρ k / (p k * (1 - p k))) + quadForm S_total dβ

lemma aVarMetaSW_def [Fintype κ] [Fintype γ] (σ : ℝ) (ρ p : κ → ℝ)
    (S_total : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarMetaSW σ ρ p S_total dβ =
      σ ^ 2 * (∑ k : κ, ρ k / (p k * (1 - p k))) + quadForm S_total dβ := rfl

/-- Meta-IVW asymptotic variance ($n$-scaled Gaussian limit variance in `appendix.tex:498`,
`533`, `645`):
$V_{\mathrm{Meta\text{-}IVW}} = \left(\sum_{k \in \kappa}
\frac{\rho_k}{\sigma^2 / (p_k(1-p_k)) + \|\Delta\beta\|_S^2}\right)^{-1}$. -/
noncomputable def aVarMetaIVW [Fintype κ] [Fintype γ] (σ : ℝ) (ρ p : κ → ℝ)
    (S : Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  (∑ k : κ, ρ k / aVarLocal σ (p k) S dβ)⁻¹

lemma aVarMetaIVW_def [Fintype κ] [Fintype γ] (σ : ℝ) (ρ p : κ → ℝ)
    (S : Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarMetaIVW σ ρ p S dβ = (∑ k : κ, ρ k / aVarLocal σ (p k) S dβ)⁻¹ := rfl

/-- Exact pooled / 1S-IVW / GD asymptotic variance under covariate distributional shift
(`graph:diff_distribs`, $n$-scaled Gaussian limit variance):
$$V_{\mathrm{pool}}^{\mathrm{het}} =
  \frac{\sigma^2}{p} \bar x^{\mathsf{T}} (A^{(1)})^{-1} \bar x +
  \frac{\sigma^2}{1 - p} \bar x^{\mathsf{T}} (A^{(0)})^{-1} \bar x +
  \|\Delta\beta\|_{S_{\mathrm{total}}}^2.$$ -/
noncomputable def aVarPooledHetero [Fintype κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) (ρ p : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  let xbar := augmentVec (mixtureMean ρ μ)
  let A1 := ∑ k : κ, armStudyWeight ρ p true k • augmentedSecondMomentMatrix (μ k) (S k)
  let A0 := ∑ k : κ, armStudyWeight ρ p false k • augmentedSecondMomentMatrix (μ k) (S k)
  (σ ^ 2 / pooledTreatProb ρ p) * (xbar ⬝ᵥ (A1⁻¹ *ᵥ xbar)) +
    (σ ^ 2 / (1 - pooledTreatProb ρ p)) * (xbar ⬝ᵥ (A0⁻¹ *ᵥ xbar)) +
    quadForm (mixtureCov ρ μ S) dβ

lemma aVarPooledHetero_def [Fintype κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) (ρ p : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarPooledHetero σ ρ p μ S dβ =
      (σ ^ 2 / pooledTreatProb ρ p) *
        (augmentVec (mixtureMean ρ μ) ⬝ᵥ
          ((∑ k : κ, armStudyWeight ρ p true k •
            augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ augmentVec (mixtureMean ρ μ))) +
      (σ ^ 2 / (1 - pooledTreatProb ρ p)) *
        (augmentVec (mixtureMean ρ μ) ⬝ᵥ
          ((∑ k : κ, armStudyWeight ρ p false k •
            augmentedSecondMomentMatrix (μ k) (S k))⁻¹ *ᵥ augmentVec (mixtureMean ρ μ))) +
      quadForm (mixtureCov ρ μ S) dβ := rfl

/-- Exact One-Shot SW asymptotic variance under covariate distributional shift
(`graph:diff_distribs`, $n$-scaled Gaussian limit variance):
$$V_{\mathrm{1S\text{-}SW}}^{\mathrm{het}} =
  \frac{\sigma^2}{p} \bar x^{\mathsf{T}} \Big(\sum_k \rho_k^{(1)} A_k^{-1}\Big) \bar x +
  \frac{\sigma^2}{1 - p} \bar x^{\mathsf{T}} \Big(\sum_k \rho_k^{(0)} A_k^{-1}\Big) \bar x +
  \|\Delta\beta\|_{S_{\mathrm{total}}}^2.$$ -/
noncomputable def aVarOneShotSWHetero [Fintype κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) (ρ p : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  let xbar := augmentVec (mixtureMean ρ μ)
  let M1 := ∑ k : κ, armStudyWeight ρ p true k • (augmentedSecondMomentMatrix (μ k) (S k))⁻¹
  let M0 := ∑ k : κ, armStudyWeight ρ p false k • (augmentedSecondMomentMatrix (μ k) (S k))⁻¹
  (σ ^ 2 / pooledTreatProb ρ p) * (xbar ⬝ᵥ (M1 *ᵥ xbar)) +
    (σ ^ 2 / (1 - pooledTreatProb ρ p)) * (xbar ⬝ᵥ (M0 *ᵥ xbar)) +
    quadForm (mixtureCov ρ μ S) dβ

lemma aVarOneShotSWHetero_def [Fintype κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) (ρ p : κ → ℝ) (μ : κ → γ → ℝ) (S : κ → Matrix γ γ ℝ) (dβ : γ → ℝ) :
    aVarOneShotSWHetero σ ρ p μ S dβ =
      (σ ^ 2 / pooledTreatProb ρ p) *
        (augmentVec (mixtureMean ρ μ) ⬝ᵥ
          ((∑ k : κ, armStudyWeight ρ p true k •
            (augmentedSecondMomentMatrix (μ k) (S k))⁻¹) *ᵥ augmentVec (mixtureMean ρ μ))) +
      (σ ^ 2 / (1 - pooledTreatProb ρ p)) *
        (augmentVec (mixtureMean ρ μ) ⬝ᵥ
          ((∑ k : κ, armStudyWeight ρ p false k •
            (augmentedSecondMomentMatrix (μ k) (S k))⁻¹) *ᵥ augmentVec (mixtureMean ρ μ))) +
      quadForm (mixtureCov ρ μ S) dβ := rfl

/-- Exact asymptotic variance of the study-effect adjusted Pooled / GD estimator under Model (2)
(`graph:diff_intercepts`, $X \perp\!\!\!\perp H$). -/
noncomputable def aVarAdjustedPooled [Fintype κ] [DecidableEq κ] [Fintype γ] [DecidableEq γ]
    (σ : ℝ) (ρ p : κ → ℝ) (μ : γ → ℝ) (S : Matrix γ γ ℝ) (dβ : γ → ℝ) : ℝ :=
  let v := Sum.elim ρ μ
  let A1 := studyOneHotSecondMoment (armStudyWeight ρ p true) μ S
  let A0 := studyOneHotSecondMoment (armStudyWeight ρ p false) μ S
  (σ ^ 2 / pooledTreatProb ρ p) * (v ⬝ᵥ (A1⁻¹ *ᵥ v)) +
    (σ ^ 2 / (1 - pooledTreatProb ρ p)) * (v ⬝ᵥ (A0⁻¹ *ᵥ v)) +
    quadForm S dβ

/-- Under Model (2) (`graph:diff_intercepts`, $X \perp\!\!\!\perp H$), the exact asymptotic variance
of the adjusted Pooled / GD estimator equals `aVarMetaSW`:
$$V_{\mathrm{pool}\circ} = \sigma^2 \sum_{k \in \kappa} \frac{\rho_k}{p_k(1-p_k)} +
\|\Delta\beta\|_S^2.$$ -/
theorem aVarAdjustedPooled_eq_aVarMetaSW [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype γ] [DecidableEq γ] (σ : ℝ) {ρ p : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρsum : ∑ k : κ, ρ k = 1) (hp0 : ∀ k, 0 < p k) (hp1 : ∀ k, p k < 1)
    (μ : γ → ℝ) {S : Matrix γ γ ℝ} (hS : S.PosDef) (dβ : γ → ℝ) :
    aVarAdjustedPooled σ ρ p μ S dβ = aVarMetaSW σ ρ p S dβ := by
  dsimp only [aVarAdjustedPooled]
  rw [dotProduct_studyOneHotSecondMoment_inv hρsum
        (armStudyWeight_pos hρ hρsum hp0 hp1 true)
        (sum_armStudyWeight hρ hρsum hp0 hp1 true) μ hS,
      dotProduct_studyOneHotSecondMoment_inv hρsum
        (armStudyWeight_pos hρ hρsum hp0 hp1 false)
        (sum_armStudyWeight hρ hρsum hp0 hp1 false) μ hS,
      aVarMetaSW_def]
  have hp_pos : 0 < pooledTreatProb ρ p := pooledTreatProb_pos hρ hp0
  have h1p_pos : 0 < 1 - pooledTreatProb ρ p := sub_pos.mpr (pooledTreatProb_lt_one hρ hρsum hp1)
  have h1 : (σ ^ 2 / pooledTreatProb ρ p) * ∑ k : κ, (ρ k) ^ 2 / armStudyWeight ρ p true k =
      σ ^ 2 * ∑ k : κ, ρ k / p k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [armStudyWeight_def, armProb_true, armProb_true]
    have hρk : ρ k ≠ 0 := (hρ k).ne'
    have hpk : p k ≠ 0 := (hp0 k).ne'
    have hpp : pooledTreatProb ρ p ≠ 0 := hp_pos.ne'
    field_simp [hρk, hpk, hpp]
  have h0 : (σ ^ 2 / (1 - pooledTreatProb ρ p)) *
      ∑ k : κ, (ρ k) ^ 2 / armStudyWeight ρ p false k =
      σ ^ 2 * ∑ k : κ, ρ k / (1 - p k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [armStudyWeight_def, armProb_false, armProb_false]
    have hρk : ρ k ≠ 0 := (hρ k).ne'
    have h1pk : 1 - p k ≠ 0 := (sub_pos.mpr (hp1 k)).ne'
    have h1pp : 1 - pooledTreatProb ρ p ≠ 0 := h1p_pos.ne'
    field_simp [hρk, h1pk, h1pp]
  rw [h1, h0, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpk : p k ≠ 0 := (hp0 k).ne'
  have h1pk : 1 - p k ≠ 0 := (sub_pos.mpr (hp1 k)).ne'
  field_simp [hpk, h1pk]
  ring

end AsymptoticVarianceFunctionals

end Papers.arxiv_2410_16870
