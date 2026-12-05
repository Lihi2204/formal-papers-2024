module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19143.Defs
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Lemiesz's Weighted Cardinality Estimator (§3.1)

Formalization of Algorithm 1 (`alg:Lemiesz`) and the distributional, expectation, and variance
results for Lemiesz's method in Section 3.1 of `arXiv:2406.19143`.

## Main definitions

* `Papers.arxiv_2406_19143.lemieszRegWithTop`, `Papers.arxiv_2406_19143.lemieszReg`:
  single-register state of Algorithm 1 initialized at `+∞` and updated via `R[j] ← min(R[j], r_j)`.
* `Papers.arxiv_2406_19143.lemieszSum`, `Papers.arxiv_2406_19143.lemieszEstimator`:
  register sum $G_m = \sum_{j=1}^m R^{(t)}[j]$ and estimator $\hat{C}^{(t)} = (m - 1) / G_m$
  (eq. `eq:est1`).

## Main results

* `lemieszRegWithTop_eq_inf'`: exact duplicate-invariance identity
  $R^{(t)}[j] = \min_{x \in N_\Pi^{(t)}} r_j(x)$.
* `lemieszReg_hasLaw_expMeasure`: each register follows $\mathrm{Exp}(C^{(t)})$.
* `lemieszSum_hasLaw_gammaMeasure`, `lemieszInvSum_hasLaw_inverseGammaMeasure`:
  $G_m \sim \Gamma(m, C^{(t)})$ and $1 / G_m \sim \Gamma^{-1}(m, C^{(t)})$.
* `lemieszInvSum_expectation`, `lemieszInvSum_variance`: exact moments of $1 / G_m$.
* `lemieszEstimator_unbiased`, `lemieszEstimator_rel_variance`, `lemieszEstimator_rrmse`:
  unbiasedness ($m \ge 2$), relative variance $1 / (m - 2)$ ($m \ge 3$), and RRMSE.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_19143

/-! ### Algorithm 1: Deterministic Register Update and Duplicate Invariance -/

section Algorithm1

variable {α : Type*}

/-- Single-register trajectory of Lemiesz's Algorithm 1 (`alg:Lemiesz`), initialized at `+∞` (`⊤`)
and updated on arrival `stream t` via `R ← min(R, -ln(h(x))/w(x))`. -/
def lemieszRegWithTop (stream : ℕ → α) (w : α → ℝ) (h : α → ℝ) : ℕ → WithTop ℝ
  | 0 => ⊤
  | t + 1 =>
      min (lemieszRegWithTop stream w h t)
        (expFromUniform (w (stream t)) (h (stream t)) : WithTop ℝ)

/-- Real-valued single register of Lemiesz's method after `t > 0` arrivals:
$\min_{x \in N_\Pi^{(t)}} (-\ln h(x) / w(x))$. -/
def lemieszReg [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) (h : α → ℝ)
    {t : ℕ} (ht : 0 < t) : ℝ :=
  (distinctElements stream t).inf' (distinctElements_nonempty_of_pos stream ht)
    (fun x ↦ expFromUniform (w x) (h x))

/-- Algorithm 1's iterative minimum register equals the minimum over distinct elements
$N_\Pi^{(t)}$ (§3.1, duplicate invariance). -/
theorem lemieszRegWithTop_eq_inf' [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) (h : α → ℝ)
    {t : ℕ} (ht : 0 < t) :
    lemieszRegWithTop stream w h t = (lemieszReg stream w h ht : WithTop ℝ) := by
  induction t with
  | zero => exact absurd ht (Nat.lt_irrefl 0)
  | succ t ih =>
    cases t with
    | zero =>
      have hne : distinctElements stream 1 = {stream 0} := by
        rw [distinctElements_succ, distinctElements_zero]
        rfl
      simp [lemieszRegWithTop, lemieszReg, hne]
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      rw [lemieszRegWithTop, ih hk, ← WithTop.coe_min]
      congr 1
      unfold lemieszReg
      have hsucc : distinctElements stream (k + 2) =
          insert (stream (k + 1)) (distinctElements stream (k + 1)) :=
        distinctElements_succ stream (k + 1)
      have hinf_insert :
          (distinctElements stream (k + 2)).inf'
            (distinctElements_nonempty_of_pos stream (Nat.succ_pos (k + 1)))
            (fun x ↦ expFromUniform (w x) (h x)) =
          min (expFromUniform (w (stream (k + 1))) (h (stream (k + 1))))
            ((distinctElements stream (k + 1)).inf'
              (distinctElements_nonempty_of_pos stream hk)
              (fun x ↦ expFromUniform (w x) (h x))) := by
        simp_rw [hsucc]
        exact Finset.inf'_insert (distinctElements_nonempty_of_pos stream hk)
          (fun x ↦ expFromUniform (w x) (h x))
      rw [hinf_insert, min_comm]

/-- Each register $R^{(t)}[j]$ of Lemiesz's method follows $\mathrm{Exp}(C^{(t)})$ (§3.1). -/
theorem lemieszReg_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DecidableEq α]
    (stream : ℕ → α) {w : α → ℝ} {h : α → Ω → ℝ} {t : ℕ} (ht : 0 < t)
    (hw : ∀ x ∈ distinctElements stream t, 0 < w x)
    (hindep : iIndepFun h P)
    (hlaw : ∀ x ∈ distinctElements stream t,
      HasLaw (h x) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ lemieszReg stream w (fun x ↦ h x ω) ht)
      (expMeasure (weightedCardinality stream w t)) P := by
  rw [weightedCardinality_eq_sum]
  have hind_exp : iIndepFun (fun x ω ↦ expFromUniform (w x) (h x ω)) P :=
    hindep.comp (fun x ↦ expFromUniform (w x)) (fun x ↦ measurable_expFromUniform (w x))
  have hlaw_exp : ∀ x ∈ distinctElements stream t,
      HasLaw (fun ω ↦ expFromUniform (w x) (h x ω)) (expMeasure (w x)) P :=
    fun x hx ↦ hasLaw_expFromUniform_of_uniformMeasure (hw x hx) (hlaw x hx)
  exact hasLaw_inf'_expMeasure_of_iIndepFun hind_exp
    (distinctElements_nonempty_of_pos stream ht) hw hlaw_exp

end Algorithm1

/-! ### Sum of Registers, Inverse Gamma Law, and Estimator Moments (§3.1) -/

section Estimator

/-- Summation variable $G_m = \sum_{j=1}^m R[j]$ of Lemiesz's sketch (§3.1). -/
def lemieszSum {m : ℕ} (R : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, R j

/-- Lemiesz's weighted cardinality estimator $\hat{C} = (m - 1) / \sum_{j=1}^m R[j]$
(§3.1, eq. `eq:est1`). -/
def lemieszEstimator (m : ℕ) (R : Fin m → ℝ) : ℝ :=
  ((m : ℝ) - 1) / lemieszSum R

/-- The register sum $G_m = \sum_{j=1}^m R[j]$ follows $\Gamma(m, C)$ (§3.1). -/
theorem lemieszSum_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    HasLaw (fun ω ↦ lemieszSum (fun j ↦ R j ω)) (gammaMeasure m C) P := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlaw_g : ∀ j ∈ (Finset.univ : Finset (Fin m)), HasLaw (R j) (gammaMeasure 1 C) P := by
    intro j _
    simpa only [expMeasure_eq_gammaMeasure_one] using hlaw j
  have hsum := hindep.hasLaw_sum_gammaMeasure (s := (Finset.univ : Finset (Fin m)))
    hC Finset.univ_nonempty (fun _ _ ↦ zero_lt_one) hlaw_g
  simpa only [lemieszSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] using hsum

/-- The reciprocal sum $1 / G_m$ follows the inverse-gamma distribution $\Gamma^{-1}(m, C)$
(§3.1). -/
theorem lemieszInvSum_hasLaw_inverseGammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    HasLaw (fun ω ↦ (lemieszSum (fun j ↦ R j ω))⁻¹)
      (TauCeti.Probability.inverseGammaMeasure m C) P := by
  have hsum := lemieszSum_hasLaw_gammaMeasure hm hC hindep hlaw
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨measurable_inv.comp_aemeasurable hsum.aemeasurable, ?_⟩
  change Measure.map (Inv.inv ∘ fun ω ↦ lemieszSum (fun j ↦ R j ω)) P = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_inv.aemeasurable hsum.aemeasurable,
    hsum.map_eq, TauCeti.Probability.inverseGammaMeasure_of_pos hm_pos hC]

/-- Expectation of $1 / G_m$: $\mathbb{E}[1 / G_m] = C / (m - 1)$ for $m \ge 2$ (§3.1). -/
theorem lemieszInvSum_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    ∫ ω, (lemieszSum (fun j ↦ R j ω))⁻¹ ∂P = C / ((m : ℝ) - 1) := by
  have hm_pos : 0 < m := by omega
  have hinv := lemieszInvSum_hasLaw_inverseGammaMeasure hm_pos hC hindep hlaw
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have heq : ∫ ω, (lemieszSum (fun j ↦ R j ω))⁻¹ ∂P =
      ∫ x, x ∂TauCeti.Probability.inverseGammaMeasure m C := by
    rw [← hinv.map_eq]
    exact (integral_map hinv.aemeasurable (f := id) aestronglyMeasurable_id).symm
  rw [heq]
  exact TauCeti.Probability.integral_id_inverseGammaMeasure hC hm1

/-- Variance of $1 / G_m$: $\mathrm{Var}[1 / G_m] = C^2 / ((m - 2)(m - 1)^2)$ for $m \ge 3$
(§3.1). -/
theorem lemieszInvSum_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 3 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    variance (fun ω ↦ (lemieszSum (fun j ↦ R j ω))⁻¹) P =
      C ^ 2 / (((m : ℝ) - 2) * ((m : ℝ) - 1) ^ 2) := by
  have hm_pos : 0 < m := by omega
  have hinv := lemieszInvSum_hasLaw_inverseGammaMeasure hm_pos hC hindep hlaw
  have hm2 : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
  have hvar : variance (fun ω ↦ (lemieszSum (fun j ↦ R j ω))⁻¹) P =
      variance id (TauCeti.Probability.inverseGammaMeasure m C) := by
    rw [← hinv.map_eq, variance_map aemeasurable_id hinv.aemeasurable]
    rfl
  rw [hvar, TauCeti.Probability.variance_id_inverseGammaMeasure hC hm2]
  ring

/-- Lemiesz's estimator $\hat{C} = (m - 1) / \sum_{j=1}^m R[j]$ is unbiased for $m \ge 2$
(§3.1, eq. `eq:est1`). -/
theorem lemieszEstimator_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    ∫ ω, lemieszEstimator m (fun j ↦ R j ω) ∂P = C := by
  have hfn : (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω)) =
      fun ω ↦ ((m : ℝ) - 1) * (lemieszSum (fun j ↦ R j ω))⁻¹ := by
    ext ω; simp [lemieszEstimator, div_eq_mul_inv]
  rw [hfn, integral_const_mul, lemieszInvSum_expectation hm hC hindep hlaw]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith
  field_simp [hm1]

/-- Normalized variance of Lemiesz's estimator:
$\mathrm{Var}[\hat{C} / C] = 1 / (m - 2)$ for $m \ge 3$ (§3.1). -/
theorem lemieszEstimator_rel_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 3 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    variance (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω) / C) P = 1 / ((m : ℝ) - 2) := by
  have hfn : (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω) / C) =
      fun ω ↦ (((m : ℝ) - 1) / C) * (lemieszSum (fun j ↦ R j ω))⁻¹ := by
    ext ω; simp [lemieszEstimator]; ring
  rw [hfn, variance_const_mul, lemieszInvSum_variance hm hC hindep hlaw]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    linarith
  have hm2 : (m : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
    linarith
  have hC0 : C ≠ 0 := hC.ne'
  field_simp [hm1, hm2, hC0]

/-- Square-integrability of Lemiesz's estimator for $m \ge 3$. -/
theorem lemieszEstimator_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 3 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    MemLp (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω)) 2 P := by
  have hm_pos : 0 < m := by omega
  have hinv := lemieszInvSum_hasLaw_inverseGammaMeasure hm_pos hC hindep hlaw
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm2 : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.inverseGammaMeasure m C) :=
    (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff hm_r hC 2).mpr (by simpa using hm2)
  have hmem_id : MemLp id 2 (TauCeti.Probability.inverseGammaMeasure m C) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using hsq
  have hmem_inv : MemLp (fun ω ↦ (lemieszSum (fun j ↦ R j ω))⁻¹) 2 P := by
    rw [← hinv.map_eq] at hmem_id
    exact (memLp_map_measure_iff hmem_id.aestronglyMeasurable hinv.aemeasurable).mp hmem_id
  have hfn : (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω)) =
      fun ω ↦ (((m : ℝ) - 1) : ℝ) • (lemieszSum (fun j ↦ R j ω))⁻¹ := by
    ext ω; simp [lemieszEstimator, div_eq_mul_inv]
  rw [hfn]
  exact hmem_inv.const_smul (((m : ℝ) - 1) : ℝ)

/-- Relative Root Mean Square Error of Lemiesz's estimator:
$\mathrm{RRMSE}(\hat{C}) = 1 / \sqrt{m - 2}$ for $m \ge 3$ (§3.1, §5.3). -/
theorem lemieszEstimator_rrmse {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 3 ≤ m) {C : ℝ} (hC : 0 < C)
    {R : Fin m → Ω → ℝ} (hindep : iIndepFun R P)
    (hlaw : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    rrmse P (fun ω ↦ lemieszEstimator m (fun j ↦ R j ω)) C = 1 / Real.sqrt ((m : ℝ) - 2) := by
  have hm2 : 2 ≤ m := by omega
  rw [rrmse_eq_sqrt_variance_div_target hC
    (lemieszEstimator_memLp_two hm hC hindep hlaw)
    (lemieszEstimator_unbiased hm2 hC hindep hlaw),
    lemieszEstimator_rel_variance hm hC hindep hlaw,
    Real.sqrt_div zero_le_one, Real.sqrt_one]

end Estimator

end Papers.arxiv_2406_19143
