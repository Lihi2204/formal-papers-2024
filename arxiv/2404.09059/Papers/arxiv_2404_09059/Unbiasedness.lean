module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Rayanne A. Luke, Anthony
   J. Kearsley, "Prevalence estimation methods for time-dependent antibody kinetics of infected
   and vaccinated individuals: a graph-theoretic approach", arXiv:2404.09059 (v1),
   https://arxiv.org/abs/2404.09059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09059.Defs
public import Papers.arxiv_2404_09059.ProbabilityModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Unbiasedness of Prevalence and Transition Probability Estimators

Formalization of Appendix A (`sec:unbiased`, Eqs. `eq:unbiasedQ`--(A5)) and Section 4.4 /
Appendix B (`sec:tran_est` and `sec:unbiased_trans`, Eqs. `eq:tranProbEst0`--`eq:tranProbH4` and
(B1)--(B5), including `eq:unbiasedTranProb0` and `eq:unbiasedTranProbT`) of `arXiv:2404.09059v1`:
unbiasedness of Monte Carlo subdomain
probability estimators, recursive $2 \times 2$ incidence and prevalence estimators, and recursive
$3 \times 3$ multi-step transition probability estimators under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.09059».integrable_mcSubdomainEst`,
  `Papers.«arxiv-2404.09059».integral_mcSubdomainEst_eq`,
  `Papers.«arxiv-2404.09059».integral_mcSubdomainEst_measDensity`: integrability and unbiasedness
  of Monte Carlo subdomain probability estimators $\hat{Q}_D(T)$.
- `Papers.«arxiv-2404.09059».sampleMeasVec`: random subdomain measurement vector
  $\hat{\mathbf{Q}}(t) = [\hat{Q}_{D_1}(t), \hat{Q}_{D_2}(t)]^T$.
- `Papers.«arxiv-2404.09059».integral_estIncVec_eq`,
  `Papers.«arxiv-2404.09059».integral_estPrevVec_eq`,
  `Papers.«arxiv-2404.09059».integral_estNaivePrev_eq`: unbiasedness of the recursive incidence
  and cumulative prevalence estimators $\hat{\mathbf{f}}(k)$, $\hat{\mathbf{q}}(T)$, and
  $\hat{q}_N(T)$.
- `Papers.«arxiv-2404.09059».transSystemMat3`, `Papers.«arxiv-2404.09059».estTransLinear3`,
  `Papers.«arxiv-2404.09059».estTransCum21`, `Papers.«arxiv-2404.09059».estTransCum41`:
  $3 \times 3$ linear system and recursive transition-matrix estimators.
- `Papers.«arxiv-2404.09059».integral_estTransLinear3_eq`,
  `Papers.«arxiv-2404.09059».integral_estTransCum21_eq`,
  `Papers.«arxiv-2404.09059».integral_estTransCum41_eq`: unbiasedness of the recursive
  transition probability matrix entry estimators.

## Source correspondence

- `main.tex`, Section 4.4 (`sec:tran_est`,
  Eqs. `eq:tranProbEst0`--`eq:tranProbH4`), Appendix A (`sec:unbiased`,
  Eqs. `eq:unbiasedQ`--(A5)), and Appendix B (`sec:unbiased_trans`,
  Eqs. (B1)--(B5), including `eq:unbiasedTranProb0` and `eq:unbiasedTranProbT`).
-/

public section

namespace Papers.arxiv_2404_09059

open MeasureTheory Finset
open scoped Matrix

private lemma measurable_sum_range {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ t < n, Measurable (f t)) :
    Measurable (fun r ↦ ∑ t ∈ range n, f t r) := by
  induction n with
  | zero => simp [measurable_const]
  | succ n ih =>
    have heq : (fun r ↦ ∑ t ∈ range (n + 1), f t r) =
        fun r ↦ (∑ t ∈ range n, f t r) + f n r :=
      funext fun r ↦ sum_range_succ _ n
    rw [heq]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf n (Nat.lt_succ_self n))

private lemma integrable_finset_sum {Ξ ι : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    (s : Finset ι) {f : ι → Ξ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum {Ξ ι : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    (s : Finset ι) {f : ι → Ξ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      rw [Finset.sum_insert ha]
    rw [heq,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma integrable_indicator_one_comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {D : Set Ω} (hD : MeasurableSet D)
    {Y : Ξ → Ω} (hY : Measurable Y) :
    Integrable (fun ω ↦ D.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) ℙ := by
  have hm : Measurable (fun ω ↦ D.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) :=
    (measurable_const.indicator hD).comp hY
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : Y ω ∈ D
  · simp [Set.indicator_of_mem hω]
  · simp [Set.indicator_of_notMem hω]

private lemma integral_indicator_one_comp_withDensity {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ℙ : Measure Ξ}
    {D : Set Ω} (hD : MeasurableSet D) {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ r, 0 ≤ g r) {Y : Ξ → Ω} (hY : Measurable Y)
    (hY_law : Measure.map Y ℙ = μ.withDensity (fun r ↦ ENNReal.ofReal (g r))) :
    ∫ ω, D.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂ℙ = subdomainProb μ D g := by
  have hind_meas : AEStronglyMeasurable (D.indicator (fun _ ↦ (1 : ℝ))) (Measure.map Y ℙ) :=
    (measurable_const.indicator hD).aestronglyMeasurable
  rw [← integral_map hY.aemeasurable hind_meas, hY_law,
    integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun r ↦ (ENNReal.ofReal (g r)).toReal • D.indicator (fun _ ↦ (1 : ℝ)) r) =
      D.indicator g := by
    ext r
    rw [ENNReal.toReal_ofReal (hg_nonneg r), smul_eq_mul]
    by_cases hr : r ∈ D
    · simp [Set.indicator_of_mem hr]
    · simp [Set.indicator_of_notMem hr]
  rw [heq, integral_indicator hD, subdomainProb_def]

private lemma integrable_mulVec_apply {Ξ n : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [Fintype n] (B : Matrix n n ℝ) (v : Ξ → n → ℝ)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) ℙ) (i : n) :
    Integrable (fun ω ↦ (B *ᵥ v ω) i) ℙ := by
  simp only [Matrix.mulVec, dotProduct]
  exact integrable_finset_sum Finset.univ fun j _ ↦ (hv j).const_mul (B i j)

private lemma integral_mulVec_apply {Ξ n : Type*} [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [Fintype n] (B : Matrix n n ℝ) (v : Ξ → n → ℝ)
    (hv : ∀ j, Integrable (fun ω ↦ v ω j) ℙ) (i : n) :
    ∫ ω, (B *ᵥ v ω) i ∂ℙ = (B *ᵥ fun j ↦ ∫ ω, v ω j ∂ℙ) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finset_sum Finset.univ fun j _ ↦ (hv j).const_mul (B i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]

/-! ### Part 1: Unbiasedness of Monte Carlo subdomain estimators (Appendix A, Eqs. A1--A2) -/

/-- Measurability of the total measurement probability density $r \mapsto Q(r, T)$ under a valid
kinetics model. -/
theorem measurable_measDensity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} (hk : IsValidKineticsModel μ N R W)
    (fI fV : ℕ → ℝ) (T : ℕ) :
    Measurable (fun r ↦ measDensity N R W fI fV r T) := by
  have heq : (fun r ↦ measDensity N R W fI fV r T) =
      fun r ↦ qN fI fV T * N r +
        qI fI T * (∑ t ∈ range (T + 1), R r (T - t) * (fI t / qI fI T)) +
        qV fV T * (∑ t ∈ range (T + 1), W r (T - t) * (fV t / qV fV T)) := by
    ext r
    rw [measDensity_def, condInfectedDensity_def, condVaccinatedDensity_def]
  rw [heq]
  refine ((hk.N_measurable.const_mul _).add ?_).add ?_
  · refine (measurable_sum_range (T + 1) (fun t r ↦ R r (T - t) * (fI t / qI fI T)) ?_).const_mul _
    intro t _
    exact (hk.R_measurable (T - t)).mul_const _
  · refine (measurable_sum_range (T + 1) (fun t r ↦ W r (T - t) * (fV t / qV fV T)) ?_).const_mul _
    intro t _
    exact (hk.W_measurable (T - t)).mul_const _

/-- Bochner integrability of the Monte Carlo subdomain probability estimator $\hat{Q}_D$ from
measurable samples on a probability space. -/
theorem integrable_mcSubdomainEst {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {S : ℕ}
    {D : Set Ω} (hD : MeasurableSet D)
    {X : Fin S → Ξ → Ω} (hX : ∀ ℓ, Measurable (X ℓ)) :
    Integrable (fun ω ↦ mcSubdomainEst D (fun ℓ ↦ X ℓ ω)) ℙ := by
  have heq : (fun ω ↦ mcSubdomainEst D (fun ℓ ↦ X ℓ ω)) =
      fun ω ↦ (1 / (S : ℝ)) * ∑ ℓ : Fin S, D.indicator (fun _ ↦ (1 : ℝ)) (X ℓ ω) := by
    ext ω
    rw [mcSubdomainEst_def]
  rw [heq]
  exact (integrable_finset_sum Finset.univ fun ℓ _ ↦
    integrable_indicator_one_comp hD (hX ℓ)).const_mul (1 / (S : ℝ))

/-- Unbiasedness of the Monte Carlo subdomain probability estimator $\hat{Q}_D$ for a density $g$
(Appendix A, Eqs. (A1)--(A2), `eq:unbiasedQ`, of `arXiv:2404.09059v1`). -/
theorem integral_mcSubdomainEst_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {S : ℕ} (hS : 0 < S)
    {D : Set Ω} (hD : MeasurableSet D)
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ r, 0 ≤ g r)
    {X : Fin S → Ξ → Ω} (hX_meas : ∀ ℓ, Measurable (X ℓ))
    (hX_law : ∀ ℓ, Measure.map (X ℓ) ℙ = μ.withDensity (fun r ↦ ENNReal.ofReal (g r))) :
    ∫ ω, mcSubdomainEst D (fun ℓ ↦ X ℓ ω) ∂ℙ = subdomainProb μ D g := by
  have heq : (fun ω ↦ mcSubdomainEst D (fun ℓ ↦ X ℓ ω)) =
      fun ω ↦ (1 / (S : ℝ)) * ∑ ℓ : Fin S, D.indicator (fun _ ↦ (1 : ℝ)) (X ℓ ω) := by
    ext ω
    rw [mcSubdomainEst_def]
  rw [heq, integral_const_mul,
    integral_finset_sum Finset.univ fun ℓ _ ↦ integrable_indicator_one_comp hD (hX_meas ℓ)]
  simp only [integral_indicator_one_comp_withDensity hD hg_meas hg_nonneg (hX_meas _) (hX_law _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS)
  field_simp [hS_ne]

/-- Unbiasedness of the Monte Carlo subdomain probability estimator $\hat{Q}_D(T)$ under the
population measurement density $Q(\cdot, T)$. -/
theorem integral_mcSubdomainEst_measDensity {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    {S : ℕ} (hS : 0 < S)
    {D : Set Ω} (hD : MeasurableSet D) (T : ℕ)
    {X : Fin S → Ξ → Ω} (hX_meas : ∀ ℓ, Measurable (X ℓ))
    (hX_law : ∀ ℓ, Measure.map (X ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r T))) :
    ∫ ω, mcSubdomainEst D (fun ℓ ↦ X ℓ ω) ∂ℙ =
      subdomainTimeProb μ D (measDensity N R W fI fV) T := by
  rw [integral_mcSubdomainEst_eq hS hD (measurable_measDensity hk fI fV T)
    (fun r ↦ measDensity_nonneg hf hk r T) hX_meas hX_law,
    subdomainTimeProb_def, subdomainProb_def]

/-! ### Part 2: Unbiasedness of recursive incidence and prevalence estimators (Appendix A) -/

/-- Sample-based Monte Carlo subdomain measurement vector
$\hat{\mathbf{Q}}(t) = [\hat{Q}_{D_1}(t), \hat{Q}_{D_2}(t)]^T$ at discrete time step $t$. -/
noncomputable def sampleMeasVec {Ω Ξ : Type*} {S : ℕ → ℕ}
    (D₁ D₂ : Set Ω) (X : ∀ t : ℕ, Fin (S t) → Ξ → Ω) (ω : Ξ) (t : ℕ) : Fin 2 → ℝ :=
  fun i ↦ mcSubdomainEst (if i = 0 then D₁ else D₂) (fun ℓ ↦ X t ℓ ω)

/-- Unfolding identity for `sampleMeasVec`. -/
theorem sampleMeasVec_def {Ω Ξ : Type*} {S : ℕ → ℕ}
    (D₁ D₂ : Set Ω) (X : ∀ t : ℕ, Fin (S t) → Ξ → Ω) (ω : Ξ) (t : ℕ) :
    sampleMeasVec D₁ D₂ X ω t =
      fun i ↦ mcSubdomainEst (if i = 0 then D₁ else D₂) (fun ℓ ↦ X t ℓ ω) := by
  unfold sampleMeasVec; rfl

/-- Componentwise evaluation of `sampleMeasVec`. -/
@[simp]
theorem sampleMeasVec_apply {Ω Ξ : Type*} {S : ℕ → ℕ}
    (D₁ D₂ : Set Ω) (X : ∀ t : ℕ, Fin (S t) → Ξ → Ω) (ω : Ξ) (t : ℕ) (i : Fin 2) :
    sampleMeasVec D₁ D₂ X ω t i =
      mcSubdomainEst (if i = 0 then D₁ else D₂) (fun ℓ ↦ X t ℓ ω) := by
  unfold sampleMeasVec; rfl

/-- Bochner integrability of each component of `sampleMeasVec`. -/
theorem integrable_sampleMeasVec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ] {S : ℕ → ℕ}
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (t : ℕ) (i : Fin 2) :
    Integrable (fun ω ↦ sampleMeasVec D₁ D₂ X ω t i) ℙ := by
  simp only [sampleMeasVec_apply]
  have hD : MeasurableSet (if i = 0 then D₁ else D₂) := by
    split_ifs <;> assumption
  exact integrable_mcSubdomainEst hD (hX_meas t)

/-- Unbiasedness of each component of $\hat{\mathbf{Q}}(t + 1)$:
$\mathbb{E}[\hat{\mathbf{Q}}(t + 1)] = \mathbf{Q}(t + 1)$. -/
theorem integral_sampleMeasVec_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (t : ℕ) (i : Fin 2) :
    ∫ ω, sampleMeasVec D₁ D₂ X ω (t + 1) i ∂ℙ = measVec μ N R W fI fV D₁ D₂ (t + 1) i := by
  simp only [sampleMeasVec_apply, measVec_apply]
  have hD : MeasurableSet (if i = 0 then D₁ else D₂) := by
    split_ifs <;> assumption
  exact integral_mcSubdomainEst_measDensity hf hk (hS t) hD (t + 1)
    (hX_meas (t + 1)) (hX_law t)

/-- Joint Bochner integrability and unbiasedness of the recursive incidence estimator
$\hat{\mathbf{f}}(k)$ (Appendix A, Eqs. (A3)--(A4) of `arXiv:2404.09059v1`). -/
theorem integrable_and_integral_estIncVec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) :
    (∀ i : Fin 2,
      Integrable (fun ω ↦ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i) ℙ) ∧
    (∀ i : Fin 2,
      ∫ ω, estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i ∂ℙ = incVec fI fV k i) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let Minv := (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂)⁻¹
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun m ↦ responseMat μ R W D₁ D₂ m - naiveMat μ N D₁ D₂
    let rhs : Ξ → Fin 2 → ℝ := fun ω ↦
      sampleMeasVec D₁ D₂ X ω (k + 1) - naiveVec μ N D₁ D₂ -
        ∑ t ∈ range k, A (k + 1 - t) *ᵥ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t
    have hsum_int : ∀ j : Fin 2,
        Integrable (fun ω ↦
          ∑ t ∈ range k, (A (k + 1 - t) *ᵥ
            estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t) j) ℙ := by
      intro j
      refine integrable_finset_sum (range k) fun t ht ↦ ?_
      exact integrable_mulVec_apply (A (k + 1 - t))
        (fun ω ↦ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t)
        (ih t (mem_range.mp ht)).1 j
    have hrhs_int : ∀ j : Fin 2, Integrable (fun ω ↦ rhs ω j) ℙ := by
      intro j
      have hsub : (fun ω ↦ rhs ω j) =
          fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) j - naiveVec μ N D₁ D₂ j -
            ∑ t ∈ range k, (A (k + 1 - t) *ᵥ
              estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t) j := by
        ext ω
        simp only [rhs, Pi.sub_apply, Finset.sum_apply]
      rw [hsub]
      exact ((integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) j).sub
        (integrable_const _)).sub (hsum_int j)
    have hrhs_exp : (fun j : Fin 2 ↦ ∫ ω, rhs ω j ∂ℙ) =
        measVec μ N R W fI fV D₁ D₂ (k + 1) - naiveVec μ N D₁ D₂ -
          ∑ t ∈ range k, A (k + 1 - t) *ᵥ incVec fI fV t := by
      ext j
      have hsub : (fun ω ↦ rhs ω j) =
          fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) j - naiveVec μ N D₁ D₂ j -
            ∑ t ∈ range k, (A (k + 1 - t) *ᵥ
              estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t) j := by
        ext ω
        simp only [rhs, Pi.sub_apply, Finset.sum_apply]
      have hterm_int : ∀ t ∈ range k, Integrable (fun ω ↦
          (A (k + 1 - t) *ᵥ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t) j) ℙ :=
        fun t ht ↦ integrable_mulVec_apply (A (k + 1 - t))
          (fun ω ↦ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t)
          (ih t (mem_range.mp ht)).1 j
      rw [hsub,
        integral_sub
          (f := fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) j - naiveVec μ N D₁ D₂ j)
          (g := fun ω ↦ ∑ t ∈ range k,
            (A (k + 1 - t) *ᵥ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t) j)
          ((integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) j).sub (integrable_const _))
          (hsum_int j),
        integral_sub
          (f := fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) j)
          (g := fun _ ↦ naiveVec μ N D₁ D₂ j)
          (integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) j) (integrable_const _),
        integral_sampleMeasVec_eq hf hk hS hD₁ hD₂ hX_meas hX_law k j,
        integral_const, probReal_univ, one_smul,
        integral_finset_sum (range k) hterm_int]
      simp only [Pi.sub_apply, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [integral_mulVec_apply (A (k + 1 - t))
        (fun ω ↦ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t)
        (ih t (mem_range.mp ht)).1 j]
      congr 1
      ext l
      exact (ih t (mem_range.mp ht)).2 l
    have hest_eq : ∀ ω, estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k = Minv *ᵥ rhs ω := by
      intro ω
      rw [estIncVec_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [hest_eq]
      exact integrable_mulVec_apply Minv rhs hrhs_int i
    · simp only [hest_eq]
      rw [integral_mulVec_apply Minv rhs hrhs_int i, hrhs_exp,
        ← incVec_eq_inv_mulVec hf hk hN hR hW hinv k]

/-- Bochner integrability of the recursive incidence estimator $\hat{\mathbf{f}}(k)$. -/
theorem integrable_estIncVec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) (i : Fin 2) :
    Integrable (fun ω ↦ estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i) ℙ :=
  (integrable_and_integral_estIncVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law k).1 i

/-- Unbiasedness of the recursive incidence estimator $\hat{\mathbf{f}}(k)$
(Appendix A, Eqs. (A3)--(A4) of `arXiv:2404.09059v1`). -/
theorem integral_estIncVec_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) (i : Fin 2) :
    ∫ ω, estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i ∂ℙ = incVec fI fV k i :=
  (integrable_and_integral_estIncVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law k).2 i

/-- Bochner integrability of the cumulative prevalence estimator $\hat{\mathbf{q}}(T)$. -/
theorem integrable_estPrevVec {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (T : ℕ) (i : Fin 2) :
    Integrable (fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T i) ℙ := by
  have heq : (fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T i) =
      fun ω ↦ ∑ t ∈ range (T + 1), estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t i := by
    ext ω
    rw [estPrevVec_def, Finset.sum_apply]
  rw [heq]
  exact integrable_finset_sum (range (T + 1)) fun t _ ↦
    integrable_estIncVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law t i

/-- Unbiasedness of the cumulative infected and vaccinated prevalence estimators $\hat{q}_I(T)$
and $\hat{q}_V(T)$ (Appendix A, Eq. (A5) of `arXiv:2404.09059v1`). -/
theorem integral_estPrevVec_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (T : ℕ) :
    (∫ ω, estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 0 ∂ℙ = qI fI T) ∧
      (∫ ω, estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 1 ∂ℙ = qV fV T) := by
  have hint0 := integrable_estIncVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law
  constructor
  · have heq : (fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 0) =
        fun ω ↦ ∑ t ∈ range (T + 1), estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 0 := by
      ext ω
      rw [estPrevVec_def, Finset.sum_apply]
    rw [heq, integral_finset_sum (range (T + 1)) fun t _ ↦ hint0 t 0, qI_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_estIncVec_eq hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law t 0, incVec_apply]
    simp
  · have heq : (fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 1) =
        fun ω ↦ ∑ t ∈ range (T + 1), estIncVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 := by
      ext ω
      rw [estPrevVec_def, Finset.sum_apply]
    rw [heq, integral_finset_sum (range (T + 1)) fun t _ ↦ hint0 t 1, qV_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_estIncVec_eq hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law t 1, incVec_apply]
    simp

/-- Unbiasedness of the naive prevalence estimator $\hat{q}_N(T) = 1 - \hat{q}_I(T) - \hat{q}_V(T)$
(Appendix A, Eq. (A5) of `arXiv:2404.09059v1`). -/
theorem integral_estNaivePrev_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv : IsUnit (responseMat μ R W D₁ D₂ 1 - naiveMat μ N D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (T : ℕ) :
    ∫ ω, estNaivePrev μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T ∂ℙ = qN fI fV T := by
  have hprev := integral_estPrevVec_eq hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law T
  have hint0 := integrable_estPrevVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law T 0
  have hint1 := integrable_estPrevVec hf hk hN hR hW hS hD₁ hD₂ hinv hX_meas hX_law T 1
  have heq : (fun ω ↦ estNaivePrev μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T) =
      fun ω ↦ 1 - estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 0 -
        estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 1 := by
    ext ω
    rw [estNaivePrev_def]
  rw [heq,
    integral_sub
      (f := fun ω ↦ 1 - estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 0)
      (g := fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 1)
      ((integrable_const (1 : ℝ)).sub hint0) hint1,
    integral_sub (f := fun _ ↦ (1 : ℝ))
      (g := fun ω ↦ estPrevVec μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) T 0)
      (integrable_const (1 : ℝ)) hint0,
    integral_const, probReal_univ, one_smul, hprev.1, hprev.2, qN_def]

/-! ### Part 3: $3 \times 3$ transition-matrix estimators and unbiasedness (Sec. 4.4 & App. B) -/

/-- $3 \times 3$ linear system matrix
$\begin{bmatrix} N_{D_1} & R_{D_1}(1) & W_{D_1}(1) \\
N_{D_2} & R_{D_2}(1) & W_{D_2}(1) \\ 1 & 1 & 1 \end{bmatrix}$
used to estimate $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$
(Section 4.4, Eqs. `eq:tranProbEst0`--`eq:tranProbEstT` of `arXiv:2404.09059v1`). -/
noncomputable def transSystemMat3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![subdomainProb μ D₁ N, subdomainTimeProb μ D₁ R 1, subdomainTimeProb μ D₁ W 1;
     subdomainProb μ D₂ N, subdomainTimeProb μ D₂ R 1, subdomainTimeProb μ D₂ W 1;
     1, 1, 1]

/-- Unfolding identity for `transSystemMat3`. -/
theorem transSystemMat3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω) :
    transSystemMat3 μ N R W D₁ D₂ =
      !![subdomainProb μ D₁ N, subdomainTimeProb μ D₁ R 1, subdomainTimeProb μ D₁ W 1;
         subdomainProb μ D₂ N, subdomainTimeProb μ D₂ R 1, subdomainTimeProb μ D₂ W 1;
         1, 1, 1] := by
  unfold transSystemMat3; rfl

/-- Target $3$-vector $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T = [q_N(k), f_I(k), f_V(k)]^T$
at discrete time step $k$. -/
def transTargetVec3 (fI fV : ℕ → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  ![qN fI fV k, fI k, fV k]

/-- Unfolding identity for `transTargetVec3`. -/
theorem transTargetVec3_def (fI fV : ℕ → ℝ) (k : ℕ) :
    transTargetVec3 fI fV k = ![qN fI fV k, fI k, fV k] := by
  unfold transTargetVec3; rfl

/-- Exact $3 \times 3$ linear relation for $[q_N(k), f_I(k), f_V(k)]^T$
(Section 4.4, Eqs. `eq:tranProbEst0` and `eq:tranProbEstT` of `arXiv:2404.09059v1`). -/
theorem transSystemMat3_mulVec_transTargetVec3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (D₁ D₂ : Set Ω) (k : ℕ) :
    transSystemMat3 μ N R W D₁ D₂ *ᵥ transTargetVec3 fI fV k =
      ![measVec μ N R W fI fV D₁ D₂ (k + 1) 0 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₁ R (k + 1 - t) * fI t +
             subdomainTimeProb μ D₁ W (k + 1 - t) * fV t),
        measVec μ N R W fI fV D₁ D₂ (k + 1) 1 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₂ R (k + 1 - t) * fI t +
             subdomainTimeProb μ D₂ W (k + 1 - t) * fV t),
        qNPrev fI fV k] := by
  have hQ1 := subdomainTimeProb_measDensity_eq_qNPrev_add hf hk hN hR hW D₁ (k + 1)
  have hQ2 := subdomainTimeProb_measDensity_eq_qNPrev_add hf hk hN hR hW D₂ (k + 1)
  have hsub1 : k + 1 - k = 1 := by omega
  rw [sum_range_succ, sum_range_succ, hsub1, qNPrev_succ] at hQ1 hQ2
  ext i
  fin_cases i
  · simp [transSystemMat3_def, transTargetVec3_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, measVec_apply, sum_add_distrib]
    linarith
  · simp [transSystemMat3_def, transTargetVec3_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, measVec_apply, sum_add_distrib]
    linarith
  · simp [transSystemMat3_def, transTargetVec3_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, qNPrev_eq_qN_add]

/-- Matrix inversion of the $3 \times 3$ transition-probability system when $A_3$ is invertible. -/
theorem transTargetVec3_eq_inv_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {D₁ D₂ : Set Ω}
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    (k : ℕ) :
    transTargetVec3 fI fV k =
      (transSystemMat3 μ N R W D₁ D₂)⁻¹ *ᵥ
        ![measVec μ N R W fI fV D₁ D₂ (k + 1) 0 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₁ R (k + 1 - t) * fI t +
               subdomainTimeProb μ D₁ W (k + 1 - t) * fV t),
          measVec μ N R W fI fV D₁ D₂ (k + 1) 1 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₂ R (k + 1 - t) * fI t +
               subdomainTimeProb μ D₂ W (k + 1 - t) * fV t),
          qNPrev fI fV k] := by
  rw [← transSystemMat3_mulVec_transTargetVec3 hf hk hN hR hW D₁ D₂ k,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hinv3),
    Matrix.one_mulVec]

/-- Recursive $3 \times 3$ transition-probability estimator
$[\hat{q}_N(k), \hat{H}_{k,(3,1)}, \hat{H}_{k,(5,1)}]^T$
(Section 4.4, Eqs. `eq:tranProbEst0`--`eq:tranProbEstT` of `arXiv:2404.09059v1`). -/
noncomputable def estTransLinear3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : Fin 3 → ℝ :=
  (transSystemMat3 μ N R W D₁ D₂)⁻¹ *ᵥ
    ![Qhat (k + 1) 0 -
        ∑ t ∈ (range k).attach,
          (subdomainTimeProb μ D₁ R (k + 1 - t.1) * estTransLinear3 μ N R W D₁ D₂ Qhat t.1 1 +
           subdomainTimeProb μ D₁ W (k + 1 - t.1) * estTransLinear3 μ N R W D₁ D₂ Qhat t.1 2),
      Qhat (k + 1) 1 -
        ∑ t ∈ (range k).attach,
          (subdomainTimeProb μ D₂ R (k + 1 - t.1) * estTransLinear3 μ N R W D₁ D₂ Qhat t.1 1 +
           subdomainTimeProb μ D₂ W (k + 1 - t.1) * estTransLinear3 μ N R W D₁ D₂ Qhat t.1 2),
      match k with
      | 0 => 1
      | m + 1 => estTransLinear3 μ N R W D₁ D₂ Qhat m 0]
termination_by k
decreasing_by
  all_goals
    first
    | exact mem_range.mp t.2
    | exact Nat.lt_succ_self _

/-- Unfolding identity for `estTransLinear3`. -/
theorem estTransLinear3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estTransLinear3 μ N R W D₁ D₂ Qhat k =
      (transSystemMat3 μ N R W D₁ D₂)⁻¹ *ᵥ
        ![Qhat (k + 1) 0 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₁ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₁ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2),
          Qhat (k + 1) 1 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₂ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
               subdomainTimeProb μ D₂ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2),
          if k = 0 then 1 else estTransLinear3 μ N R W D₁ D₂ Qhat (k - 1) 0] := by
  rw [estTransLinear3.eq_def,
    sum_attach (range k) fun t ↦
      subdomainTimeProb μ D₁ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
        subdomainTimeProb μ D₁ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2,
    sum_attach (range k) fun t ↦
      subdomainTimeProb μ D₂ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
        subdomainTimeProb μ D₂ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2]
  cases k <;> rfl

/-- Cumulative estimator $\widehat{H}_{k,(2,1)} = \sum_{\tau = 0}^{k - 1} \widehat{H}_{\tau,(3,1)}$
for the previously infected transition entry (Section 4.4, Eq. `eq:tranProbH2`). -/
noncomputable def estTransCum21 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ Qhat τ 1

/-- Unfolding identity for `estTransCum21`. -/
theorem estTransCum21_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estTransCum21 μ N R W D₁ D₂ Qhat k =
      ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ Qhat τ 1 := by
  unfold estTransCum21; rfl

/-- Cumulative estimator $\widehat{H}_{k,(4,1)} = \sum_{\tau = 0}^{k - 1} \widehat{H}_{\tau,(5,1)}$
for the previously vaccinated transition entry (Section 4.4, Eq. `eq:tranProbH4`). -/
noncomputable def estTransCum41 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ Qhat τ 2

/-- Unfolding identity for `estTransCum41`. -/
theorem estTransCum41_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ) (R W : Ω → ℕ → ℝ) (D₁ D₂ : Set Ω)
    (Qhat : ℕ → Fin 2 → ℝ) (k : ℕ) :
    estTransCum41 μ N R W D₁ D₂ Qhat k =
      ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ Qhat τ 2 := by
  unfold estTransCum41; rfl

/-- Exact recovery of $[q_N(k), H_{k,(3,1)}, H_{k,(5,1)}]^T$ under noiseless subdomain
probabilities. -/
theorem estTransLinear3_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t ≤ k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estTransLinear3 μ N R W D₁ D₂ Qhat k = transTargetVec3 fI fV k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [estTransLinear3_def, hQ k le_rfl]
    have hsum1 :
        ∑ t ∈ range k,
          (subdomainTimeProb μ D₁ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
           subdomainTimeProb μ D₁ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2) =
        ∑ t ∈ range k,
          (subdomainTimeProb μ D₁ R (k + 1 - t) * fI t +
           subdomainTimeProb μ D₁ W (k + 1 - t) * fV t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      rw [ih t htk fun s hs ↦ hQ s (le_trans hs (Nat.le_of_lt htk))]
      simp [transTargetVec3_def]
    have hsum2 :
        ∑ t ∈ range k,
          (subdomainTimeProb μ D₂ R (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 1 +
           subdomainTimeProb μ D₂ W (k + 1 - t) * estTransLinear3 μ N R W D₁ D₂ Qhat t 2) =
        ∑ t ∈ range k,
          (subdomainTimeProb μ D₂ R (k + 1 - t) * fI t +
           subdomainTimeProb μ D₂ W (k + 1 - t) * fV t) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      rw [ih t htk fun s hs ↦ hQ s (le_trans hs (Nat.le_of_lt htk))]
      simp [transTargetVec3_def]
    have hprev :
        (if k = 0 then (1 : ℝ) else estTransLinear3 μ N R W D₁ D₂ Qhat (k - 1) 0) =
          qNPrev fI fV k := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hlt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hle : k - 1 ≤ k := Nat.le_of_lt hlt
        simp only [hk0, ↓reduceIte]
        rw [ih (k - 1) hlt fun s hs ↦ hQ s (le_trans hs hle)]
        simp only [transTargetVec3_def, Matrix.cons_val_zero]
        conv_rhs => rw [← Nat.succ_pred_eq_of_ne_zero hk0, qNPrev_succ]
        rfl
    rw [hsum1, hsum2, hprev, ← transTargetVec3_eq_inv_mulVec hf hk hN hR hW hinv3 k]

/-- Exact recovery of $H_{k,(2,1)} = q_I(k - 1)$ under noiseless subdomain probabilities. -/
theorem estTransCum21_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t < k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estTransCum21 μ N R W D₁ D₂ Qhat k = qIPrev fI k := by
  rw [estTransCum21_def, qIPrev_def]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτk : τ < k := mem_range.mp hτ
  rw [estTransLinear3_of_exact hf hk hN hR hW hinv3 fun s hs ↦ hQ s (lt_of_le_of_lt hs hτk)]
  simp [transTargetVec3_def]

/-- Exact recovery of $H_{k,(4,1)} = q_V(k - 1)$ under noiseless subdomain probabilities. -/
theorem estTransCum41_of_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ} {D₁ D₂ : Set Ω}
    {Qhat : ℕ → Fin 2 → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {k : ℕ}
    (hQ : ∀ t < k, Qhat (t + 1) = measVec μ N R W fI fV D₁ D₂ (t + 1)) :
    estTransCum41 μ N R W D₁ D₂ Qhat k = qVPrev fV k := by
  rw [estTransCum41_def, qVPrev_def]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hτk : τ < k := mem_range.mp hτ
  rw [estTransLinear3_of_exact hf hk hN hR hW hinv3 fun s hs ↦ hQ s (lt_of_le_of_lt hs hτk)]
  simp [transTargetVec3_def]

/-- Joint Bochner integrability and unbiasedness of the recursive $3 \times 3$ transition-matrix
estimator $[\hat{q}_N(k), \hat{H}_{k,(3,1)}, \hat{H}_{k,(5,1)}]^T$
(Appendix B, Eqs. `eq:unbiasedTranProb0`--`eq:unbiasedTranProbT` of `arXiv:2404.09059v1`). -/
theorem integrable_and_integral_estTransLinear3 {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) :
    (∀ i : Fin 3,
      Integrable (fun ω ↦ estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i) ℙ) ∧
    (∀ i : Fin 3,
      ∫ ω, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i ∂ℙ =
        transTargetVec3 fI fV k i) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let A3inv := (transSystemMat3 μ N R W D₁ D₂)⁻¹
    let rhs : Ξ → Fin 3 → ℝ := fun ω ↦
      ![sampleMeasVec D₁ D₂ X ω (k + 1) 0 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₁ R (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
             subdomainTimeProb μ D₁ W (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2),
        sampleMeasVec D₁ D₂ X ω (k + 1) 1 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₂ R (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
             subdomainTimeProb μ D₂ W (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2),
        if k = 0 then 1 else estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) (k - 1) 0]
    have hrhs0_int : Integrable (fun ω ↦ rhs ω 0) ℙ := by
      simp only [rhs, Matrix.cons_val_zero]
      refine (integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) 0).sub ?_
      refine integrable_finset_sum (range k) fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      exact (((ih t htk).1 1).const_mul _).add (((ih t htk).1 2).const_mul _)
    have hrhs1_int : Integrable (fun ω ↦ rhs ω 1) ℙ := by
      simp only [rhs, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine (integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) 1).sub ?_
      refine integrable_finset_sum (range k) fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      exact (((ih t htk).1 1).const_mul _).add (((ih t htk).1 2).const_mul _)
    have hrhs2_int : Integrable (fun ω ↦ rhs ω 2) ℙ := by
      simp only [rhs, Matrix.cons_val_two]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        exact integrable_const (1 : ℝ)
      · simp only [hk0, ↓reduceIte]
        exact (ih (k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)).1 0
    have hrhs_int : ∀ j : Fin 3, Integrable (fun ω ↦ rhs ω j) ℙ := by
      intro j
      fin_cases j
      · exact hrhs0_int
      · exact hrhs1_int
      · exact hrhs2_int
    have hrhs0_exp : ∫ ω, rhs ω 0 ∂ℙ =
        measVec μ N R W fI fV D₁ D₂ (k + 1) 0 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₁ R (k + 1 - t) * fI t +
             subdomainTimeProb μ D₁ W (k + 1 - t) * fV t) := by
      simp only [rhs, Matrix.cons_val_zero]
      have hterm_int : ∀ t ∈ range k, Integrable (fun ω ↦
          subdomainTimeProb μ D₁ R (k + 1 - t) *
            estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
          subdomainTimeProb μ D₁ W (k + 1 - t) *
            estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2) ℙ := by
        intro t ht
        have htk : t < k := mem_range.mp ht
        exact (((ih t htk).1 1).const_mul _).add (((ih t htk).1 2).const_mul _)
      rw [integral_sub
          (f := fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) 0)
          (g := fun ω ↦ ∑ t ∈ range k,
            (subdomainTimeProb μ D₁ R (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
             subdomainTimeProb μ D₁ W (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2))
          (integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) 0)
          (integrable_finset_sum (range k) hterm_int),
        integral_sampleMeasVec_eq hf hk hS hD₁ hD₂ hX_meas hX_law k 0,
        integral_finset_sum (range k) hterm_int]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      rw [integral_add (((ih t htk).1 1).const_mul _) (((ih t htk).1 2).const_mul _),
        integral_const_mul, integral_const_mul, (ih t htk).2 1, (ih t htk).2 2]
      simp [transTargetVec3_def]
    have hrhs1_exp : ∫ ω, rhs ω 1 ∂ℙ =
        measVec μ N R W fI fV D₁ D₂ (k + 1) 1 -
          ∑ t ∈ range k,
            (subdomainTimeProb μ D₂ R (k + 1 - t) * fI t +
             subdomainTimeProb μ D₂ W (k + 1 - t) * fV t) := by
      simp only [rhs, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hterm_int : ∀ t ∈ range k, Integrable (fun ω ↦
          subdomainTimeProb μ D₂ R (k + 1 - t) *
            estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
          subdomainTimeProb μ D₂ W (k + 1 - t) *
            estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2) ℙ := by
        intro t ht
        have htk : t < k := mem_range.mp ht
        exact (((ih t htk).1 1).const_mul _).add (((ih t htk).1 2).const_mul _)
      rw [integral_sub
          (f := fun ω ↦ sampleMeasVec D₁ D₂ X ω (k + 1) 1)
          (g := fun ω ↦ ∑ t ∈ range k,
            (subdomainTimeProb μ D₂ R (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 1 +
             subdomainTimeProb μ D₂ W (k + 1 - t) *
               estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) t 2))
          (integrable_sampleMeasVec hD₁ hD₂ hX_meas (k + 1) 1)
          (integrable_finset_sum (range k) hterm_int),
        integral_sampleMeasVec_eq hf hk hS hD₁ hD₂ hX_meas hX_law k 1,
        integral_finset_sum (range k) hterm_int]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk : t < k := mem_range.mp ht
      rw [integral_add (((ih t htk).1 1).const_mul _) (((ih t htk).1 2).const_mul _),
        integral_const_mul, integral_const_mul, (ih t htk).2 1, (ih t htk).2 2]
      simp [transTargetVec3_def]
    have hrhs2_exp : ∫ ω, rhs ω 2 ∂ℙ = qNPrev fI fV k := by
      have hrhs2_def : (fun ω ↦ rhs ω 2) =
          fun ω ↦ if k = 0 then (1 : ℝ) else
            estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) (k - 1) 0 := rfl
      rw [hrhs2_def]
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        rw [integral_const, probReal_univ, one_smul, qNPrev_zero]
      · simp only [hk0, ↓reduceIte]
        rw [(ih (k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)).2 0]
        simp only [transTargetVec3_def, Matrix.cons_val_zero]
        conv_rhs => rw [← Nat.succ_pred_eq_of_ne_zero hk0, qNPrev_succ]
        rfl
    have hrhs_exp : (fun j : Fin 3 ↦ ∫ ω, rhs ω j ∂ℙ) =
        ![measVec μ N R W fI fV D₁ D₂ (k + 1) 0 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₁ R (k + 1 - t) * fI t +
               subdomainTimeProb μ D₁ W (k + 1 - t) * fV t),
          measVec μ N R W fI fV D₁ D₂ (k + 1) 1 -
            ∑ t ∈ range k,
              (subdomainTimeProb μ D₂ R (k + 1 - t) * fI t +
               subdomainTimeProb μ D₂ W (k + 1 - t) * fV t),
          qNPrev fI fV k] := by
      ext j
      fin_cases j
      · exact hrhs0_exp
      · exact hrhs1_exp
      · exact hrhs2_exp
    have hest_eq : ∀ ω,
        estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k = A3inv *ᵥ rhs ω := by
      intro ω
      rw [estTransLinear3_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [hest_eq]
      exact integrable_mulVec_apply A3inv rhs hrhs_int i
    · simp only [hest_eq]
      rw [integral_mulVec_apply A3inv rhs hrhs_int i, hrhs_exp,
        ← transTargetVec3_eq_inv_mulVec hf hk hN hR hW hinv3 k]

/-- Bochner integrability of the recursive $3 \times 3$ transition-matrix estimator
`estTransLinear3`. -/
theorem integrable_estTransLinear3 {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) (i : Fin 3) :
    Integrable (fun ω ↦ estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k i) ℙ :=
  (integrable_and_integral_estTransLinear3 hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law k).1 i

/-- Unbiasedness of the recursive $3 \times 3$ transition-matrix estimator
$[\hat{q}_N(k), \hat{H}_{k,(3,1)}, \hat{H}_{k,(5,1)}]^T$
(Appendix B, Eqs. `eq:unbiasedTranProb0`--`eq:unbiasedTranProbT` of `arXiv:2404.09059v1`). -/
theorem integral_estTransLinear3_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) :
    (∫ ω, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k 0 ∂ℙ = qN fI fV k) ∧
      (∫ ω, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k 1 ∂ℙ = fI k) ∧
      (∫ ω, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k 2 ∂ℙ = fV k) := by
  have hexp :=
    (integrable_and_integral_estTransLinear3 hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law k).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [transTargetVec3_def] using hexp 0
  · simpa [transTargetVec3_def] using hexp 1
  · simpa [transTargetVec3_def] using hexp 2

/-- Unbiasedness of the cumulative previously-infected transition estimator $\widehat{H}_{k,(2,1)}$
(Appendix B, Eq. (B4) of `arXiv:2404.09059v1`). -/
theorem integral_estTransCum21_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) :
    ∫ ω, estTransCum21 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k ∂ℙ = qIPrev fI k := by
  have hint := integrable_estTransLinear3 hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law
  have heq : (fun ω ↦ estTransCum21 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k) =
      fun ω ↦ ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) τ 1 := by
    ext ω
    rw [estTransCum21_def]
  rw [heq, integral_finset_sum (range k) fun τ _ ↦ hint τ 1, qIPrev_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  exact (integral_estTransLinear3_eq hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law τ).2.1

/-- Unbiasedness of the cumulative previously-vaccinated transition estimator
$\widehat{H}_{k,(4,1)}$ (Appendix B, Eq. (B5) of `arXiv:2404.09059v1`). -/
theorem integral_estTransCum41_eq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℙ : Measure Ξ} [IsProbabilityMeasure ℙ]
    {N : Ω → ℝ} {R W : Ω → ℕ → ℝ} {fI fV : ℕ → ℝ}
    (hf : IsValidIncidence fI fV) (hk : IsValidKineticsModel μ N R W)
    (hN : Integrable N μ)
    (hR : ∀ t, Integrable (fun r ↦ R r t) μ)
    (hW : ∀ t, Integrable (fun r ↦ W r t) μ)
    {S : ℕ → ℕ} (hS : ∀ t, 0 < S (t + 1))
    {D₁ D₂ : Set Ω} (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂)
    (hinv3 : IsUnit (transSystemMat3 μ N R W D₁ D₂))
    {X : ∀ t : ℕ, Fin (S t) → Ξ → Ω} (hX_meas : ∀ t ℓ, Measurable (X t ℓ))
    (hX_law : ∀ t ℓ, Measure.map (X (t + 1) ℓ) ℙ =
      μ.withDensity (fun r ↦ ENNReal.ofReal (measDensity N R W fI fV r (t + 1))))
    (k : ℕ) :
    ∫ ω, estTransCum41 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k ∂ℙ = qVPrev fV k := by
  have hint := integrable_estTransLinear3 hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law
  have heq : (fun ω ↦ estTransCum41 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) k) =
      fun ω ↦ ∑ τ ∈ range k, estTransLinear3 μ N R W D₁ D₂ (sampleMeasVec D₁ D₂ X ω) τ 2 := by
    ext ω
    rw [estTransCum41_def]
  rw [heq, integral_finset_sum (range k) fun τ _ ↦ hint τ 2, qVPrev_def]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  exact (integral_estTransLinear3_eq hf hk hN hR hW hS hD₁ hD₂ hinv3 hX_meas hX_law τ).2.2

end Papers.arxiv_2404_09059
