module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Bresch, Dirk A. Lorenz, Felix
   Schneppe, Maximilian Winkler, "Matrix-Free Stochastic Calculation of Operator Norms Without
   Using Adjoints", arXiv:2410.08297 (v3), https://arxiv.org/abs/2410.08297, DOI:
   https://doi.org/10.1137/25m1772277. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Papers.arxiv_2410_08297.CanonicalAndBenchmarks
public import Papers.arxiv_2410_08297.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2410_08297.AlmostSureConvergence
import Papers.arxiv_2410_08297.SingularDirections
import Papers.arxiv_2410_08297.StepSizeAndAscent
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Convergence Rates, Orthogonal Deflation, and Joint Non-Vacuity

Formalizes the convergence-rate theorems, orthogonal deflation for subsequent singular values, and
an intended-domain joint non-vacuity instantiation for Jonas Bresch, Dirk A. Lorenz, Felix
Schneppe, and Maximilian Winkler, *"Matrix-Free Stochastic Calculation of Operator Norms Without
Using Adjoints"* (`arXiv:2410.08297v3`), under standard Lean axioms.

## Main Results

* `inf_integral_eigenvectorResidual_sq_le`, `integral_min_eigenvectorResidual_sq_le`,
  `integral_min_eigenvectorResidual_sq_le_add_one`,
  `integral_min_eigenvectorResidual_sq_le_of_hasLaw_uniformSphere`: finite-horizon expectation
  bounds for the minimum squared eigenvector residual (`2 * (d - 1) * ‖A‖^4 / (n + 1)`).
* `ae_tendsto_mul_min_eigenvectorResidual_sq_zero`, `ae_isLittleO_min_eigenvectorResidual_sq`,
  `ae_isLittleO_min_eigenvectorResidual_sq_of_hasLaw_uniformSphere`: almost-sure $o(1/n)$
  asymptotic decay of the running minimum squared eigenvector residual.
* `min_prob_eigenvectorResidual_sq_ge_le`, `exists_prob_eigenvectorResidual_sq_ge_le`,
  `min_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere`,
  `exists_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere`,
  `exists_prob_eigenvectorResidual_sq_ge_sqrt_le`,
  `exists_prob_eigenvectorResidual_sq_lt_sqrt_ge`,
  `exists_prob_eigenvectorResidual_sq_ge_sqrt_le_of_hasLaw_uniformSphere`,
  `exists_prob_eigenvectorResidual_sq_lt_sqrt_ge_of_hasLaw_uniformSphere`,
  `exists_prob_eigenvectorResidual_sq_lt_of_prob`,
  `exists_prob_eigenvectorResidual_sq_lt_of_prob_of_hasLaw_uniformSphere`:
  finite-horizon Markov probability bounds for the squared eigenvector residual, including the
  $(n + 1)^{-1/2}$ tail bounds and fixed-confidence $O(1/n)$ corollaries (`arXiv:2410.08297v3`).
* `isBigO_min_abs_algTau_of_tendsto`, `ae_isBigO_min_abs_algTau_of_noHighMult`,
  `ae_isBigO_min_abs_algTau_of_hasLaw_uniformSphere`: pathwise and almost-sure $O(n^{-1/2})$
  decay of the running minimum stepsize $|\tau_k|$ when the leading singular space is
  one-dimensional (valid across all dimensions $d \ge 1$, including $d = 2$).
* `opNorm_comp_subtypeL_orthogonal_eq_secondSingularValue`, `deflatedOp`, `opNorm_deflatedOp`,
  `isRightSingularVector_coe_deflatedOp`, `ae_tendsto_norm_deflatedOp`: orthogonal deflation
  to `(ℝ ∙ v₁)ᗮ` recovers the second singular value and its right singular vectors.
* `diag321Op`, `intended_domain_joint_pipeline`: non-degenerate three-dimensional diagonal operator
  with distinct singular values $(3, 2, 1)$ on `CanonicalSampleSpace 3` jointly satisfying all
  hypotheses and convergence/rate conclusions.
-/

public section

namespace Papers.arxiv_2410_08297

open scoped InnerProductSpace Real Topology ENNReal
open Filter MeasureTheory Metric Module ProbabilityTheory

variable {d m : ℕ}

/-! ### Finite-horizon expectation rates and almost-sure $o(1/n)$ residual decay -/

section ResidualRates

private theorem ae_norm_eq_one_uniformSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} (hv₀_meas : Measurable v₀)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∀ᵐ ω ∂P, ‖v₀ ω‖ = 1 := by
  have hm : MeasurableSet {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet.compl
  rw [ae_iff]
  change P (v₀ ⁻¹' {v | ‖v‖ ≠ 1}) = 0
  rw [← Measure.map_apply hv₀_meas hm, hv₀_law.map_eq,
    Measure.map_apply continuous_subtype_val.measurable hm,
    show (Subtype.val ⁻¹' {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≠ 1} :
      Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) = ∅ by ext x; simp, measure_empty]

private noncomputable def sphereFallback (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun z ↦ if ‖z‖ = 1 then z else EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)

private theorem measurable_sphereFallback (hd : 1 ≤ d) :
    Measurable (sphereFallback (d := d) hd) :=
  Measurable.ite (isClosed_eq continuous_norm continuous_const).measurableSet
    measurable_id measurable_const

private theorem norm_sphereFallback (hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖sphereFallback hd z‖ = 1 := by
  simp only [sphereFallback]
  split_ifs with h <;> simp [h]

private theorem algV_congr_init {Ω : Type*}
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ω : Ω} (h : v₀' ω = v₀ ω) : ∀ k, algV A v₀' y k ω = algV A v₀ y k ω
  | 0 => by simp [algV_zero, h]
  | k + 1 => by simp [algV_succ, algV_congr_init h k]

private theorem exists_unitSphere_proj_rates {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 1 ≤ d) {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P) :
    ∃ v₀' : Ω → EuclideanSpace ℝ (Fin d), (∀ ω, ‖v₀' ω‖ = 1) ∧ Measurable v₀' ∧
      (v₀' ⟂ᵢ[P] fun ω j ↦ y j ω) ∧ v₀' =ᵐ[P] v₀ ∧
      HasLaw v₀'
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        P := by
  let v₀' := sphereFallback hd ∘ v₀
  have hv₀'_meas : Measurable v₀' := (measurable_sphereFallback hd).comp hv₀_meas
  have hv₀'_ae : v₀' =ᵐ[P] v₀ := by
    filter_upwards [ae_norm_eq_one_uniformSphere hv₀_meas hv₀_law] with ω hω
    simp [v₀', sphereFallback, hω]
  exact ⟨v₀', fun ω ↦ norm_sphereFallback hd (v₀ ω), hv₀'_meas,
    hv₀_indep.comp (measurable_sphereFallback hd) measurable_id, hv₀'_ae,
    ⟨hv₀'_meas.aemeasurable, by rw [Measure.map_congr hv₀'_ae, hv₀_law.map_eq]⟩⟩

private theorem measurable_finset_inf' {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg : ∀ k, Measurable (g k)) (s : Finset ℕ) (hs : s.Nonempty) :
    Measurable (fun ω ↦ s.inf' hs (fun k ↦ g k ω)) := by
  revert hs
  classical
  induction s using Finset.induction with
  | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
      intro hs
      by_cases hs' : s.Nonempty
      · have hinj : (fun ω ↦ (insert a s).inf' hs (fun k ↦ g k ω)) =
            fun ω ↦ min (g a ω) (s.inf' hs' (fun k ↦ g k ω)) := funext fun ω ↦ by
          refine le_antisymm ?_ ?_
          · exact le_min (Finset.inf'_le _ (Finset.mem_insert_self a s))
              (Finset.le_inf' _ _ fun k hk ↦ Finset.inf'_le _ (Finset.mem_insert_of_mem hk))
          · refine Finset.le_inf' _ _ fun k hk ↦ ?_
            rcases Finset.mem_insert.mp hk with rfl | hks
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (Finset.inf'_le _ hks)
        rw [hinj]
        exact (hg a).min (ih hs')
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        subst hse
        simpa using hg a

private theorem norm_eigenvectorResidual_sq_le
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖eigenvectorResidual A v‖ ^ 2 ≤ (2 * ‖A‖ ^ 2) ^ 2 := by
  rw [eigenvectorResidual_apply]
  have h1 : ‖A.adjoint (A v)‖ ≤ ‖A‖ ^ 2 := by
    have hadj : ‖A.adjoint (A v)‖ ≤ ‖A‖ * ‖A v‖ := by
      simpa [ContinuousLinearMap.adjoint.norm_map A] using A.adjoint.le_opNorm (A v)
    have hAv : ‖A v‖ ≤ ‖A‖ := (A.le_opNorm v).trans_eq (by rw [hv, mul_one])
    exact hadj.trans ((mul_le_mul_of_nonneg_left hAv (norm_nonneg A)).trans_eq (sq ‖A‖).symm)
  have h2 : ‖‖A v‖ ^ 2 • v‖ ≤ ‖A‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hv, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm v).trans_eq (by rw [hv, mul_one])) 2
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2

private theorem integrable_res_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (k : ℕ) : Integrable (fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) P := by
  have hm : Measurable (fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) :=
    ((measurable_eigenvectorResidual A).comp (measurable_algV hv₀_meas hy_meas k)).norm.pow_const
      2
  exact Integrable.of_bound hm.aestronglyMeasurable ((2 * ‖A‖ ^ 2) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact norm_eigenvectorResidual_sq_le A (norm_algV hv₀ k ω))

private theorem integrable_min_res_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (n : ℕ) :
    Integrable (fun ω ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) P := by
  have hm : Measurable (fun ω ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) :=
    measurable_finset_inf' (fun k ↦
      ((measurable_eigenvectorResidual A).comp
        (measurable_algV hv₀_meas hy_meas k)).norm.pow_const 2)
      (Finset.Iic n) Finset.nonempty_Iic
  exact Integrable.of_bound hm.aestronglyMeasurable ((2 * ‖A‖ ^ 2) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ (Finset.Iic n).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) :=
        Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
      have hle : (Finset.Iic n).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) ≤
          ‖eigenvectorResidual A (algV A v₀ y 0 ω)‖ ^ 2 :=
        Finset.inf'_le _ (Finset.mem_Iic.mpr (Nat.zero_le n))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle.trans (norm_eigenvectorResidual_sq_le A (norm_algV hv₀ 0 ω)))

private theorem eigenvectorResidual_zero_of_fin_one
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ = 1) :
    eigenvectorResidual A v = 0 := by
  rw [eigenvectorResidual_eq_zero_iff hv]
  by_contra hns
  have h2 := two_le_of_not_isRightSingularVector hv hns
  omega

/-- Finite-horizon expectation minimum rate: for every dimension $d \ge 1$ and $n \in \mathbb{N}$,
the minimum expected squared eigenvector residual over $0 \le k \le n$ satisfies
$\min_{0 \le k \le n} \mathbb{E}[\|A^* A v^k - \|A v^k\|^2 v^k\|^2] \le
\frac{2 (d - 1) \|A\|^4}{n + 1}$. -/
theorem inf_integral_eigenvectorResidual_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / ((n : ℝ) + 1) := by
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · have hzero : (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) =
        fun _ ↦ (0 : ℝ) := funext fun k ↦ by
      have hres0 : ∀ ω, eigenvectorResidual A (algV A v₀ y k ω) = 0 :=
        fun ω ↦ eigenvectorResidual_zero_of_fin_one A (norm_algV hv₀ k ω)
      simp_rw [hres0]
      simp
    rw [hzero, Finset.inf'_const]
    norm_num
  · rw [le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hsum_le : ∑ _k ∈ Finset.Iic n, (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) ≤
        ∑ k ∈ Finset.Iic n, ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P :=
      Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
    rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_le
    exact hsum_le.trans (sum_integral_eigenvectorResidual_sq_le hd2 A hv₀ hv₀_meas hy_meas hy_indep
      hv₀_indep hy_law n)

/-- Finite-horizon expected minimum rate for the eigenvector residual: for every $d \ge 1$ and
$n \in \mathbb{N}$, $\mathbb{E}\!\left[\min_{0 \le k \le n} \|A^* A v^k - \|A v^k\|^2 v^k\|^2
\right] \le \frac{2 (d - 1) \|A\|^4}{n + 1}$. -/
theorem integral_min_eigenvectorResidual_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    ∫ ω, (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) ∂P ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / ((n : ℝ) + 1) := by
  have hle_each : ∫ ω, (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) ∂P ≤
      (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P) := by
    rw [Finset.le_inf'_iff]
    intro k hk
    exact integral_mono (integrable_min_res_sq A hv₀ hv₀_meas hy_meas n)
      (integrable_res_sq A hv₀ hv₀_meas hy_meas k)
      fun ω ↦ Finset.inf'_le (fun j ↦ ‖eigenvectorResidual A (algV A v₀ y j ω)‖ ^ 2) hk
  exact hle_each.trans (inf_integral_eigenvectorResidual_sq_le hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law n)

/-- Weakened $(d + 1)$-factor form of `integral_min_eigenvectorResidual_sq_le`, bounding the
expected finite-horizon minimum squared eigenvector residual by `2 * (d + 1) * ‖A‖^4 / (n + 1)`. -/
theorem integral_min_eigenvectorResidual_sq_le_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    ∫ ω, (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) ∂P ≤
      2 * ((d : ℝ) + 1) * ‖A‖ ^ 4 / ((n : ℝ) + 1) := by
  have hsharp := integral_min_eigenvectorResidual_sq_le hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law n
  have hnum : 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 ≤ 2 * ((d : ℝ) + 1) * ‖A‖ ^ 4 := by
    have hpow : 0 ≤ ‖A‖ ^ 4 := by positivity
    nlinarith
  exact hsharp.trans (div_le_div_of_nonneg_right hnum (by positivity))

/-- Expectation form of the finite-horizon eigenvector residual bound under uniform spherical
initialization. -/
theorem integral_min_eigenvectorResidual_sq_le_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    (n : ℕ) :
    ∫ ω, (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) ∂P ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / ((n : ℝ) + 1) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  have hae : (fun ω ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) =ᵐ[P]
      fun ω ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ ‖eigenvectorResidual A (algV A v₀' y k ω)‖ ^ 2) := by
    filter_upwards [hv₀'_ae] with ω hω
    congr 1
    funext k
    rw [algV_congr_init hω k]
  rw [integral_congr_ae hae]
  exact integral_min_eigenvectorResidual_sq_le hd A hv₀'_norm hv₀'_meas hy_meas hy_indep
    hv₀'_indep hy_law n

private theorem tendsto_add_one_mul_inf'_of_summable {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : Summable f) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (Finset.Iic n).inf' Finset.nonempty_Iic f) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hS : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, f k) atTop (𝓝 (∑' k, f k)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf_nn (∑' k, f k)).mp hsum.hasSum
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hS.cauchySeq (ε / 2) (half_pos hε)
  refine ⟨2 * N + 1, fun n hn ↦ ?_⟩
  have hnN : N ≤ n + 1 := by omega
  have hsum_tail : ∑ k ∈ Finset.Ico N (n + 1), f k < ε / 2 := by
    have hdist := hN (n + 1) hnN N le_rfl
    have hsub : ∑ k ∈ Finset.range (n + 1), f k - ∑ k ∈ Finset.range N, f k =
        ∑ k ∈ Finset.Ico N (n + 1), f k :=
      (Finset.sum_Ico_eq_sub f hnN).symm
    have hnn_sum : 0 ≤ ∑ k ∈ Finset.Ico N (n + 1), f k :=
      Finset.sum_nonneg fun k _ ↦ hf_nn k
    rw [Real.dist_eq, hsub, abs_of_nonneg hnn_sum] at hdist
    exact hdist
  set m_n := (Finset.Iic n).inf' Finset.nonempty_Iic f
  have hm_nn : 0 ≤ m_n := Finset.le_inf' _ _ fun k _ ↦ hf_nn k
  have hm_sum : ((n + 1 - N : ℕ) : ℝ) * m_n ≤ ∑ k ∈ Finset.Ico N (n + 1), f k := by
    calc ((n + 1 - N : ℕ) : ℝ) * m_n = ∑ _k ∈ Finset.Ico N (n + 1), m_n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico N (n + 1), f k :=
          Finset.sum_le_sum fun k hk ↦
            Finset.inf'_le f (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2))
  have hle_two : (n : ℝ) + 1 ≤ 2 * ((n + 1 - N : ℕ) : ℝ) := by
    have hnat : n + 1 ≤ 2 * (n + 1 - N) := by omega
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (n + 1 - N) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hprod_lt : ((n : ℝ) + 1) * m_n < ε := by
    calc ((n : ℝ) + 1) * m_n ≤ (2 * ((n + 1 - N : ℕ) : ℝ)) * m_n :=
          mul_le_mul_of_nonneg_right hle_two hm_nn
      _ = 2 * (((n + 1 - N : ℕ) : ℝ) * m_n) := by ring
      _ ≤ 2 * ∑ k ∈ Finset.Ico N (n + 1), f k :=
          mul_le_mul_of_nonneg_left hm_sum zero_le_two
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) hm_nn)]
  exact hprod_lt

private theorem isLittleO_inf'_of_summable {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : Summable f) :
    (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic f) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_add_one_mul_inf'_of_summable hf_nn hsum)
      (Metric.ball_mem_nhds 0 hc)] with n hn
  have hm_nn : 0 ≤ (Finset.Iic n).inf' Finset.nonempty_Iic f :=
    Finset.le_inf' _ _ fun k _ ↦ hf_nn k
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
  rw [abs_of_nonneg (mul_nonneg hpos.le hm_nn)] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg hm_nn, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hpos.le), ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith [hn.le]

/-- Almost-sure $o(1/n)$ asymptotic decay: almost surely,
$(n + 1) \min_{0 \le k \le n} \|A^* A v^k - \|A v^k\|^2 v^k\|^2 \to 0$ as $n \to \infty$. -/
theorem ae_tendsto_mul_min_eigenvectorResidual_sq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) atTop (𝓝 0) := by
  filter_upwards [ae_summable_eigenvectorResidual_sq hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hsum
  exact tendsto_add_one_mul_inf'_of_summable (fun _ ↦ sq_nonneg _) hsum

/-- Almost-sure asymptotic little-$o$ rate for the running minimum squared eigenvector residual. -/
theorem ae_isLittleO_min_eigenvectorResidual_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) =o[atTop]
        (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  filter_upwards [ae_summable_eigenvectorResidual_sq hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law] with ω hsum
  exact isLittleO_inf'_of_summable (fun _ ↦ sq_nonneg _) hsum

/-- Almost-sure asymptotic little-$o$ rate for the running minimum squared eigenvector residual
under uniform spherical initialization. -/
theorem ae_isLittleO_min_eigenvectorResidual_sq_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        P) :
    ∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
      (fun k ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2)) =o[atTop]
        (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  filter_upwards [hv₀'_ae, ae_isLittleO_min_eigenvectorResidual_sq hd A hv₀'_norm hv₀'_meas hy_meas
    hy_indep hv₀'_indep hy_law] with ω hω ho
  refine ho.congr' (Filter.Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  simp_rw [algV_congr_init hω]

end ResidualRates

/-! ### Finite-horizon Markov probability rates for the eigenvector residual -/

section MarkovProbabilityRates

private theorem prob_eigenvectorResidual_sq_ge_congr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hae : v₀' =ᵐ[P] v₀) (ε : ℝ) (k : ℕ) :
    P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} =
      P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀' y k ω)‖ ^ 2} := by
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  rw [algV_congr_init hω k]

private theorem prob_eigenvectorResidual_sq_lt_congr {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ v₀' : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hae : v₀' =ᵐ[P] v₀) (ε : ℝ) (k : ℕ) :
    P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 < ε} =
      P.real {ω | ‖eigenvectorResidual A (algV A v₀' y k ω)‖ ^ 2 < ε} := by
  refine measureReal_congr ?_
  filter_upwards [hae] with ω hω
  rw [algV_congr_init hω k]

private theorem prob_eigenvectorResidual_sq_lt_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j)) (k : ℕ) (ε : ℝ) :
    P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 < ε} =
      1 - P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} := by
  have hmeas : Measurable (fun ω ↦ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2) :=
    ((measurable_eigenvectorResidual A).comp (measurable_algV hv₀_meas hy_meas k)).norm.pow_const
      2
  have hs : MeasurableSet {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} :=
    measurableSet_le measurable_const hmeas
  have hcompl : {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 < ε} =
      {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hs]

/-- Finite-horizon Markov probability bound for the squared eigenvector residual: for every $d \ge
1$, $\varepsilon > 0$, and $n \in \mathbb{N}$,
$\min_{0 \le k \le n} \mathbb{P}(\|A^* A v^k - \|A v^k\|^2 v^k\|^2 \ge \varepsilon) \le
\frac{2 (d - 1) \|A\|^4}{(n + 1) \varepsilon}$. -/
theorem min_prob_eigenvectorResidual_sq_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2}) ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) := by
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_Iic
    (fun k ↦ ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P)
  have hmarkov : ε * P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
      ∫ ω, ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_res_sq (P := P) A hv₀ hv₀_meas hy_meas k) ε
  have hmin_int := inf_integral_eigenvectorResidual_sq_le hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law n
  rw [hk_eq] at hmin_int
  have hprob_le : P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) := by
    rw [← div_div, le_div_iff₀' hε]
    exact hmarkov.trans hmin_int
  exact (Finset.inf'_le _ hk).trans hprob_le

/-- Existential form of `min_prob_eigenvectorResidual_sq_ge_le`: for every $d \ge 1$,
$\varepsilon > 0$, and $n \in \mathbb{N}$, some index $k \le n$ satisfies
$\mathbb{P}(\|A^* A v^k - \|A v^k\|^2 v^k\|^2 \ge \varepsilon) \le
\frac{2 (d - 1) \|A\|^4}{(n + 1) \varepsilon}$. -/
theorem exists_prob_eigenvectorResidual_sq_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
        2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) := by
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_Iic
    (fun k ↦ P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2})
  exact ⟨k, hk, hk_eq ▸ min_prob_eigenvectorResidual_sq_ge_le hd A hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law hε n⟩

/-- Finite-horizon Markov probability bound for the squared eigenvector residual under uniform
spherical initialization. -/
theorem min_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (Finset.Iic n).inf' Finset.nonempty_Iic
        (fun k ↦ P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2}) ≤
      2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  have heq : (fun k ↦ P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2}) =
      fun k ↦ P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀' y k ω)‖ ^ 2} :=
    funext fun k ↦ prob_eigenvectorResidual_sq_ge_congr A hv₀'_ae ε k
  rw [heq]
  exact min_prob_eigenvectorResidual_sq_ge_le hd A hv₀'_norm hv₀'_meas hy_meas hy_indep
    hv₀'_indep hy_law hε n

/-- Existential finite-horizon Markov probability bound for the squared eigenvector residual under
uniform spherical initialization. -/
theorem exists_prob_eigenvectorResidual_sq_ge_le_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      P.real {ω | ε ≤ ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
        2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_ge_le hd A hv₀'_norm hv₀'_meas
    hy_meas hy_indep hv₀'_indep hy_law hε n
  exact ⟨k, hk, (prob_eigenvectorResidual_sq_ge_congr A hv₀'_ae ε k).symm ▸ hk_le⟩

/-- Tail probability bound at threshold $\varepsilon = (n + 1)^{-1/2}$: there exists $k \le n$ such
that $\mathbb{P}(\|A^* A v^k - \|A v^k\|^2 v^k\|^2 \ge (n + 1)^{-1/2}) \le
\frac{2 (d - 1) \|A\|^4}{\sqrt{n + 1}}$. -/
theorem exists_prob_eigenvectorResidual_sq_ge_sqrt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      P.real {ω | ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
          ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
        2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / √((n : ℝ) + 1) := by
  have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_ge_le hd A hv₀ hv₀_meas hy_meas
    hy_indep hv₀_indep hy_law hε n
  have hdenom : ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = √((n : ℝ) + 1) := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    calc ((n : ℝ) + 1) * (√((n : ℝ) + 1))⁻¹
        = (√((n : ℝ) + 1) * √((n : ℝ) + 1)) * (√((n : ℝ) + 1))⁻¹ := by
          rw [Real.mul_self_sqrt hx.le]
      _ = √((n : ℝ) + 1) := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hx).ne' _
  exact ⟨k, hk, hdenom ▸ hk_le⟩

/-- Complement $O((n + 1)^{-1/2})$ high-probability bound: for every $n \in \mathbb{N}$, there
exists $k \le n$ such that $\mathbb{P}(\|A^* A v^k - \|A v^k\|^2 v^k\|^2 < (n + 1)^{-1/2}) \ge
1 - \frac{2 (d - 1) \|A\|^4}{\sqrt{n + 1}}$. -/
theorem exists_prob_eigenvectorResidual_sq_lt_sqrt_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      1 - 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / √((n : ℝ) + 1) ≤
        P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 <
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))} := by
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_ge_sqrt_le hd A hv₀ hv₀_meas hy_meas
    hy_indep hv₀_indep hy_law n
  refine ⟨k, hk, ?_⟩
  rw [prob_eigenvectorResidual_sq_lt_eq_one_sub A hv₀_meas hy_meas k _]
  linarith

/-- Tail probability bound at threshold $\varepsilon = (n + 1)^{-1/2}$ under uniform spherical
initialization. -/
theorem exists_prob_eigenvectorResidual_sq_ge_sqrt_le_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      P.real {ω | ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
          ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2} ≤
        2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / √((n : ℝ) + 1) := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_ge_sqrt_le hd A hv₀'_norm hv₀'_meas
    hy_meas hy_indep hv₀'_indep hy_law n
  exact ⟨k, hk, (prob_eigenvectorResidual_sq_ge_congr A hv₀'_ae _ k).symm ▸ hk_le⟩

/-- Complement $O((n + 1)^{-1/2})$ high-probability bound under uniform spherical initialization. -/
theorem exists_prob_eigenvectorResidual_sq_lt_sqrt_ge_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    (n : ℕ) :
    ∃ k ∈ Finset.Iic n,
      1 - 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / √((n : ℝ) + 1) ≤
        P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 <
          ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))} := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_lt_sqrt_ge hd A hv₀'_norm hv₀'_meas
    hy_meas hy_indep hv₀'_indep hy_law n
  exact ⟨k, hk, (prob_eigenvectorResidual_sq_lt_congr A hv₀'_ae _ k).symm ▸ hk_le⟩

/-- Fixed-confidence $O(1 / n)$ error rate: for every $p \in (0, 1)$, there exists a constant
$C \ge 0$ such that for all $n \in \mathbb{N}$, some iterate $k \le n$ achieves squared eigenvector
residual below $\frac{C}{n + 1}$ with probability at least $1 - p$. -/
theorem exists_prob_eigenvectorResidual_sq_lt_of_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ k ∈ Finset.Iic n,
      1 - p ≤ P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 < C / ((n : ℝ) + 1)} := by
  let C : ℝ := (2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 + 1) / p
  have hd_sub : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hnum_pos : 0 < 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 + 1 := by positivity
  have hC_pos : 0 < C := div_pos hnum_pos hp₀
  refine ⟨C, hC_pos.le, fun n ↦ ?_⟩
  let ε : ℝ := C / ((n : ℝ) + 1)
  have hε : 0 < ε := div_pos hC_pos (by positivity)
  obtain ⟨k, hk, hk_le⟩ := exists_prob_eigenvectorResidual_sq_ge_le hd A hv₀ hv₀_meas hy_meas
    hy_indep hv₀_indep hy_law hε n
  have hdenom : p * (((n : ℝ) + 1) * ε) = 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 + 1 := by
    dsimp only [ε, C]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hp : p ≠ 0 := hp₀.ne'
    field_simp
  have hle_p : 2 * ((d : ℝ) - 1) * ‖A‖ ^ 4 / (((n : ℝ) + 1) * ε) ≤ p :=
    (div_le_iff₀ (mul_pos (by positivity) hε)).mpr (by linarith)
  refine ⟨k, hk, ?_⟩
  rw [prob_eigenvectorResidual_sq_lt_eq_one_sub A hv₀_meas hy_meas k ε]
  linarith

/-- Fixed-confidence $O(1 / n)$ error rate under uniform spherical initialization. -/
theorem exists_prob_eigenvectorResidual_sq_lt_of_prob_of_hasLaw_uniformSphere {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val) P)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ k ∈ Finset.Iic n,
      1 - p ≤ P.real {ω | ‖eigenvectorResidual A (algV A v₀ y k ω)‖ ^ 2 < C / ((n : ℝ) + 1)} := by
  obtain ⟨v₀', hv₀'_norm, hv₀'_meas, hv₀'_indep, hv₀'_ae, _⟩ :=
    exists_unitSphere_proj_rates hd hv₀_meas hv₀_indep hv₀_law
  obtain ⟨C, hC_nonneg, hrate⟩ := exists_prob_eigenvectorResidual_sq_lt_of_prob hd A hv₀'_norm
    hv₀'_meas hy_meas hy_indep hv₀'_indep hy_law hp₀ hp₁
  refine ⟨C, hC_nonneg, fun n ↦ ?_⟩
  obtain ⟨k, hk, hk_ge⟩ := hrate n
  exact ⟨k, hk, (prob_eigenvectorResidual_sq_lt_congr A hv₀'_ae _ k).symm ▸ hk_ge⟩

end MarkovProbabilityRates

/-! ### Sublinear stepsize decay $\min_{0 \le k \le n} |\tau_k| = O(n^{-1/2})$ -/

section StepsizeRates

private theorem eq_zero_of_inner_unit_fin_one {v x : EuclideanSpace ℝ (Fin 1)} (hv : ‖v‖ = 1)
    (hvx : ⟪v, x⟫_ℝ = 0) : x = 0 := by
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have htop : (ℝ ∙ v) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin])
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : x ∈ ℝ ∙ v)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hvx
  rw [hvx, zero_smul]

/-- Deterministic pathwise stepsize decay: whenever $\dim(\mathrm{leadingSingularSpace}\, A) = 1$
and a unit-norm trajectory $v^k$ converges to a unit leading right singular vector $v^*$, the
running minimum stepsize satisfies $\min_{0 \le k \le n} |\tau_k| = O(n^{-1/2})$. -/
theorem isBigO_min_abs_algTau_of_tendsto
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {Ω : Type*} {v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {ω : Ω}
    (hv_norm : ∀ k, ‖algV A v₀ y k ω‖ = 1)
    {v_star : EuclideanSpace ℝ (Fin d)} (hv_star_mem : v_star ∈ leadingSingularSpace A)
    (hv_star_norm : ‖v_star‖ = 1)
    (hconv : Tendsto (fun k ↦ algV A v₀ y k ω) atTop (𝓝 v_star)) :
    (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ |algTau A v₀ y k ω|))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hd1 : 1 ≤ d := by
    have hle := Submodule.finrank_le (leadingSingularSpace A)
    rw [hmult, finrank_euclideanSpace_fin] at hle
    exact hle
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · have htau0 : ∀ k, algTau A v₀ y k ω = 0 := fun k ↦ by
      have hx0 : algX A v₀ y k ω = 0 := by
        rw [algX_apply]
        exact eq_zero_of_inner_unit_fin_one (hv_norm k) (inner_orthSearchDir_left (hv_norm k) _)
      have ha0 : algA A v₀ y k ω = 0 := by
        rw [algA_apply, hx0, stepA_apply, map_zero, inner_zero_right]
      rw [algTau_apply]
      exact stepSize_of_stepA_eq_zero (by simpa [algA_apply] using ha0)
    refine Asymptotics.IsBigO.of_bound (0 : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
    have hmin0 : (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ |algTau A v₀ y k ω|) = 0 :=
      le_antisymm
        (Finset.inf'_le_of_le _ (Finset.mem_Iic.mpr (Nat.zero_le n))
          (by rw [htau0 0, abs_zero]))
        (Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _)
    rw [hmin0, norm_zero, zero_mul]
  · have hne : leadingSingularSpace A ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hmult
      omega
    have hv_star_ne : v_star ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_star_norm]; exact one_ne_zero)
    have hlead_span : leadingSingularSpace A = ℝ ∙ v_star :=
      (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_star_mem)
        (by rw [finrank_span_singleton hv_star_ne, hmult])).symm
    have hgap_pos : 0 < ‖A‖ ^ 2 - secondSingularValue A ^ 2 := sub_pos.mpr
      (pow_lt_pow_left₀ (secondSingularValue_lt_opNorm hd1 hne) (secondSingularValue_nonneg A)
        two_ne_zero)
    set c₀ : ℝ := (‖A‖ ^ 2 - secondSingularValue A ^ 2) / 2
    have hc₀_pos : 0 < c₀ := half_pos hgap_pos
    have hAv_sq_tend : Tendsto (fun k ↦ ‖A (algV A v₀ y k ω)‖ ^ 2) atTop (𝓝 (‖A‖ ^ 2)) := by
      have hAv : Tendsto (fun k ↦ A (algV A v₀ y k ω)) atTop (𝓝 (A v_star)) :=
        (A.continuous.tendsto v_star).comp hconv
      have hAv_star : ‖A v_star‖ = ‖A‖ :=
        (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hv_star_norm).mpr hv_star_mem
      simpa [hAv_star] using (continuous_norm.tendsto (A v_star)).comp hAv |>.pow 2
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ algX A v₀ y k ω
    let u : ℕ → ℝ := fun k ↦ ‖algV A v₀ y k ω - v_star‖ * ‖A‖ + secondSingularValue A
    have hx_bound : ∀ k, ‖A (x k)‖ ≤ u k := fun k ↦ by
      let α : ℝ := ⟪x k, v_star⟫_ℝ
      let w : EuclideanSpace ℝ (Fin d) := orthProjCompl v_star (x k)
      have hx_decomp : x k = α • v_star + w := by simp [α, w, orthProjCompl_apply]
      have hw_orth : w ∈ (leadingSingularSpace A)ᗮ :=
        hlead_span ▸ orthProjCompl_mem_orthogonal hv_star_norm (x k)
      have hvw : ⟪v_star, w⟫_ℝ = 0 := inner_orthProjCompl_left hv_star_norm (x k)
      have hx_norm_le : ‖x k‖ ≤ 1 := by
        rw [show x k = algX A v₀ y k ω from rfl, algX_apply]
        exact norm_orthSearchDir_le_one _ _
      have hw_norm_le : ‖w‖ ≤ 1 := by
        have hpyth : α ^ 2 + ‖w‖ ^ 2 = ‖x k‖ ^ 2 := by
          have h1 : ‖α • v_star + w‖ ^ 2 = ‖x k‖ ^ 2 := by rw [← hx_decomp]
          rwa [norm_add_sq_real, real_inner_smul_left, hvw, mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, hv_star_norm, mul_one, sq_abs] at h1
        have hle1 : ‖x k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (x k)]
        nlinarith [sq_nonneg α, norm_nonneg w]
      have hAw_le : ‖A w‖ ≤ secondSingularValue A :=
        (norm_apply_le_secondSingularValue_mul_norm hw_orth).trans
          (mul_le_of_le_one_right (secondSingularValue_nonneg A) hw_norm_le)
      have hα_le : |α| ≤ ‖algV A v₀ y k ω - v_star‖ := by
        have hvx_zero : ⟪x k, algV A v₀ y k ω⟫_ℝ = 0 := by
          dsimp only [x]
          rw [algX_apply, real_inner_comm]
          exact inner_orthSearchDir_left (hv_norm k) (y k ω)
        have hdiff_eq : α = ⟪x k, v_star - algV A v₀ y k ω⟫_ℝ := by
          rw [inner_sub_right, hvx_zero, sub_zero]
        rw [hdiff_eq]
        calc |⟪x k, v_star - algV A v₀ y k ω⟫_ℝ|
            ≤ ‖x k‖ * ‖v_star - algV A v₀ y k ω‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖v_star - algV A v₀ y k ω‖ :=
              mul_le_mul_of_nonneg_right hx_norm_le (norm_nonneg _)
          _ = ‖algV A v₀ y k ω - v_star‖ := by rw [one_mul, norm_sub_rev]
      calc ‖A (x k)‖ = ‖α • A v_star + A w‖ := by rw [hx_decomp, map_add, map_smul]
        _ ≤ ‖α • A v_star‖ + ‖A w‖ := norm_add_le _ _
        _ = |α| * ‖A v_star‖ + ‖A w‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖algV A v₀ y k ω - v_star‖ * ‖A‖ + secondSingularValue A := by
            have hAvs : ‖A v_star‖ = ‖A‖ :=
              (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hv_star_norm).mpr hv_star_mem
            rw [hAvs]
            exact add_le_add (mul_le_mul_of_nonneg_right hα_le (norm_nonneg A)) hAw_le
    have hu_sq_tend : Tendsto (fun k ↦ u k ^ 2) atTop (𝓝 (secondSingularValue A ^ 2)) := by
      have hdiff_tend : Tendsto (fun k ↦ ‖algV A v₀ y k ω - v_star‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hconv))
      have hu_tend : Tendsto u atTop (𝓝 (secondSingularValue A)) := by
        simpa using (hdiff_tend.mul tendsto_const_nhds).add tendsto_const_nhds
      exact hu_tend.pow 2
    have hev_v : ∀ᶠ k in atTop, ‖A‖ ^ 2 - c₀ / 2 < ‖A (algV A v₀ y k ω)‖ ^ 2 :=
      hAv_sq_tend (Ioi_mem_nhds (by linarith))
    have hev_u : ∀ᶠ k in atTop, u k ^ 2 < secondSingularValue A ^ 2 + c₀ / 2 :=
      hu_sq_tend (Iio_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_v.and hev_u)
    have hc₀_eq : 2 * c₀ = ‖A‖ ^ 2 - secondSingularValue A ^ 2 := by dsimp only [c₀]; ring
    have hb_neg : ∀ k, N ≤ k → algB A v₀ y k ω ≤ -c₀ := fun k hk ↦ by
      obtain ⟨hv_gt, hu_lt⟩ := hN k hk
      have hAx_sq : ‖A (x k)‖ ^ 2 ≤ u k ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx_bound k) 2
      rw [algB_apply, stepB_apply]
      change ‖A (x k)‖ ^ 2 - ‖A (algV A v₀ y k ω)‖ ^ 2 ≤ -c₀
      linarith [hc₀_eq]
    have htau_le : ∀ k, N ≤ k →
        c₀ * (algTau A v₀ y k ω) ^ 2 ≤ algA A v₀ y k ω * algTau A v₀ y k ω := fun k hk ↦ by
      rw [algTau_apply, algA_apply]
      exact mul_stepSize_sq_le_stepA_mul_stepSize hc₀_pos.le
        (by simpa [algB_apply] using hb_neg k hk)
    have hsum_ascent : ∀ n : ℕ,
        ∑ k ∈ Finset.Iic n, algA A v₀ y k ω * algTau A v₀ y k ω ≤ ‖A‖ ^ 2 := fun n ↦ by
      rw [sum_algA_mul_algTau_eq]
      have hle : ‖A (algV A v₀ y (n + 1) ω)‖ ≤ ‖A‖ :=
        (A.le_opNorm _).trans_eq (by rw [hv_norm (n + 1), mul_one])
      have hsq : ‖A (algV A v₀ y (n + 1) ω)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      linarith [sq_nonneg ‖A (algV A v₀ y 0 ω)‖]
    set C : ℝ := √(2 * ‖A‖ ^ 2 / c₀)
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 * N + 1)] with n hn
    set m_n := (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ |algTau A v₀ y k ω|)
    have hm_nn : 0 ≤ m_n := Finset.le_inf' _ _ fun _ _ ↦ abs_nonneg _
    have hm_sq : ∀ k ∈ Finset.Ico N (n + 1), m_n ^ 2 ≤ (algTau A v₀ y k ω) ^ 2 := fun k hk ↦ by
      have hle_abs : m_n ≤ |algTau A v₀ y k ω| :=
        Finset.inf'_le (fun j ↦ |algTau A v₀ y j ω|)
          (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2))
      have hpow := pow_le_pow_left₀ hm_nn hle_abs 2
      rwa [sq_abs] at hpow
    have hnN : N ≤ n + 1 := by omega
    have hsum_Ico : ((n + 1 - N : ℕ) : ℝ) * (c₀ * m_n ^ 2) ≤ ‖A‖ ^ 2 := by
      calc ((n + 1 - N : ℕ) : ℝ) * (c₀ * m_n ^ 2)
          = ∑ _k ∈ Finset.Ico N (n + 1), c₀ * m_n ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico N (n + 1), c₀ * (algTau A v₀ y k ω) ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hm_sq k hk) hc₀_pos.le
        _ ≤ ∑ k ∈ Finset.Ico N (n + 1), algA A v₀ y k ω * algTau A v₀ y k ω :=
            Finset.sum_le_sum fun k hk ↦ htau_le k (Finset.mem_Ico.mp hk).1
        _ ≤ ∑ k ∈ Finset.Iic n, algA A v₀ y k ω * algTau A v₀ y k ω :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2))
              (fun k _ _ ↦ by
                rw [algA_apply, algTau_apply]
                exact stepA_mul_stepSize_nonneg A _ _)
        _ ≤ ‖A‖ ^ 2 := hsum_ascent n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_two : (n : ℝ) ≤ 2 * ((n + 1 - N : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n + 1 - N) := by omega
      have hcast : ((n : ℕ) : ℝ) ≤ ((2 * (n + 1 - N) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hm_sq_le : m_n ^ 2 ≤ 2 * ‖A‖ ^ 2 / c₀ / (n : ℝ) := by
      have h1 : (n : ℝ) * (c₀ * m_n ^ 2) ≤ 2 * ‖A‖ ^ 2 := by
        calc (n : ℝ) * (c₀ * m_n ^ 2)
            ≤ 2 * ((n + 1 - N : ℕ) : ℝ) * (c₀ * m_n ^ 2) :=
              mul_le_mul_of_nonneg_right hn_le_two (mul_nonneg hc₀_pos.le (sq_nonneg m_n))
          _ = 2 * (((n + 1 - N : ℕ) : ℝ) * (c₀ * m_n ^ 2)) := by ring
          _ ≤ 2 * ‖A‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_Ico zero_le_two
      rw [le_div_iff₀ hn_pos, le_div_iff₀ hc₀_pos]
      nlinarith
    have hrhs_eq : √(2 * ‖A‖ ^ 2 / c₀ / (n : ℝ)) = C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow,
        div_eq_mul_inv]
    have hm_le : m_n ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc m_n = √(m_n ^ 2) := (Real.sqrt_sq hm_nn).symm
        _ ≤ √(2 * ‖A‖ ^ 2 / c₀ / (n : ℝ)) := Real.sqrt_le_sqrt hm_sq_le
        _ = C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := hrhs_eq
    have hrpow_nn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hn_pos.le _
    rwa [Real.norm_eq_abs, abs_of_nonneg hm_nn, Real.norm_eq_abs, abs_of_nonneg hrpow_nn]

/-- Almost-sure $O(n^{-1/2})$ stepsize decay under `NoHighMultSingularValue A` when
$\dim(\mathrm{leadingSingularSpace}\, A) = 1$. -/
theorem ae_isBigO_min_abs_algTau_of_noHighMult {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1) (hA : NoHighMultSingularValue A)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ ω, ‖v₀ ω‖ = 1) (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector A (v₀ ω)) :
    ∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ |algTau A v₀ y k ω|))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hd1 : 1 ≤ d := by
    have hle := Submodule.finrank_le (leadingSingularSpace A)
    rw [hmult, finrank_euclideanSpace_fin] at hle
    exact hle
  filter_upwards [ae_tendsto_algV_of_noHighMult hd1 A hmult hA hv₀ hv₀_meas hy_meas hy_indep
    hv₀_indep hy_law hv₀_ns] with ω ⟨v_star, hv_mem, hv_norm, hconv⟩
  exact isBigO_min_abs_algTau_of_tendsto hmult (fun k ↦ norm_algV hv₀ k ω) hv_mem hv_norm hconv

/-- Unconditional almost-sure $O(n^{-1/2})$ stepsize decay under uniform spherical initialization
whenever $\dim(\mathrm{leadingSingularSpace}\, A) = 1$. -/
theorem ae_isBigO_min_abs_algTau_of_hasLaw_uniformSphere {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map Subtype.val)
        P) :
    ∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic (fun k ↦ |algTau A v₀ y k ω|))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hd1 : 1 ≤ d := by
    have hle := Submodule.finrank_le (leadingSingularSpace A)
    rw [hmult, finrank_euclideanSpace_fin] at hle
    exact hle
  filter_upwards [ae_norm_eq_one_uniformSphere hv₀_meas hv₀_law,
    ae_tendsto_algV_of_hasLaw_uniformSphere hd1 A hmult hv₀_meas hy_meas hy_indep hv₀_indep
      hy_law hv₀_law] with ω hnorm ⟨v_star, hv_mem, hv_norm, hconv⟩
  have hv_all : ∀ k, ‖algV A v₀ y k ω‖ = 1 := fun k ↦ by
    induction k with
    | zero => rw [algV_zero]; exact hnorm
    | succ k ih => rw [algV_succ]; exact norm_gaussUpdate ih (y k ω)
  exact isBigO_min_abs_algTau_of_tendsto hmult hv_all hv_mem hv_norm hconv

end StepsizeRates

/-! ### Orthogonal deflation for subsequent singular values and singular vectors -/

section Deflation

/-- When the leading right singular space is one-dimensional and spanned by a unit vector $v_1$,
the operator norm of $A$ restricted to $(ℝ \cdot v_1)^\perp$ equals `secondSingularValue A`. -/
theorem opNorm_comp_subtypeL_orthogonal_eq_secondSingularValue
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_mem : v₁ ∈ leadingSingularSpace A) (hv₁_norm : ‖v₁‖ = 1) :
    ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ = secondSingularValue A := by
  have hd1 : 1 ≤ d := by
    have hle := Submodule.finrank_le (leadingSingularSpace A)
    rw [hmult, finrank_euclideanSpace_fin] at hle
    exact hle
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁_norm]; exact one_ne_zero)
  have hlead_span : leadingSingularSpace A = ℝ ∙ v₁ :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁_mem)
      (by rw [finrank_span_singleton hv₁_ne, hmult])).symm
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · have htop : (ℝ ∙ v₁) = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton hv₁_ne, finrank_euclideanSpace_fin])
    have horth_bot : (ℝ ∙ v₁)ᗮ = ⊥ := by rw [htop, Submodule.top_orthogonal_eq_bot]
    have hzero : A.comp (ℝ ∙ v₁)ᗮ.subtypeL = 0 := ContinuousLinearMap.ext fun w ↦ by
      have hw0 : (w : EuclideanSpace ℝ (Fin 1)) = 0 := by
        have hw_mem : (w : EuclideanSpace ℝ (Fin 1)) ∈ (⊥ : Submodule ℝ _) := horth_bot ▸ w.2
        rwa [Submodule.mem_bot] at hw_mem
      simp [Submodule.subtypeL_apply, hw0]
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1)) ≤ 1 := by
      rw [finrank_euclideanSpace_fin]
    rw [hzero, ContinuousLinearMap.opNorm_zero, secondSingularValue_def, hmult,
      A.toLinearMap.singularValues_of_finrank_le hfin]
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (secondSingularValue_nonneg A) fun w ↦ ?_
      have hw_orth : (w : EuclideanSpace ℝ (Fin d)) ∈ (leadingSingularSpace A)ᗮ := by
        rw [hlead_span]
        exact w.2
      simpa [Submodule.subtypeL_apply] using norm_apply_le_secondSingularValue_mul_norm hw_orth
    · have hpos_d : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [finrank_euclideanSpace_fin]; omega
      let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨0, hpos_d⟩
      let i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) := ⟨1, by
        rw [finrank_euclideanSpace_fin]; omega⟩
      let b₀ := A.toLinearMap.rightSingularBasis i₀
      let b₁ := A.toLinearMap.rightSingularBasis i₁
      have hb₀_lead : b₀ ∈ leadingSingularSpace A := by
        rw [← norm_apply_eq_opNorm_iff_mem_leadingSingularSpace
          (A.toLinearMap.rightSingularBasis.norm_eq_one i₀)]
        change ‖A.toLinearMap (A.toLinearMap.rightSingularBasis i₀)‖ = ‖A‖
        rw [A.toLinearMap.norm_apply_rightSingularBasis i₀]
        change A.toLinearMap.singularValues 0 = ‖A‖
        rw [← firstSingularValue_def, firstSingularValue_eq_opNorm A]
      have hb₀_ne : b₀ ≠ 0 := norm_ne_zero_iff.mp (by
        rw [A.toLinearMap.rightSingularBasis.norm_eq_one i₀]; exact one_ne_zero)
      have hlead_b₀ : leadingSingularSpace A = ℝ ∙ b₀ :=
        (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb₀_lead)
          (by rw [finrank_span_singleton hb₀_ne, hmult])).symm
      have hb₁_orth : b₁ ∈ (ℝ ∙ v₁)ᗮ := by
        rw [← hlead_span, hlead_b₀, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact A.toLinearMap.rightSingularBasis.orthonormal.2 (by simp [i₀, i₁, Fin.ext_iff])
      let w₁ : (ℝ ∙ v₁)ᗮ := ⟨b₁, hb₁_orth⟩
      have hw₁_norm : ‖w₁‖ = 1 := by
        rw [← Submodule.norm_coe w₁]
        change ‖b₁‖ = 1
        exact A.toLinearMap.rightSingularBasis.norm_eq_one i₁
      have hAw₁ : ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL w₁‖ = secondSingularValue A := by
        change ‖A.toLinearMap (A.toLinearMap.rightSingularBasis i₁)‖ = secondSingularValue A
        rw [A.toLinearMap.norm_apply_rightSingularBasis i₁, secondSingularValue_def, hmult]
      calc secondSingularValue A = ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL w₁‖ := hAw₁.symm
        _ ≤ ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ * ‖w₁‖ := (A.comp (ℝ ∙ v₁)ᗮ.subtypeL).le_opNorm w₁
        _ = ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ := by rw [hw₁_norm, mul_one]

/-- Orthogonal isometric identification `(ℝ ∙ v₁)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))`
when `‖v₁‖ = 1`. -/
noncomputable def orthComplIsometry {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_norm : ‖v₁‖ = 1) :
    (ℝ ∙ v₁)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (stdOrthonormalBasis ℝ (ℝ ∙ v₁)ᗮ).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fin.castOrderIso (finrank_orthogonal_span_singleton hv₁_norm)).toEquiv)

/-- Unfolds `orthComplIsometry`. -/
theorem orthComplIsometry_def {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_norm : ‖v₁‖ = 1) :
    orthComplIsometry hv₁_norm =
      (stdOrthonormalBasis ℝ (ℝ ∙ v₁)ᗮ).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Fin.castOrderIso (finrank_orthogonal_span_singleton hv₁_norm)).toEquiv) := by
  rfl

/-- Deflated operator on `EuclideanSpace ℝ (Fin (d - 1))` obtained by restricting `A` to
`(ℝ ∙ v₁)ᗮ` via the orthogonal isometry `orthComplIsometry`. -/
noncomputable def deflatedOp (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_norm : ‖v₁‖ = 1) :
    EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (A.comp (ℝ ∙ v₁)ᗮ.subtypeL).comp (orthComplIsometry hv₁_norm).symm.toContinuousLinearMap

/-- Unfolds `deflatedOp`. -/
theorem deflatedOp_def (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_norm : ‖v₁‖ = 1) :
    deflatedOp A hv₁_norm =
      (A.comp (ℝ ∙ v₁)ᗮ.subtypeL).comp
        (orthComplIsometry hv₁_norm).symm.toContinuousLinearMap := by
  rfl

/-- Evaluates `deflatedOp A hv₁_norm u`. -/
@[simp] theorem deflatedOp_apply (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_norm : ‖v₁‖ = 1)
    (u : EuclideanSpace ℝ (Fin (d - 1))) :
    deflatedOp A hv₁_norm u = A (((orthComplIsometry hv₁_norm).symm u : (ℝ ∙ v₁)ᗮ) :
      EuclideanSpace ℝ (Fin d)) := by
  rfl

/-- The operator norm of `deflatedOp A hv₁_norm` equals `secondSingularValue A` whenever
`leadingSingularSpace A` has dimension `1` and contains `v₁`. -/
theorem opNorm_deflatedOp {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_mem : v₁ ∈ leadingSingularSpace A) (hv₁_norm : ‖v₁‖ = 1) :
    ‖deflatedOp A hv₁_norm‖ = secondSingularValue A := by
  have heq : ‖deflatedOp A hv₁_norm‖ = ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _
          (norm_nonneg (A.comp (ℝ ∙ v₁)ᗮ.subtypeL)) fun u ↦ ?_
      have hu_norm : ‖((orthComplIsometry hv₁_norm).symm u : (ℝ ∙ v₁)ᗮ)‖ = ‖u‖ :=
        (orthComplIsometry hv₁_norm).symm.norm_map u
      rw [deflatedOp_apply]
      calc ‖A (((orthComplIsometry hv₁_norm).symm u : (ℝ ∙ v₁)ᗮ) : EuclideanSpace ℝ (Fin d))‖
          = ‖(A.comp (ℝ ∙ v₁)ᗮ.subtypeL) ((orthComplIsometry hv₁_norm).symm u)‖ := rfl
        _ ≤ ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ * ‖(orthComplIsometry hv₁_norm).symm u‖ :=
            (A.comp (ℝ ∙ v₁)ᗮ.subtypeL).le_opNorm _
        _ = ‖A.comp (ℝ ∙ v₁)ᗮ.subtypeL‖ * ‖u‖ := by rw [hu_norm]
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (deflatedOp A hv₁_norm)) fun w ↦ ?_
      let u := orthComplIsometry hv₁_norm w
      have hu_norm : ‖u‖ = ‖w‖ := (orthComplIsometry hv₁_norm).norm_map w
      have hwu : (orthComplIsometry hv₁_norm).symm u = w :=
        (orthComplIsometry hv₁_norm).symm_apply_apply w
      calc ‖(A.comp (ℝ ∙ v₁)ᗮ.subtypeL) w‖
          = ‖deflatedOp A hv₁_norm u‖ := by rw [deflatedOp_apply, hwu]; rfl
        _ ≤ ‖deflatedOp A hv₁_norm‖ * ‖u‖ := (deflatedOp A hv₁_norm).le_opNorm u
        _ = ‖deflatedOp A hv₁_norm‖ * ‖w‖ := by rw [hu_norm]
  exact heq.trans (opNorm_comp_subtypeL_orthogonal_eq_secondSingularValue hmult hv₁_mem hv₁_norm)

/-- Any unit vector `u` in `leadingSingularSpace (deflatedOp A hv₁_norm)` transports back to a
unit right singular vector of `A` orthogonal to `v₁` with singular value `secondSingularValue A`. -/
theorem isRightSingularVector_coe_deflatedOp
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_mem : v₁ ∈ leadingSingularSpace A) (hv₁_norm : ‖v₁‖ = 1)
    {u : EuclideanSpace ℝ (Fin (d - 1))} (hu_norm : ‖u‖ = 1)
    (hu_mem : u ∈ leadingSingularSpace (deflatedOp A hv₁_norm)) :
    let w : EuclideanSpace ℝ (Fin d) := ((orthComplIsometry hv₁_norm).symm u : (ℝ ∙ v₁)ᗮ)
    ⟪w, v₁⟫_ℝ = 0 ∧ ‖w‖ = 1 ∧ ‖A w‖ = secondSingularValue A ∧
      IsRightSingularVector A w ∧ A.adjoint (A w) = (secondSingularValue A ^ 2) • w := by
  let w_sub : (ℝ ∙ v₁)ᗮ := (orthComplIsometry hv₁_norm).symm u
  let w : EuclideanSpace ℝ (Fin d) := w_sub
  have hw_orth : ⟪w, v₁⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w_sub.2
  have hw_norm : ‖w‖ = 1 := by
    rw [Submodule.norm_coe]
    simpa [w_sub] using ((orthComplIsometry hv₁_norm).symm.norm_map u).trans hu_norm
  have hAw : ‖A w‖ = secondSingularValue A := by
    have h1 := (norm_apply_eq_opNorm_iff_mem_leadingSingularSpace hu_norm).mpr hu_mem
    rw [deflatedOp_apply, opNorm_deflatedOp hmult hv₁_mem hv₁_norm] at h1
    exact h1
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁_norm]; exact one_ne_zero)
  have hlead_span : leadingSingularSpace A = ℝ ∙ v₁ :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁_mem)
      (by rw [finrank_span_singleton hv₁_ne, hmult])).symm
  have hgram_orth : gramOp A w ∈ (ℝ ∙ v₁)ᗮ := by
    rw [← hlead_span, Submodule.mem_orthogonal]
    intro z hz
    have hsym : ⟪z, gramOp A w⟫_ℝ = ⟪gramOp A z, w⟫_ℝ := (isSymmetric_gramOp A z w).symm
    have hw_orth_lead : w ∈ (leadingSingularSpace A)ᗮ := by rw [hlead_span]; exact w_sub.2
    rw [hsym, gramOp_apply, (mem_leadingSingularSpace_iff A z).mp hz, real_inner_smul_left,
      (Submodule.mem_orthogonal (leadingSingularSpace A) w).mp hw_orth_lead z hz, mul_zero]
  have heig : A.adjoint (A w) = (secondSingularValue A ^ 2) • w := by
    have hu_eig := (mem_leadingSingularSpace_iff (deflatedOp A hv₁_norm) u).mp hu_mem
    rw [opNorm_deflatedOp hmult hv₁_mem hv₁_norm] at hu_eig
    refine ext_inner_right ℝ fun z ↦ ?_
    let z_sub : (ℝ ∙ v₁)ᗮ := (ℝ ∙ v₁)ᗮ.orthogonalProjectionOnto z
    have hz_orth : ⟪z - (z_sub : EuclideanSpace ℝ (Fin d)), w⟫_ℝ = 0 := by
      have hz_p := (ℝ ∙ v₁)ᗮ.starProjection_inner_eq_zero z w w_sub.2
      rwa [← Submodule.coe_orthogonalProjectionOnto_apply] at hz_p
    have hz_gram : ⟪z - (z_sub : EuclideanSpace ℝ (Fin d)), gramOp A w⟫_ℝ = 0 := by
      have hz_p := (ℝ ∙ v₁)ᗮ.starProjection_inner_eq_zero z (gramOp A w) hgram_orth
      rwa [← Submodule.coe_orthogonalProjectionOnto_apply] at hz_p
    have hin1 : ⟪gramOp A w, z⟫_ℝ = ⟪gramOp A w, (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm (gramOp A w) z,
        real_inner_comm (gramOp A w) (z_sub : EuclideanSpace ℝ (Fin d))] at hz_gram
      linarith
    have hin2 : ⟪(secondSingularValue A ^ 2) • w, z⟫_ℝ =
        ⟪(secondSingularValue A ^ 2) • w, (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm w z,
        real_inner_comm w (z_sub : EuclideanSpace ℝ (Fin d))] at hz_orth
      rw [real_inner_smul_left, real_inner_smul_left]
      rw [sub_eq_zero.mp hz_orth]
    have hin_sub : ⟪gramOp A w, (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ⟪(secondSingularValue A ^ 2) • w, (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      let z_euc := orthComplIsometry hv₁_norm z_sub
      have h1 : ⟪A w, A (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ =
          ⟪deflatedOp A hv₁_norm u, deflatedOp A hv₁_norm z_euc⟫_ℝ := by
        simp only [w, w_sub, z_euc, deflatedOp_apply, LinearIsometryEquiv.symm_apply_apply]
      have h2 : ⟪u, z_euc⟫_ℝ = ⟪w, (z_sub : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
        change ⟪u, orthComplIsometry hv₁_norm z_sub⟫_ℝ = ⟪w_sub, z_sub⟫_ℝ
        rw [← (orthComplIsometry hv₁_norm).apply_symm_apply u]
        exact (orthComplIsometry hv₁_norm).inner_map_map w_sub z_sub
      rw [inner_gramOp_left, h1, ← ContinuousLinearMap.adjoint_inner_left, hu_eig,
        real_inner_smul_left, h2, ← real_inner_smul_left]
    rw [← gramOp_apply, hin1, hin_sub, ← hin2]
  refine ⟨hw_orth, hw_norm, hAw, (isRightSingularVector_iff A w).mpr ⟨hw_norm, ?_⟩, heig⟩
  rw [hAw]; exact heig

/-- Almost-sure convergence of Algorithm 1 on `deflatedOp A hv₁_norm` to `secondSingularValue A`
when `2 ≤ d` and `leadingSingularSpace A` has dimension `1`. -/
theorem ae_tendsto_norm_deflatedOp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d)
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hmult : Module.finrank ℝ (leadingSingularSpace A) = 1)
    {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁_mem : v₁ ∈ leadingSingularSpace A) (hv₁_norm : ‖v₁‖ = 1)
    {v₀ : Ω → EuclideanSpace ℝ (Fin (d - 1))} {y : ℕ → Ω → EuclideanSpace ℝ (Fin (d - 1))}
    (hv₀_meas : Measurable v₀) (hy_meas : ∀ j, Measurable (y j))
    (hy_indep : iIndepFun y P) (hv₀_indep : v₀ ⟂ᵢ[P] fun ω j ↦ y j ω)
    (hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin (d - 1)))) P)
    (hv₀_law : HasLaw v₀
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d - 1)))).map
        Subtype.val) P) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖deflatedOp A hv₁_norm (algV (deflatedOp A hv₁_norm) v₀ y k ω)‖)
      atTop (𝓝 (secondSingularValue A)) := by
  have hd_sub : 1 ≤ d - 1 := by omega
  rw [← opNorm_deflatedOp hmult hv₁_mem hv₁_norm]
  exact ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere hd_sub (deflatedOp A hv₁_norm)
    hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_law

end Deflation

/-! ### Intended-domain joint non-vacuity witness -/

section JointNonVacuity

/-- Three-dimensional diagonal operator `diag(3, 2, 1)` on $\mathbb{R}^3$ with three distinct
strictly positive singular values. -/
noncomputable def diag321Op : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 (fun i ↦ (![3, 2, 1] i : ℝ) * x.ofLp i)
      map_add' x y := by ext i; simp [mul_add]
      map_smul' c x := by ext i; simp [mul_left_comm] }

/-- Unfolds `diag321Op`. -/
theorem diag321Op_def :
    diag321Op =
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (![3, 2, 1] i : ℝ) * x.ofLp i)
          map_add' := fun x y ↦ by ext i; simp [mul_add]
          map_smul' := fun c x ↦ by ext i; simp [mul_left_comm] } := by
  rfl

/-- Evaluates `diag321Op` at a vector. -/
@[simp] theorem diag321Op_apply (x : EuclideanSpace ℝ (Fin 3)) :
    diag321Op x = WithLp.toLp 2 (fun i ↦ (![3, 2, 1] i : ℝ) * x.ofLp i) := by
  rfl

private theorem gramOp_diag321Op_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (gramOp diag321Op x).ofLp i = (![3, 2, 1] i : ℝ) ^ 2 * x.ofLp i := by
  suffices h : gramOp diag321Op x =
      WithLp.toLp 2 (fun j ↦ (![3, 2, 1] j : ℝ) ^ 2 * x.ofLp j) by
    exact congrFun (congrArg WithLp.ofLp h) i
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_gramOp_left, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diag321Op_apply, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The operator norm of `diag321Op` is `3`. -/
@[simp] theorem opNorm_diag321Op : ‖diag321Op‖ = 3 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
  · have hsq : ‖diag321Op x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [diag321Op_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      norm_num
      nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    nlinarith [norm_nonneg (diag321Op x), norm_nonneg x]
  · let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg e₀]
    have himg : ‖diag321Op e₀‖ = 3 := by
      have hsq : ‖diag321Op e₀‖ ^ 2 = 9 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_three]; norm_num
      nlinarith [norm_nonneg (diag321Op e₀)]
    calc (3 : ℝ) = ‖diag321Op e₀‖ := himg.symm
      _ ≤ ‖diag321Op‖ * ‖e₀‖ := diag321Op.le_opNorm e₀
      _ = ‖diag321Op‖ := by rw [he₀, mul_one]

/-- Every eigenvalue of `gramOp diag321Op` has geometric multiplicity at most `1`. -/
theorem noHighMultSingularValue_diag321Op : NoHighMultSingularValue diag321Op := by
  rw [noHighMultSingularValue_def]
  intro μ _
  let k : Fin 3 := if μ = 9 then 0 else if μ = 4 then 1 else 2
  let f : Module.End.eigenspace (gramOp diag321Op).toLinearMap μ →ₗ[ℝ] ℝ :=
    { toFun u := u.1.ofLp k, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hinj : Function.Injective f := fun u w huv ↦ by
    have hu := Module.End.mem_eigenspace_iff.mp u.2
    have hw := Module.End.mem_eigenspace_iff.mp w.2
    have coord_eq : ∀ z : EuclideanSpace ℝ (Fin 3),
        (gramOp diag321Op).toLinearMap z = μ • z →
        (μ = 9 ∨ z.ofLp 0 = 0) ∧ (μ = 4 ∨ z.ofLp 1 = 0) ∧ (μ = 1 ∨ z.ofLp 2 = 0) := by
      intro z hz
      have hc0 := congrFun (congrArg WithLp.ofLp hz) 0
      have hc1 := congrFun (congrArg WithLp.ofLp hz) 1
      have hc2 := congrFun (congrArg WithLp.ofLp hz) 2
      change (gramOp diag321Op z).ofLp 0 = μ * z.ofLp 0 at hc0
      change (gramOp diag321Op z).ofLp 1 = μ * z.ofLp 1 at hc1
      change (gramOp diag321Op z).ofLp 2 = μ * z.ofLp 2 at hc2
      rw [gramOp_diag321Op_apply] at hc0 hc1 hc2
      norm_num at hc0 hc1 hc2
      refine ⟨?_, ?_, ?_⟩
      · by_cases h0 : z.ofLp 0 = 0
        · exact Or.inr h0
        · exact Or.inl (hc0.resolve_right h0).symm
      · by_cases h1 : z.ofLp 1 = 0
        · exact Or.inr h1
        · exact Or.inl (hc1.resolve_right h1).symm
      · by_cases h2 : z.ofLp 2 = 0
        · exact Or.inr h2
        · exact Or.inl (mul_right_cancel₀ h2 (by linarith))
    have huc := coord_eq u.1 hu
    have hwc := coord_eq w.1 hw
    have h0 : u.1.ofLp 0 = w.1.ofLp 0 := by
      by_cases h9 : μ = 9
      · have hk : k = 0 := ite_eq_left_iff.mpr fun h ↦ absurd h9 h
        simpa [f, hk] using huv
      · rw [huc.1.resolve_left h9, hwc.1.resolve_left h9]
    have h1 : u.1.ofLp 1 = w.1.ofLp 1 := by
      by_cases h4 : μ = 4
      · have hne9 : μ ≠ 9 := by rw [h4]; norm_num
        have hk : k = 1 :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hne9).trans
            (ite_eq_left_iff.mpr fun h ↦ absurd h4 h)
        simpa [f, hk] using huv
      · rw [huc.2.1.resolve_left h4, hwc.2.1.resolve_left h4]
    have h2 : u.1.ofLp 2 = w.1.ofLp 2 := by
      by_cases h1_eq : μ = 1
      · have hne9 : μ ≠ 9 := by rw [h1_eq]; norm_num
        have hne4 : μ ≠ 4 := by rw [h1_eq]; norm_num
        have hk : k = 2 :=
          (ite_eq_right_iff.mpr fun h ↦ absurd h hne9).trans
            (ite_eq_right_iff.mpr fun h ↦ absurd h hne4)
        simpa [f, hk] using huv
      · rw [huc.2.2.resolve_left h1_eq, hwc.2.2.resolve_left h1_eq]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hle :
      Module.finrank ℝ (Module.End.eigenspace (gramOp diag321Op).toLinearMap μ) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  omega

/-- The leading right singular space of `diag321Op` has dimension `1` and is spanned by `e₀`. -/
theorem finrank_leadingSingularSpace_diag321Op :
    Module.finrank ℝ (leadingSingularSpace diag321Op) = 1 := by
  let e : leadingSingularSpace diag321Op ≃ₗ[ℝ] ℝ :=
    { toFun u := u.1.ofLp 0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun r := ⟨WithLp.toLp 2 ![r, 0, 0], by
        rw [mem_leadingSingularSpace_iff, ← gramOp_apply]
        ext i
        change (gramOp diag321Op _).ofLp i = _
        rw [gramOp_diag321Op_apply, opNorm_diag321Op]
        fin_cases i <;> simp⟩
      left_inv u := by
        have hu := (mem_leadingSingularSpace_iff diag321Op u.1).mp u.2
        rw [← gramOp_apply, opNorm_diag321Op] at hu
        have h1 : u.1.ofLp 1 = 0 := by
          have hc := congrFun (congrArg WithLp.ofLp hu) 1
          change (gramOp diag321Op u.1).ofLp 1 = 3 ^ 2 * u.1.ofLp 1 at hc
          rw [gramOp_diag321Op_apply] at hc
          norm_num at hc; linarith
        have h2 : u.1.ofLp 2 = 0 := by
          have hc := congrFun (congrArg WithLp.ofLp hu) 2
          change (gramOp diag321Op u.1).ofLp 2 = 3 ^ 2 * u.1.ofLp 2 at hc
          rw [gramOp_diag321Op_apply] at hc
          norm_num at hc; linarith
        ext i
        fin_cases i <;> simp [h1, h2]
      right_inv _ := rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

/-- The second singular value of `diag321Op` equals `2`. -/
theorem secondSingularValue_diag321Op : secondSingularValue diag321Op = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_three]
    nlinarith [norm_nonneg e₀]
  have he₀_mem : e₀ ∈ leadingSingularSpace diag321Op := by
    rw [mem_leadingSingularSpace_iff, ← gramOp_apply]
    ext i
    change (gramOp diag321Op e₀).ofLp i = _
    rw [gramOp_diag321Op_apply, opNorm_diag321Op]
    fin_cases i <;> simp [e₀]
  rw [← opNorm_comp_subtypeL_orthogonal_eq_secondSingularValue
    finrank_leadingSingularSpace_diag321Op he₀_mem he₀_norm]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_) ?_
  · have hw0 : (w : EuclideanSpace ℝ (Fin 3)).ofLp 0 = 0 := by
      have hin := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
      simpa [e₀, dotProduct, Fin.sum_univ_three] using hin
    have hsq : ‖diag321Op (w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, ← Submodule.norm_coe w, EuclideanSpace.norm_sq_eq]
      simp only [diag321Op_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
        hw0]
      norm_num
      nlinarith [sq_nonneg ((w : EuclideanSpace ℝ (Fin 3)).ofLp 2)]
    change ‖diag321Op (w : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 * ‖w‖
    nlinarith [norm_nonneg (diag321Op (w : EuclideanSpace ℝ (Fin 3))), norm_nonneg w]
  · let e₁_vec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    have he₁_orth : e₁_vec ∈ (ℝ ∙ e₀)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [e₁_vec, e₀, dotProduct, Fin.sum_univ_three]
    let e₁ : (ℝ ∙ e₀)ᗮ := ⟨e₁_vec, he₁_orth⟩
    have he₁_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [← Submodule.norm_coe e₁, EuclideanSpace.norm_sq_eq]
        simp [e₁, e₁_vec, Fin.sum_univ_three]
      nlinarith [norm_nonneg e₁]
    have himg : ‖diag321Op.comp (ℝ ∙ e₀)ᗮ.subtypeL e₁‖ = 2 := by
      change ‖diag321Op e₁_vec‖ = 2
      have hsq : ‖diag321Op e₁_vec‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [e₁_vec, Fin.sum_univ_three]; norm_num
      nlinarith [norm_nonneg (diag321Op e₁_vec)]
    calc (2 : ℝ) = ‖diag321Op.comp (ℝ ∙ e₀)ᗮ.subtypeL e₁‖ := himg.symm
      _ ≤ ‖diag321Op.comp (ℝ ∙ e₀)ᗮ.subtypeL‖ * ‖e₁‖ :=
          (diag321Op.comp (ℝ ∙ e₀)ᗮ.subtypeL).le_opNorm e₁
      _ = ‖diag321Op.comp (ℝ ∙ e₀)ᗮ.subtypeL‖ := by rw [he₁_norm, mul_one]

/-- Intended-domain joint non-vacuity witness: on `CanonicalSampleSpace 3` equipped with
`canonicalProbMeasure 3`, `canonicalV₀ 3`, `canonicalY 3`, and the non-degenerate operator
`diag321Op`, all algorithm hypotheses hold jointly and yield almost-sure norm and vector
convergence, finite-horizon expectation residual bounds, $o(1/n)$ residual minimum decay, and
$O(n^{-1/2})$ stepsize minimum decay. -/
theorem intended_domain_joint_pipeline :
    let P := canonicalProbMeasure 3
    let v₀ := canonicalV₀ 3
    let y := canonicalY 3
    IsProbabilityMeasure P ∧
      diag321Op ≠ 0 ∧
      ‖diag321Op‖ = 3 ∧
      secondSingularValue diag321Op = 2 ∧
      NoHighMultSingularValue diag321Op ∧
      Module.finrank ℝ (leadingSingularSpace diag321Op) = 1 ∧
      (∀ ω, ‖v₀ ω‖ = 1) ∧
      (∀ᵐ ω ∂P, ¬ IsRightSingularVector diag321Op (v₀ ω)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖diag321Op (algV diag321Op v₀ y k ω)‖) atTop (𝓝 3)) ∧
      (∀ᵐ ω ∂P, ∃ v_star ∈ leadingSingularSpace diag321Op, ‖v_star‖ = 1 ∧
        Tendsto (fun k ↦ algV diag321Op v₀ y k ω) atTop (𝓝 v_star)) ∧
      (∀ n : ℕ, ∫ ω, (Finset.Iic n).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual diag321Op (algV diag321Op v₀ y k ω)‖ ^ 2) ∂P ≤
        2 * ((3 : ℝ) - 1) * 3 ^ 4 / ((n : ℝ) + 1)) ∧
      (∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
          (fun k ↦ ‖eigenvectorResidual diag321Op (algV diag321Op v₀ y k ω)‖ ^ 2)) =o[atTop]
        (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) ∧
      (∀ᵐ ω ∂P, (fun n : ℕ ↦ (Finset.Iic n).inf' Finset.nonempty_Iic
          (fun k ↦ |algTau diag321Op v₀ y k ω|)) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  have hd : 1 ≤ (3 : ℕ) := by omega
  have hd2 : 2 ≤ (3 : ℕ) := by omega
  let P := canonicalProbMeasure 3
  let v₀ := canonicalV₀ 3
  let y := canonicalY 3
  have instP : IsProbabilityMeasure P := instIsProbabilityMeasureCanonicalProbMeasure hd
  have hne_op : diag321Op ≠ 0 := fun h0 ↦ by
    have hnorm : ‖diag321Op‖ = 0 := by rw [h0, norm_zero]
    rw [opNorm_diag321Op] at hnorm
    norm_num at hnorm
  have hlead_ne_top : leadingSingularSpace diag321Op ≠ ⊤ :=
    noHighMultSingularValue_diag321Op.leadingSingularSpace_ne_top hd
  have hv₀_law := hasLaw_canonicalV₀ hd
  have hy_law : ∀ j, HasLaw (y j) (stdGaussian (EuclideanSpace ℝ (Fin 3))) P := hasLaw_canonicalY hd
  have hy_indep := iIndepFun_canonicalY hd
  have hv₀_indep := indepFun_canonicalV₀_Y hd
  have hv₀_meas := measurable_canonicalV₀ 3
  have hy_meas := measurable_canonicalY 3
  have hv₀_ns : ∀ᵐ ω ∂P, ¬ IsRightSingularVector diag321Op (v₀ ω) :=
    ae_not_isRightSingularVector_of_hasLaw_uniformSphere hd2 hlead_ne_top hv₀_law
  refine ⟨instP, hne_op, opNorm_diag321Op, secondSingularValue_diag321Op,
    noHighMultSingularValue_diag321Op, finrank_leadingSingularSpace_diag321Op, norm_canonicalV₀,
    hv₀_ns, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [opNorm_diag321Op] using ae_tendsto_norm_apply_algV_of_hasLaw_uniformSphere hd
      diag321Op hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_law
  · exact ae_tendsto_algV_of_hasLaw_uniformSphere hd diag321Op
      finrank_leadingSingularSpace_diag321Op hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_law
  · intro n
    simpa [opNorm_diag321Op] using integral_min_eigenvectorResidual_sq_le hd diag321Op
      norm_canonicalV₀ hv₀_meas hy_meas hy_indep hv₀_indep hy_law n
  · exact ae_isLittleO_min_eigenvectorResidual_sq hd diag321Op norm_canonicalV₀ hv₀_meas hy_meas
      hy_indep hv₀_indep hy_law
  · exact ae_isBigO_min_abs_algTau_of_hasLaw_uniformSphere diag321Op
      finrank_leadingSingularSpace_diag321Op hv₀_meas hy_meas hy_indep hv₀_indep hy_law hv₀_law

end JointNonVacuity

end Papers.arxiv_2410_08297
end
