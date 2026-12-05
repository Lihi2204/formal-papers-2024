module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.StochasticCalculus

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.TimeAverage

/-!
# Linear Mean-Field Forward SDE Well-Posedness and Exponential Energy Helpers

Exponentially weighted $L^2$ energy estimates, geometric $L^2$ convergence helpers, and global
well-posedness, $\mathcal{S}^2$ a priori bounds, uniqueness, and linearity for linear mean-field
forward stochastic differential equations on `[0, T]` under standard Lean axioms, supporting
Sections 2–4 of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of mean-field
backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Exponential-energy & $L^2$-convergence helpers**:
  `Papers.arxiv_2412_20650.integrable_exp_mul_norm_sq`,
  `Papers.arxiv_2412_20650.exp_energy_sandwich`,
  `Papers.arxiv_2412_20650.integral_exp_weighted_norm_sq_eq`,
  `Papers.arxiv_2412_20650.exists_memProgressiveL2_of_geometric`,
  `Papers.arxiv_2412_20650.ae_eq_of_expectedTimeEnergy_sub_le_zero`,
  `Papers.arxiv_2412_20650.ae_timeMeasure_of_ae_Icc`,
  `Papers.arxiv_2412_20650.ae_timeMeasure_norm_le_of_memDetLinfty`,
  `Papers.arxiv_2412_20650.exists_common_det_bound_four`,
  `Papers.arxiv_2412_20650.ae_prod_eq_of_ae_eq_on_Icc`,
  `Papers.arxiv_2412_20650.expectedProcess_congr_ae_prod`,
  `Papers.arxiv_2412_20650.expectedProcess_add_ae_time`,
  `Papers.arxiv_2412_20650.expectedProcess_sub_ae_time`,
  `Papers.arxiv_2412_20650.integral_exp_add_norm_sq_le`,
  `Papers.arxiv_2412_20650.integral_exp_matVecMul_mean_sq_le`,
  `Papers.arxiv_2412_20650.integral_exp_ito_bounds`.
- **Linear mean-field forward SDE**:
  `Papers.arxiv_2412_20650.meanFieldSDEDrift`,
  `Papers.arxiv_2412_20650.meanFieldSDEDiff`,
  `Papers.arxiv_2412_20650.IsMeanFieldLinearSDESol`,
  `Papers.arxiv_2412_20650.isMeanFieldLinearSDESol_zero`,
  `Papers.arxiv_2412_20650.exists_isMeanFieldLinearSDESol`,
  `Papers.arxiv_2412_20650.exists_sSup_bound_isMeanFieldLinearSDESol`,
  `Papers.arxiv_2412_20650.IsMeanFieldLinearSDESol.ae_eq_on_Icc`,
  `Papers.arxiv_2412_20650.IsMeanFieldLinearSDESol.add`,
  `Papers.arxiv_2412_20650.IsMeanFieldLinearSDESol.smul`,
  `Papers.arxiv_2412_20650.IsMeanFieldLinearSDESol.sub`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`): linear mean-field forward SDE
  well-posedness and energy estimates supporting Sections 3–4 (`lines 376–382, 1080–1095`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section MeanFieldSDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. Exponential-Energy & Space-Time $L^2$-Convergence Helpers -/

/-- Integrability of `exp (γ * t) * ‖u t ω‖ ^ 2` for `u ∈ MemProgressiveL2 ℱ P T`. -/
theorem integrable_exp_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} (γ : ℝ) {u : ℝ≥0 → Ω → E} (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2)
      ((timeMeasure T).prod P) := by
  have hu_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa [Function.uncurry] using
      memLp_one_iff_integrable.mp (hu.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  refine (hu_sq.const_mul (max 1 (Real.exp (γ * T)))).mono'
    ((Real.measurable_exp.comp ((measurable_const.mul NNReal.continuous_coe.measurable).comp
      measurable_fst)).aestronglyMeasurable.mul hu_sq.aestronglyMeasurable) ?_
  filter_upwards [ae_prod_le_of_timeMeasure P T] with p hpT
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases le_total 0 γ with hγ | hγ
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpT) hγ)).trans
      (le_max_right _ _)
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hγ p.1.coe_nonneg)).trans
      (le_max_left _ _)

/-- Equivalence inequalities between `expectedTimeEnergy P T u` and its `exp (±β t)`-weighted
variants for `β ≥ 0`. -/
theorem exp_energy_sandwich {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} {β : ℝ} (hβ : 0 ≤ β) {u : ℝ≥0 → Ω → E} (hu : MemProgressiveL2 ℱ P T u) :
    (expectedTimeEnergy P T u ≤ Real.exp (β * T) *
      ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) ∧
    (∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      expectedTimeEnergy P T u) ∧
    (expectedTimeEnergy P T u ≤
      ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) ∧
    (∫ p, Real.exp (β * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      Real.exp (β * T) * expectedTimeEnergy P T u) := by
  have hu_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa [Function.uncurry] using
      memLp_one_iff_integrable.mp (hu.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [expectedTimeEnergy_apply, ← integral_const_mul]
    refine integral_mono_ae hu_sq ((integrable_exp_mul_norm_sq (-β) hu).const_mul _) ?_
    filter_upwards [ae_prod_le_of_timeMeasure P T] with p hpT
    have h1 : 1 ≤ Real.exp (β * T) * Real.exp (-β * (p.1 : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [NNReal.coe_le_coe.mpr hpT])
    nlinarith [sq_nonneg ‖u p.1 p.2‖]
  · rw [expectedTimeEnergy_apply]
    exact integral_mono (integrable_exp_mul_norm_sq (-β) hu) hu_sq fun p ↦ by
      have h1 : Real.exp (-β * (p.1 : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [p.1.coe_nonneg])
      nlinarith [sq_nonneg ‖u p.1 p.2‖]
  · rw [expectedTimeEnergy_apply]
    exact integral_mono hu_sq (integrable_exp_mul_norm_sq β hu) fun p ↦ by
      have h1 : 1 ≤ Real.exp (β * (p.1 : ℝ)) := Real.one_le_exp (by nlinarith [p.1.coe_nonneg])
      nlinarith [sq_nonneg ‖u p.1 p.2‖]
  · rw [expectedTimeEnergy_apply, ← integral_const_mul]
    refine integral_mono_ae (integrable_exp_mul_norm_sq β hu) (hu_sq.const_mul _) ?_
    filter_upwards [ae_prod_le_of_timeMeasure P T] with p hpT
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpT) hβ))
      (sq_nonneg _)

/-- Exponentially weighted expected squared-norm Itô identity on `[0, T]`. -/
theorem integral_exp_weighted_norm_sq_eq {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsVecItoProcessOn hW T X₀ b σ X) (γ : ℝ) :
    Real.exp (γ * T) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P =
      ∫ p, Real.exp (γ * (p.1 : ℝ)) *
        (γ * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2)
        ∂((timeMeasure T).prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX := (h.memContinuousL2 hc).memProgressiveL2
  let k (i : Fin d) (p : ℝ≥0 × Ω) : ℝ :=
    2 * ((X p.1 p.2).ofLp i * (b p.1 p.2).ofLp i) + ((σ p.1 p.2).ofLp i) ^ 2
  have hk_int (i : Fin d) : Integrable (k i) ((timeMeasure T).prod P) :=
    (((memLp_coord_timeMeasure le_rfl hX.2 i).integrable_mul
      (memLp_coord_timeMeasure le_rfl h.memProgressiveL2_drift.2 i)).const_mul 2).add
      ((memLp_coord_timeMeasure le_rfl h.memProgressiveL2_diffusion.2 i).integrable_sq)
  have hterm_int (i : Fin d) : Integrable (fun p : ℝ≥0 × Ω ↦
      Real.exp (γ * (p.1 : ℝ)) * (γ * ((X p.1 p.2).ofLp i) ^ 2 + k i p))
      ((timeMeasure T).prod P) := by
    have hXi := integrable_exp_mul_norm_sq γ (memProgressiveL2_iff_forall_coord.mp hX i)
    have hki := (hk_int i).norm.const_mul (max 1 (Real.exp (γ * T)))
    have hae_exp : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        Real.exp (γ * (p.1 : ℝ)) ≤ max 1 (Real.exp (γ * T)) :=
      (ae_prod_le_of_timeMeasure P T).mono fun p hpT ↦ by
        rcases le_total 0 γ with hγ | hγ
        · exact (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hpT) hγ)).trans (le_max_right _ _)
        · exact (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg hγ p.1.coe_nonneg)).trans (le_max_left _ _)
    have hprod_ki : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (γ * (p.1 : ℝ)) * k i p)
        ((timeMeasure T).prod P) :=
      hki.mono' ((Real.measurable_exp.comp ((measurable_const.mul
        NNReal.continuous_coe.measurable).comp measurable_fst)).aestronglyMeasurable.mul
        (hk_int i).aestronglyMeasurable) (hae_exp.mono fun p hp ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_right hp (norm_nonneg (k i p)))
    exact ((hXi.const_mul γ).add hprod_ki).congr (.of_forall fun p ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]; ring)
  have hcoord (i : Fin d) :
      Real.exp (γ * T) * (∫ ω, ((X T ω).ofLp i) ^ 2 ∂P) - ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P =
        ∫ p, Real.exp (γ * (p.1 : ℝ)) * (γ * ((X p.1 p.2).ofLp i) ^ 2 + k i p)
          ∂((timeMeasure T).prod P) := by
    obtain ⟨bi, σi, hbi, hσi, hi⟩ := h.2.2.2.2.2 i
    let f : ℝ → ℝ := fun r ↦ Real.exp (γ * r)
    let f' : ℝ → ℝ := fun r ↦ Real.exp (γ * r) * γ
    have hf : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) T) s := fun s _ ↦
      ((((hasDerivAt_id s).const_mul γ).exp.congr_deriv (by
        change Real.exp (γ * s) * (γ * 1) = f' s; simp [f'])).hasDerivWithinAt)
    have hf' : ContinuousOn f' (Icc (0 : ℝ) T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
        |>.continuousOn
    have hdet := hi.integral_mul_det_eq hc hi T hf hf'
    simp only [f, f', mul_zero, Real.exp_zero, one_mul, min_self, ← sq] at hdet
    have hset : ∫ s in Ioc (0 : ℝ) T,
        (Real.exp (γ * s) * γ * ∫ ω, ((X (min s.toNNReal T) ω).ofLp i) ^ 2 ∂P +
          Real.exp (γ * s) * ∫ ω, ((X (min s.toNNReal T) ω).ofLp i * bi s.toNNReal ω +
            bi s.toNNReal ω * (X (min s.toNNReal T) ω).ofLp i + σi s.toNNReal ω ^ 2) ∂P) =
        ∫ s in Ioc (0 : ℝ) T, (Real.exp (γ * (s.toNNReal : ℝ)) * γ *
            ∫ ω, ((X (min s.toNNReal T) ω).ofLp i) ^ 2 ∂P +
          Real.exp (γ * (s.toNNReal : ℝ)) *
            ∫ ω, ((X (min s.toNNReal T) ω).ofLp i * bi s.toNNReal ω +
              bi s.toNNReal ω * (X (min s.toNNReal T) ω).ofLp i + σi s.toNNReal ω ^ 2) ∂P) :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [Real.coe_toNNReal s hs.1.le]
    rw [hdet, hset, ← integral_timeMeasure_eq_setIntegral T (fun u : ℝ≥0 ↦
      Real.exp (γ * (u : ℝ)) * γ * ∫ ω, ((X (min u T) ω).ofLp i) ^ 2 ∂P +
        Real.exp (γ * (u : ℝ)) * ∫ ω, ((X (min u T) ω).ofLp i * bi u ω +
          bi u ω * (X (min u T) ω).ofLp i + σi u ω ^ 2) ∂P),
      integral_prod _ (hterm_int i)]
    refine integral_congr_ae ?_
    have hX_int : Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).ofLp i) ^ 2)
        ((timeMeasure T).prod P) :=
      (memLp_coord_timeMeasure le_rfl hX.2 i).integrable_sq
    filter_upwards [ae_timeMeasure_mem_Ioc T, Measure.ae_ae_of_ae_prod hbi,
      Measure.ae_ae_of_ae_prod hσi, hX_int.prod_right_ae, (hk_int i).prod_right_ae]
      with u hu hbu hσu hXu hku
    have heq_in : (fun ω ↦ (X (min u T) ω).ofLp i * bi u ω + bi u ω * (X (min u T) ω).ofLp i +
        σi u ω ^ 2) =ᵐ[P] fun ω ↦ k i (u, ω) := by
      filter_upwards [hbu, hσu] with ω h1 h2
      dsimp only [Function.uncurry, k] at h1 h2 ⊢
      rw [min_eq_left hu.2, h1, h2]; ring
    rw [integral_congr_ae (.of_forall fun ω ↦ by rw [min_eq_left hu.2]),
      integral_congr_ae heq_in, integral_const_mul,
      integral_add (hXu.const_mul γ) hku, integral_const_mul]
    ring
  have hsum_XT : ∑ i : Fin d, ∫ ω, ((X T ω).ofLp i) ^ 2 ∂P = ∫ ω, ‖X T ω‖ ^ 2 ∂P := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      ((h.memContinuousL2 hc).memAtTimeL2 le_rfl |>.coord i).2.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω ↦ (EuclideanSpace.real_norm_sq_eq (X T ω)).symm)
  have hsum_X0 : ∑ i : Fin d, ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P = ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (h.memAtTimeL2_init.coord i).2.integrable_sq]
    exact integral_congr_ae (.of_forall fun ω ↦ (EuclideanSpace.real_norm_sq_eq (X₀ ω)).symm)
  calc Real.exp (γ * T) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - ∫ ω, ‖X₀ ω‖ ^ 2 ∂P
      = ∑ i : Fin d, (Real.exp (γ * T) * (∫ ω, ((X T ω).ofLp i) ^ 2 ∂P) -
          ∫ ω, ((X₀ ω).ofLp i) ^ 2 ∂P) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_XT, hsum_X0]
    _ = ∑ i : Fin d, ∫ p, Real.exp (γ * (p.1 : ℝ)) * (γ * ((X p.1 p.2).ofLp i) ^ 2 + k i p)
          ∂((timeMeasure T).prod P) := Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = ∫ p, (∑ i : Fin d, Real.exp (γ * (p.1 : ℝ)) * (γ * ((X p.1 p.2).ofLp i) ^ 2 + k i p))
          ∂((timeMeasure T).prod P) :=
        (integral_finsetSum Finset.univ fun i _ ↦ hterm_int i).symm
    _ = _ := integral_congr_ae (.of_forall fun p ↦ by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          EuclideanSpace.real_norm_sq_eq, k, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp_rw [mul_comm ((b p.1 p.2).ofLp _) ((X p.1 p.2).ofLp _)]
        ring)

/-- Completeness of `MemProgressiveL2` along geometrically Cauchy sequences with step energy
`≤ C * (1 / 4) ^ k`. -/
theorem exists_memProgressiveL2_of_geometric {T : ℝ≥0}
    {Z : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : ∀ k, MemProgressiveL2 ℱ P T (Z k))
    {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ k, expectedTimeEnergy P T (Z (k + 1) - Z k) ≤ C * (1 / 4 : ℝ) ^ k) :
    ∃ ZLim : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), MemProgressiveL2 ℱ P T ZLim ∧
      Tendsto (fun k ↦ expectedTimeEnergy P T (Z k - ZLim)) atTop (𝓝 0) := by
  let μ := (timeMeasure T).prod P
  let uLp (k : ℕ) : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := (hZ k).2.toLp (Function.uncurry (Z k))
  have hdist (k : ℕ) : dist (uLp k) (uLp (k + 1)) ≤ Real.sqrt C * (1 / 2 : ℝ) ^ k := by
    rw [dist_comm, dist_eq_norm, ← ((hZ (k + 1)).2.toLp_sub (hZ k).2)]
    have hsq : ‖((hZ (k + 1)).2.sub (hZ k).2).toLp
        (Function.uncurry (Z (k + 1)) - Function.uncurry (Z k))‖ ^ 2 ≤
        (Real.sqrt C * (1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [MemLp.norm_toLp_sq, mul_pow, Real.sq_sqrt hC,
        show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4) ^ k by
          rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
      simpa only [expectedTimeEnergy_apply, Function.uncurry, Pi.sub_apply] using hstep k
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) (Real.sqrt C) (by norm_num) hdist)
  have hg_eLp : Tendsto (fun k ↦ eLpNorm (Function.uncurry (Z k) - ⇑g) 2 μ) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' uLp g).mp hg).congr fun k ↦
      eLpNorm_congr_ae (((hZ k).2.coeFn_toLp).sub (.rfl : (⇑g : _ → _) =ᵐ[μ] ⇑g))
  obtain ⟨ns, _, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hg_eLp).exists_seq_tendsto_ae
  let ZLim : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 fun i : Fin d ↦
    (Filter.limsup (fun m ↦ (((Z (ns m) t ω).ofLp i : ℝ) : EReal)) atTop).toReal
  have hprog : IsProgMeasurableOn ℱ T ZLim :=
    isProgMeasurableOn_of_forall_coord fun i t ht ↦
      (Measurable.limsup fun m ↦ continuous_coe_real_ereal.measurable.comp
        (((hZ (ns m)).1.coord i t ht).measurable)).ereal_toReal.stronglyMeasurable
  have hZLim_ae : Function.uncurry ZLim =ᵐ[μ] ⇑g := by
    filter_upwards [hns_ae] with p hp; ext i
    have hpi : Tendsto (fun m ↦ (((Z (ns m) p.1 p.2).ofLp i : ℝ) : EReal)) atTop
        (𝓝 (((g p).ofLp i : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).tendsto (g p)).comp hp)
    change (Filter.limsup (fun m ↦ (((Z (ns m) p.1 p.2).ofLp i : ℝ) : EReal)) atTop).toReal = _
    rw [hpi.limsup_eq, EReal.toReal_coe]
  have hZLim_lp : MemProgressiveL2 ℱ P T ZLim := ⟨hprog, (Lp.memLp g).ae_eq hZLim_ae.symm⟩
  have hg_eq : g = hZLim_lp.2.toLp (Function.uncurry ZLim) :=
    Lp.ext (hZLim_ae.symm.trans hZLim_lp.2.coeFn_toLp.symm)
  refine ⟨ZLim, hZLim_lp, ?_⟩
  have hnorm_tend : Tendsto (fun k ↦ ‖uLp k - hZLim_lp.2.toLp (Function.uncurry ZLim)‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using ((hg.sub (tendsto_const_nhds (x := g))).norm.pow 2).congr fun k ↦ by rw [hg_eq]
  exact hnorm_tend.congr fun k ↦ by
    rw [← (hZ k).2.toLp_sub hZLim_lp.2, MemLp.norm_toLp_sq, expectedTimeEnergy_apply]; rfl

/-- Almost-everywhere equality on `(timeMeasure T).prod P` from
`expectedTimeEnergy P T (u - v) ≤ 0`. -/
theorem ae_eq_of_expectedTimeEnergy_sub_le_zero {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} {u v : ℝ≥0 → Ω → E} (hu : MemProgressiveL2 ℱ P T u)
    (hv : MemProgressiveL2 ℱ P T v) (hle : expectedTimeEnergy P T (u - v) ≤ 0) :
    Function.uncurry u =ᵐ[(timeMeasure T).prod P] Function.uncurry v := by
  have h0 : expectedTimeEnergy P T (u - v) = 0 :=
    le_antisymm hle (expectedTimeEnergy_nonneg _ _ _)
  have h0' : ∫ p : ℝ≥0 × Ω, ‖Function.uncurry (u - v) p‖ ^ 2 ∂((timeMeasure T).prod P) = 0 := by
    simpa only [expectedTimeEnergy_apply, Function.uncurry] using h0
  have hnorm0 : ‖(hu.sub hv).2.toLp (Function.uncurry (u - v))‖ = 0 :=
    sq_eq_zero_iff.mp ((MemLp.norm_toLp_sq (hu.sub hv).2).trans h0')
  filter_upwards [(hu.sub hv).2.coeFn_toLp,
    Lp.coeFn_zero E 2 ((timeMeasure T).prod P)] with p hp h0p
  rw [norm_eq_zero.mp hnorm0] at hp; exact sub_eq_zero.mp (hp.symm.trans h0p)

/-- Transfers an almost-everywhere property on `Icc 0 T` (for Lebesgue measure) to
`timeMeasure T`. -/
theorem ae_timeMeasure_of_ae_Icc {T : ℝ≥0} {Q : ℝ → Prop}
    (hQ : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), Q s) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), Q (t : ℝ) := by
  have hmap : ∀ᵐ r : ℝ ∂Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T), Q r := by
    rw [map_coe_timeMeasure T]; exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hQ
  exact ae_of_ae_map NNReal.continuous_coe.aemeasurable hmap

/-- Transfers a uniform norm bound on `Icc 0 T` to `timeMeasure T`. -/
theorem ae_timeMeasure_norm_le_of_memDetLinfty {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} {M : ℝ → E} {C : ℝ} (hC : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), ‖M s‖ ≤ C) :
    ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖M (t : ℝ)‖ ≤ C :=
  ae_timeMeasure_of_ae_Icc hC

/-- Extracts a common `timeMeasure T`-a.e. norm bound for four `MemDetLinfty` matrix functions. -/
theorem exists_common_det_bound_four {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A)
    (hAHat : MemDetLinfty T AHat) (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat) :
    ∃ L ≥ 0, (∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖A (t : ℝ)‖ ≤ L) ∧
      (∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖AHat (t : ℝ)‖ ≤ L) ∧
      (∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖C (t : ℝ)‖ ≤ L) ∧
      (∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖CHat (t : ℝ)‖ ≤ L) := by
  obtain ⟨c₁, hc₁0, hc₁⟩ := hA.exists_ae_norm_le; obtain ⟨c₂, _, hc₂⟩ := hAHat.exists_ae_norm_le
  obtain ⟨c₃, _, hc₃⟩ := hC.exists_ae_norm_le; obtain ⟨c₄, _, hc₄⟩ := hCHat.exists_ae_norm_le
  refine ⟨max (max c₁ c₂) (max c₃ c₄), hc₁0.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₁).mono fun _ h ↦
      h.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₂).mono fun _ h ↦
      h.trans ((le_max_right _ _).trans (le_max_left _ _)),
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₃).mono fun _ h ↦
      h.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (ae_timeMeasure_norm_le_of_memDetLinfty hc₄).mono fun _ h ↦
      h.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Converts pathwise equality on `Icc 0 T` to product-measure a.e. equality on
`(timeMeasure T).prod P`. -/
theorem ae_prod_eq_of_ae_eq_on_Icc {E : Type*} {T : ℝ≥0} {X Y : ℝ≥0 → Ω → E}
    (h : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X t ω = Y t ω) :
    Function.uncurry X =ᵐ[(timeMeasure T).prod P] Function.uncurry Y := by
  filter_upwards [ae_prod_le_of_timeMeasure P T,
    Measure.quasiMeasurePreserving_snd.ae h] with p hpT hω
  exact hω p.1 ⟨zero_le, hpT⟩

/-- Congruence of `expectedProcess` on `timeMeasure T` under product-measure a.e. equality. -/
theorem expectedProcess_congr_ae_prod [SFinite P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (h : Function.uncurry u =ᵐ[(timeMeasure T).prod P] Function.uncurry v) :
    ∀ᵐ t ∂(timeMeasure T), expectedProcess P u t = expectedProcess P v t :=
  (Measure.ae_ae_of_ae_prod h).mono fun t ht ↦ by
    rw [expectedProcess_apply, expectedProcess_apply]; exact integral_congr_ae ht

/-- Additivity of `expectedProcess` on `timeMeasure T` for `MemProgressiveL2` processes. -/
theorem expectedProcess_add_ae_time [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (u + v) t = expectedProcess P u t + expectedProcess P v t := by
  filter_upwards [(memLp_one_iff_integrable.mp (hu.2.mono_exponent one_le_two)).prod_right_ae,
    (memLp_one_iff_integrable.mp (hv.2.mono_exponent one_le_two)).prod_right_ae] with t htu htv
  simp only [expectedProcess_apply, Pi.add_apply]; exact integral_add htu htv

/-- Subtraction compatibility of `expectedProcess` on `timeMeasure T` for `MemProgressiveL2`
processes. -/
theorem expectedProcess_sub_ae_time [IsFiniteMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ≥0} {u v : ℝ≥0 → Ω → E}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P u t - expectedProcess P v t = expectedProcess P (u - v) t := by
  filter_upwards [(memLp_one_iff_integrable.mp (hu.2.mono_exponent one_le_two)).prod_right_ae,
    (memLp_one_iff_integrable.mp (hv.2.mono_exponent one_le_two)).prod_right_ae] with t htu htv
  simp only [expectedProcess_apply, Pi.sub_apply]; exact (integral_sub htu htv).symm

/-- Triangle bound for the exponentially weighted space-time $L^2$ energy of a sum. -/
theorem integral_exp_add_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} (γ : ℝ) {u v : ℝ≥0 → Ω → E}
    (hu : MemProgressiveL2 ℱ P T u) (hv : MemProgressiveL2 ℱ P T v) :
    ∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2 + v p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      2 * (∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        2 * ∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖v p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  have h1 := integrable_exp_mul_norm_sq γ hu; have h2 := integrable_exp_mul_norm_sq γ hv
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono (integrable_exp_mul_norm_sq γ (hu.add hv))
    ((h1.const_mul 2).add (h2.const_mul 2)) fun p ↦ ?_
  have hn := norm_add_le (u p.1 p.2) (v p.1 p.2)
  have hle : ‖u p.1 p.2 + v p.1 p.2‖ ^ 2 ≤ 2 * ‖u p.1 p.2‖ ^ 2 + 2 * ‖v p.1 p.2‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u p.1 p.2‖ - ‖v p.1 p.2‖), norm_nonneg (u p.1 p.2 + v p.1 p.2)]
  change Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2 + v p.1 p.2‖ ^ 2 ≤
    2 * (Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2) +
      2 * (Real.exp (γ * (p.1 : ℝ)) * ‖v p.1 p.2‖ ^ 2)
  nlinarith [Real.exp_nonneg (γ * (p.1 : ℝ))]

/-- Exponentially weighted space-time $L^2$ energy bound for `M u + \widehat{M} \mathbb{E}[u]`
via Jensen's inequality. -/
theorem integral_exp_matVecMul_mean_sq_le [IsProbabilityMeasure P] {k l : ℕ} {T : ℝ≥0}
    (γ : ℝ) {M MHat : ℝ → Matrix (Fin k) (Fin l) ℝ} {L : ℝ}
    (hM : MemDetLinfty T M) (hMHat : MemDetLinfty T MHat)
    (hML : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖M (t : ℝ)‖ ≤ L)
    (hMHatL : ∀ᵐ t : ℝ≥0 ∂(timeMeasure T), ‖MHat (t : ℝ)‖ ≤ L)
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin l)} (hu : MemProgressiveL2 ℱ P T u) :
    ∫ p, Real.exp (γ * (p.1 : ℝ)) *
        ‖matVecMul (M (p.1 : ℝ)) (u p.1 p.2) +
          matVecMul (MHat (p.1 : ℝ)) (expectedProcess P u p.1)‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      4 * L ^ 2 * ∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖u p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  let w : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin k) := fun t ω ↦
    matVecMul (M (t : ℝ)) (u t ω) + matVecMul (MHat (t : ℝ)) (expectedProcess P u t)
  have hw_int : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (γ * (p.1 : ℝ)) * ‖w p.1 p.2‖ ^ 2)
      ((timeMeasure T).prod P) :=
    integrable_exp_mul_norm_sq γ ((hu.matVecMul hM).add (hu.expectedProcess.matVecMul hMHat))
  have hu_int := integrable_exp_mul_norm_sq γ hu
  have hu_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖u p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa [Function.uncurry] using
      memLp_one_iff_integrable.mp (hu.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  change ∫ p, Real.exp (γ * (p.1 : ℝ)) * ‖w p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤ _
  rw [integral_prod _ hw_int, integral_prod _ hu_int, ← integral_const_mul]
  refine integral_mono_ae hw_int.integral_prod_left (hu_int.integral_prod_left.const_mul _) ?_
  filter_upwards [hML, hMHatL,
    (memLp_one_iff_integrable.mp (hu.2.mono_exponent one_le_two)).prod_right_ae,
    hu_sq.prod_right_ae, hw_int.prod_right_ae] with t htM htMH hu1 hu2 hwt
  have hjensen : ‖expectedProcess P u t‖ ^ 2 ≤ ∫ ω, ‖u t ω‖ ^ 2 ∂P := by
    rw [expectedProcess_apply]
    have hcomp : (fun ω ↦ ‖u t ω‖ ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ ‖u t ω‖) := rfl
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans
      ((convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (.of_forall fun ω ↦ norm_nonneg (u t ω)) hu1.norm (hcomp ▸ hu2))
  have hpt (ω : Ω) :
      ‖w t ω‖ ^ 2 ≤ 2 * L ^ 2 * ‖u t ω‖ ^ 2 + 2 * L ^ 2 * ∫ ω', ‖u t ω'‖ ^ 2 ∂P := by
    have h1 : ‖w t ω‖ ≤ L * ‖u t ω‖ + L * ‖expectedProcess P u t‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right htM (norm_nonneg _)))
        ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right htMH (norm_nonneg _))))
    have h2 : (L * ‖u t ω‖ + L * ‖expectedProcess P u t‖) ^ 2 ≤
        2 * L ^ 2 * ‖u t ω‖ ^ 2 + 2 * L ^ 2 * ‖expectedProcess P u t‖ ^ 2 := by
      nlinarith [sq_nonneg (L * ‖u t ω‖ - L * ‖expectedProcess P u t‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjensen (by positivity))))
  have hrhs_int : Integrable (fun ω ↦ Real.exp (γ * (t : ℝ)) *
      (2 * L ^ 2 * ‖u t ω‖ ^ 2 + 2 * L ^ 2 * ∫ ω', ‖u t ω'‖ ^ 2 ∂P)) P :=
    ((hu2.const_mul (2 * L ^ 2)).add (integrable_const _)).const_mul _
  calc ∫ ω, Real.exp (γ * (t : ℝ)) * ‖w t ω‖ ^ 2 ∂P
      ≤ ∫ ω, Real.exp (γ * (t : ℝ)) *
          (2 * L ^ 2 * ‖u t ω‖ ^ 2 + 2 * L ^ 2 * ∫ ω', ‖u t ω'‖ ^ 2 ∂P) ∂P :=
        integral_mono hwt hrhs_int fun ω ↦ mul_le_mul_of_nonneg_left (hpt ω) (Real.exp_nonneg _)
    _ = 4 * L ^ 2 * ∫ ω, Real.exp (γ * (t : ℝ)) * ‖u t ω‖ ^ 2 ∂P := by
        rw [integral_const_mul, integral_add (hu2.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul]; ring

private lemma two_mul_inner_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ : 0 < β) (x y : E) :
    2 * |⟪x, y⟫_ℝ| ≤ (β / 2) * ‖x‖ ^ 2 + (2 / β) * ‖y‖ ^ 2 := by
  have hsq : 0 ≤ (β * ‖x‖ - 2 * ‖y‖) ^ 2 := sq_nonneg _
  have h1 : 4 * β * (‖x‖ * ‖y‖) ≤ β ^ 2 * ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 := by nlinarith
  have h2 : 2 * (‖x‖ * ‖y‖) ≤ (β / 2) * ‖x‖ ^ 2 + (2 / β) * ‖y‖ ^ 2 := by
    have := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * β by positivity)
    have hL : 4 * β * (‖x‖ * ‖y‖) / (2 * β) = 2 * (‖x‖ * ‖y‖) := by field_simp [hβ.ne']; ring
    have hR : (β ^ 2 * ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2) / (2 * β) =
        (β / 2) * ‖x‖ ^ 2 + (2 / β) * ‖y‖ ^ 2 := by field_simp [hβ.ne']; ring
    linarith
  nlinarith [abs_real_inner_le_norm x y]

/-- Forward (`exp (-β t)`) and backward (`exp (β t)`) exponentially weighted Itô energy
estimates for `IsVecItoProcessOn`. -/
theorem integral_exp_ito_bounds {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsVecItoProcessOn hW T X₀ b σ X) {β : ℝ} (hβ : 0 < β) :
    ((β / 2) * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
        ∫ ω, ‖X₀ ω‖ ^ 2 ∂P +
          (2 / β) * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) +
          ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) ∧
    (∫ ω, ‖X₀ ω‖ ^ 2 ∂P +
        (β / 2) * ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) +
        ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      Real.exp (β * T) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) +
        (2 / β) * ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX := (h.memContinuousL2 hc).memProgressiveL2
  have hF_int (γ : ℝ) : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (γ * (p.1 : ℝ)) *
      (γ * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2))
      ((timeMeasure T).prod P) := by
    have hXi := integrable_exp_mul_norm_sq γ hX
    have hbi := integrable_exp_mul_norm_sq γ h.memProgressiveL2_drift
    have hσi := integrable_exp_mul_norm_sq γ h.memProgressiveL2_diffusion
    have hin : Integrable (fun p : ℝ≥0 × Ω ↦ Real.exp (γ * (p.1 : ℝ)) *
        (2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ)) ((timeMeasure T).prod P) := by
      refine (hXi.add hbi).mono'
        ((Real.measurable_exp.comp ((measurable_const.mul NNReal.continuous_coe.measurable).comp
          measurable_fst)).aestronglyMeasurable.mul
            ((hX.2.integrable_inner h.memProgressiveL2_drift.2).aestronglyMeasurable.const_mul 2))
        (.of_forall fun p ↦ ?_)
      change ‖Real.exp (γ * (p.1 : ℝ)) * (2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ)‖ ≤
        Real.exp (γ * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 + Real.exp (γ * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 := two_mul_inner_young (show (0 : ℝ) < 2 by norm_num) (X p.1 p.2) (b p.1 p.2)
      norm_num at h2
      nlinarith [Real.exp_nonneg (γ * (p.1 : ℝ))]
    exact (((hXi.const_mul γ).add hin).add hσi).congr
      (.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)
  constructor
  · have hito := integral_exp_weighted_norm_sq_eq hc h (-β)
    have hT_nn : 0 ≤ Real.exp (-β * T) * ∫ ω, ‖X T ω‖ ^ 2 ∂P :=
      mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hG1 := (integrable_exp_mul_norm_sq (-β) hX).const_mul (-(β / 2))
    have hG2 := (integrable_exp_mul_norm_sq (-β) h.memProgressiveL2_drift).const_mul (2 / β)
    have hσi := integrable_exp_mul_norm_sq (-β) h.memProgressiveL2_diffusion
    have hle : ∫ p, Real.exp (-β * (p.1 : ℝ)) *
          ((-β) * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2)
          ∂((timeMeasure T).prod P) ≤
        ∫ p, ((-(β / 2) * (Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) +
          (2 / β) * (Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) +
          Real.exp (-β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) :=
      integral_mono (hF_int (-β)) ((hG1.add hG2).add hσi) fun p ↦ by
        have hy := (show 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ ≤ 2 * |⟪X p.1 p.2, b p.1 p.2⟫_ℝ| by
          nlinarith [le_abs_self (⟪X p.1 p.2, b p.1 p.2⟫_ℝ)]).trans
          (two_mul_inner_young hβ (X p.1 p.2) (b p.1 p.2))
        have := mul_le_mul_of_nonneg_left
          (show (-β) * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2 ≤
            -(β / 2) * ‖X p.1 p.2‖ ^ 2 + (2 / β) * ‖b p.1 p.2‖ ^ 2 + ‖σ p.1 p.2‖ ^ 2 by linarith)
          (Real.exp_nonneg (-β * (p.1 : ℝ)))
        linarith
    have h12 : Integrable (fun p : ℝ≥0 × Ω ↦
        -(β / 2) * (Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) +
          (2 / β) * (Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
      hG1.add hG2
    have hsplit : ∫ p, ((-(β / 2) * (Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) +
          (2 / β) * (Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) +
          Real.exp (-β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) =
        -(β / 2) * (∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
          (2 / β) * (∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
          ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
      rw [integral_add h12 hσi, integral_add hG1 hG2, integral_const_mul, integral_const_mul]
    linarith
  · have hito := integral_exp_weighted_norm_sq_eq hc h β
    have hG1 := (integrable_exp_mul_norm_sq β hX).const_mul (β / 2)
    have hG2 := (integrable_exp_mul_norm_sq β h.memProgressiveL2_drift).const_mul (2 / β)
    have hσi := integrable_exp_mul_norm_sq β h.memProgressiveL2_diffusion
    have hge : ∫ p, (((β / 2) * (Real.exp (β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) -
          (2 / β) * (Real.exp (β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) +
          Real.exp (β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) ≤
        ∫ p, Real.exp (β * (p.1 : ℝ)) *
          (β * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2)
          ∂((timeMeasure T).prod P) :=
      integral_mono ((hG1.sub hG2).add hσi) (hF_int β) fun p ↦ by
        have hy : -(2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ) ≤
            (β / 2) * ‖X p.1 p.2‖ ^ 2 + (2 / β) * ‖b p.1 p.2‖ ^ 2 :=
          (show -(2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ) ≤ 2 * |⟪X p.1 p.2, b p.1 p.2⟫_ℝ| by
            nlinarith [neg_le_abs (⟪X p.1 p.2, b p.1 p.2⟫_ℝ)]).trans
            (two_mul_inner_young hβ (X p.1 p.2) (b p.1 p.2))
        have := mul_le_mul_of_nonneg_left
          (show (β / 2) * ‖X p.1 p.2‖ ^ 2 - (2 / β) * ‖b p.1 p.2‖ ^ 2 + ‖σ p.1 p.2‖ ^ 2 ≤
            β * ‖X p.1 p.2‖ ^ 2 + 2 * ⟪X p.1 p.2, b p.1 p.2⟫_ℝ + ‖σ p.1 p.2‖ ^ 2 by linarith)
          (Real.exp_nonneg (β * (p.1 : ℝ)))
        linarith
    have h12 : Integrable (fun p : ℝ≥0 × Ω ↦
        (β / 2) * (Real.exp (β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) -
          (2 / β) * (Real.exp (β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
      hG1.sub hG2
    have hsplit : ∫ p, (((β / 2) * (Real.exp (β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2) -
          (2 / β) * (Real.exp (β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2)) +
          Real.exp (β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2) ∂((timeMeasure T).prod P) =
        (β / 2) * (∫ p, Real.exp (β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) -
          (2 / β) * (∫ p, Real.exp (β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
          ∫ p, Real.exp (β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
      rw [integral_add h12 hσi, integral_sub hG1 hG2, integral_const_mul, integral_const_mul]
    linarith

/-! ### 2. Linear Mean-Field Forward SDE Well-Posedness -/

/-- Drift `A(t) X(t) + \widehat{A}(t) \mathbb{E}[X(t)] + b(t)` of a linear mean-field SDE. -/
def meanFieldSDEDrift (P : Measure Ω) (A AHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul (A (t : ℝ)) (X t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P X t) + b t ω

/-- Definitional expansion of `meanFieldSDEDrift`. -/
theorem meanFieldSDEDrift_def (P : Measure Ω) (A AHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    meanFieldSDEDrift P A AHat b X = fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (A (t : ℝ)) (X t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P X t) +
        b t ω := by rfl

/-- Pointwise evaluation of `meanFieldSDEDrift`. -/
@[simp, grind =] theorem meanFieldSDEDrift_apply (P : Measure Ω)
    (A AHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (b X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : meanFieldSDEDrift P A AHat b X t ω =
      matVecMul (A (t : ℝ)) (X t ω) + matVecMul (AHat (t : ℝ)) (expectedProcess P X t) +
        b t ω := by rfl

/-- Diffusion `C(t) X(t) + \widehat{C}(t) \mathbb{E}[X(t)] + \sigma(t)` of a linear mean-field
SDE. -/
def meanFieldSDEDiff (P : Measure Ω) (C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  matVecMul (C (t : ℝ)) (X t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P X t) + σ t ω

/-- Definitional expansion of `meanFieldSDEDiff`. -/
theorem meanFieldSDEDiff_def (P : Measure Ω) (C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    meanFieldSDEDiff P C CHat σ X = fun (t : ℝ≥0) (ω : Ω) ↦
      matVecMul (C (t : ℝ)) (X t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P X t) +
        σ t ω := by rfl

/-- Pointwise evaluation of `meanFieldSDEDiff`. -/
@[simp, grind =] theorem meanFieldSDEDiff_apply (P : Measure Ω)
    (C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (ω : Ω) : meanFieldSDEDiff P C CHat σ X t ω =
      matVecMul (C (t : ℝ)) (X t ω) + matVecMul (CHat (t : ℝ)) (expectedProcess P X t) +
        σ t ω := by rfl

private lemma memProgressiveL2_meanFieldSDEDrift [IsProbabilityMeasure P] {T : ℝ≥0}
    {A AHat : ℝ → Matrix (Fin d) (Fin d) ℝ} (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    {b X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hb : MemProgressiveL2 ℱ P T b)
    (hX : MemProgressiveL2 ℱ P T X) :
    MemProgressiveL2 ℱ P T (meanFieldSDEDrift P A AHat b X) :=
  ((hX.matVecMul hA).add (hX.expectedProcess.matVecMul hAHat)).add hb

/-- Solution predicate on `[0, T]` for the linear mean-field forward SDE
`dX = (A X + \widehat{A} \mathbb{E}[X] + b) dt + (C X + \widehat{C} \mathbb{E}[X] + \sigma) dW`,
`X(0) = \xi`. -/
@[expose] def IsMeanFieldLinearSDESol (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  MemContinuousL2 ℱ P T X ∧
    IsVecItoProcessOn hW T ξ (meanFieldSDEDrift P A AHat b X) (meanFieldSDEDiff P C CHat σ X) X

/-- Definitional expansion of `IsMeanFieldLinearSDESol`. -/
theorem isMeanFieldLinearSDESol_def (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X =
      (MemContinuousL2 ℱ P T X ∧ IsVecItoProcessOn hW T ξ
        (meanFieldSDEDrift P A AHat b X) (meanFieldSDEDiff P C CHat σ X) X) := by rfl

/-- Characterization of `IsMeanFieldLinearSDESol`. -/
@[simp, grind =] theorem isMeanFieldLinearSDESol_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (T : ℝ≥0) (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin d))
    (b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X ↔
      MemContinuousL2 ℱ P T X ∧ IsVecItoProcessOn hW T ξ
        (meanFieldSDEDrift P A AHat b X) (meanFieldSDEDiff P C CHat σ X) X := by rfl

/-- Zero solves the homogeneous linear mean-field forward SDE. -/
theorem isMeanFieldLinearSDESol_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (T : ℝ≥0)
    (A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat 0 0 0 0 := by
  have h0b : meanFieldSDEDrift P A AHat (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) 0 = 0 := by
    ext t ω i; simp [meanFieldSDEDrift_apply, expectedProcess_apply]
  have h0s : meanFieldSDEDiff P C CHat (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) 0 = 0 := by
    ext t ω i; simp [meanFieldSDEDiff_apply, expectedProcess_apply]
  exact ⟨memContinuousL2_zero ℱ P T, by rw [h0b, h0s]; exact isVecItoProcessOn_zero hW hc T⟩

/-- Existence of a solution to the linear mean-field forward SDE on `[0, T]`. -/
theorem exists_isMeanFieldLinearSDESol (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {b σ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : MemAtTimeL2 ℱ P 0 ξ) (hb : MemProgressiveL2 ℱ P T b) (hσ : MemProgressiveL2 ℱ P T σ) :
    ∃ X, IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨L, _, hAL, hAHatL, hCL, hCHatL⟩ := exists_common_det_bound_four hA hAHat hC hCHat
  let step (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    vecItoProcessOn hW T ξ (meanFieldSDEDrift P A AHat b U) (meanFieldSDEDiff P C CHat σ U)
  let Xseq : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := Nat.rec 0 fun _ U ↦ step U
  have hXseq_prog : ∀ k, MemProgressiveL2 ℱ P T (Xseq k) := by
    intro k; induction k with
    | zero => exact memProgressiveL2_zero ℱ P T
    | succ k ih =>
      exact ((isVecItoProcessOn_vecItoProcessOn hW hc hξ
        (memProgressiveL2_meanFieldSDEDrift hA hAHat hb ih)
        (memProgressiveL2_meanFieldSDEDrift hC hCHat hσ ih)).memContinuousL2 hc).memProgressiveL2
  let β : ℝ := 32 * L ^ 2 + 16
  have hβ : 0 < β := by positivity
  let Eβ (U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖U p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)
  have hstep_contr {U V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
      (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
      Eβ (step U - step V) ≤ (1 / 4 : ℝ) * Eβ (U - V) := by
    have hU_ito := isVecItoProcessOn_vecItoProcessOn hW hc hξ
      (memProgressiveL2_meanFieldSDEDrift hA hAHat hb hU)
      (memProgressiveL2_meanFieldSDEDrift hC hCHat hσ hU)
    have hV_ito := isVecItoProcessOn_vecItoProcessOn hW hc hξ
      (memProgressiveL2_meanFieldSDEDrift hA hAHat hb hV)
      (memProgressiveL2_meanFieldSDEDrift hC hCHat hσ hV)
    have hbd := (integral_exp_ito_bounds hc (hU_ito.sub hc hV_ito) hβ).1
    have h0 : ∫ ω, ‖(ξ - ξ) ω‖ ^ 2 ∂P = 0 := by simp
    have hexp := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
      (expectedProcess_sub_ae_time hU hV)
    have hdrift_eq : ∫ p, Real.exp (-β * (p.1 : ℝ)) *
        ‖(meanFieldSDEDrift P A AHat b U - meanFieldSDEDrift P A AHat b V) p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) ≤ 4 * L ^ 2 * Eβ (U - V) := by
      have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          Real.exp (-β * (p.1 : ℝ)) *
            ‖(meanFieldSDEDrift P A AHat b U - meanFieldSDEDrift P A AHat b V) p.1 p.2‖ ^ 2 =
          Real.exp (-β * (p.1 : ℝ)) *
            ‖matVecMul (A (p.1 : ℝ)) ((U - V) p.1 p.2) +
              matVecMul (AHat (p.1 : ℝ)) (expectedProcess P (U - V) p.1)‖ ^ 2 :=
        hexp.mono fun p hp ↦ congrArg (fun x ↦ Real.exp (-β * (p.1 : ℝ)) * ‖x‖ ^ 2) <| by
          ext j; simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, meanFieldSDEDrift_apply,
            ← hp, matVecMul_sub, matVecMul_apply]; ring
      rw [integral_congr_ae hae]
      exact integral_exp_matVecMul_mean_sq_le (-β) hA hAHat hAL hAHatL (hU.sub hV)
    have hdiff_eq : ∫ p, Real.exp (-β * (p.1 : ℝ)) *
        ‖(meanFieldSDEDiff P C CHat σ U - meanFieldSDEDiff P C CHat σ V) p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) ≤ 4 * L ^ 2 * Eβ (U - V) := by
      have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          Real.exp (-β * (p.1 : ℝ)) *
            ‖(meanFieldSDEDiff P C CHat σ U - meanFieldSDEDiff P C CHat σ V) p.1 p.2‖ ^ 2 =
          Real.exp (-β * (p.1 : ℝ)) *
            ‖matVecMul (C (p.1 : ℝ)) ((U - V) p.1 p.2) +
              matVecMul (CHat (p.1 : ℝ)) (expectedProcess P (U - V) p.1)‖ ^ 2 :=
        hexp.mono fun p hp ↦ congrArg (fun x ↦ Real.exp (-β * (p.1 : ℝ)) * ‖x‖ ^ 2) <| by
          ext j; simp only [Pi.sub_apply, PiLp.sub_apply, PiLp.add_apply, meanFieldSDEDiff_apply,
            ← hp, matVecMul_sub, matVecMul_apply]; ring
      rw [integral_congr_ae hae]
      exact integral_exp_matVecMul_mean_sq_le (-β) hC hCHat hCL hCHatL (hU.sub hV)
    have hEβ_nn : 0 ≤ Eβ (U - V) :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
    have h1 : (2 / β) * (4 * L ^ 2) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hβ]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hdrift_eq (show 0 ≤ 2 / β by positivity)
    have hcoef : ((2 / β) * (4 * L ^ 2) + 4 * L ^ 2) * Eβ (U - V) ≤
        (β / 2) * ((1 / 4 : ℝ) * Eβ (U - V)) := by nlinarith
    have hbd' : (β / 2) * Eβ (step U - step V) ≤ (β / 2) * ((1 / 4 : ℝ) * Eβ (U - V)) :=
      calc (β / 2) * Eβ (step U - step V)
          ≤ ∫ ω, ‖(ξ - ξ) ω‖ ^ 2 ∂P + (2 / β) * ∫ p, Real.exp (-β * (p.1 : ℝ)) *
              ‖(meanFieldSDEDrift P A AHat b U - meanFieldSDEDrift P A AHat b V) p.1 p.2‖ ^ 2
              ∂((timeMeasure T).prod P) +
            ∫ p, Real.exp (-β * (p.1 : ℝ)) *
              ‖(meanFieldSDEDiff P C CHat σ U - meanFieldSDEDiff P C CHat σ V) p.1 p.2‖ ^ 2
              ∂((timeMeasure T).prod P) := hbd
        _ ≤ 0 + (2 / β) * (4 * L ^ 2 * Eβ (U - V)) + 4 * L ^ 2 * Eβ (U - V) := by
            rw [h0]; exact add_le_add (add_le_add le_rfl hmul) hdiff_eq
        _ = ((2 / β) * (4 * L ^ 2) + 4 * L ^ 2) * Eβ (U - V) := by ring
        _ ≤ (β / 2) * ((1 / 4 : ℝ) * Eβ (U - V)) := hcoef
    exact le_of_mul_le_mul_left hbd' (by positivity)
  have hEβ_iter : ∀ k, Eβ (Xseq (k + 1) - Xseq k) ≤ Eβ (Xseq 1 - Xseq 0) * (1 / 4 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc Eβ (Xseq (k + 2) - Xseq (k + 1))
          ≤ (1 / 4 : ℝ) * Eβ (Xseq (k + 1) - Xseq k) :=
            hstep_contr (hXseq_prog (k + 1)) (hXseq_prog k)
        _ ≤ (1 / 4 : ℝ) * (Eβ (Xseq 1 - Xseq 0) * (1 / 4 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = Eβ (Xseq 1 - Xseq 0) * (1 / 4 : ℝ) ^ (k + 1) := by ring
  obtain ⟨XLim, hXLim_prog, hXLim_tend⟩ := exists_memProgressiveL2_of_geometric hXseq_prog
    (mul_nonneg (Real.exp_nonneg _)
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))
    fun k ↦ ((exp_energy_sandwich hβ.le ((hXseq_prog (k + 1)).sub (hXseq_prog k))).1).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hEβ_iter k) (Real.exp_nonneg _))
  let X := step XLim
  have hX_ito : IsVecItoProcessOn hW T ξ (meanFieldSDEDrift P A AHat b XLim)
      (meanFieldSDEDiff P C CHat σ XLim) X :=
    isVecItoProcessOn_vecItoProcessOn hW hc hξ
      (memProgressiveL2_meanFieldSDEDrift hA hAHat hb hXLim_prog)
      (memProgressiveL2_meanFieldSDEDrift hC hCHat hσ hXLim_prog)
  have hX_cont := hX_ito.memContinuousL2 hc
  have hX_eq_Lim : Function.uncurry X =ᵐ[(timeMeasure T).prod P] Function.uncurry XLim := by
    have hdiff_tend : Tendsto (fun k ↦ expectedTimeEnergy P T (Xseq (k + 1) - X)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ expectedTimeEnergy_nonneg _ _ _) (fun k ↦
        calc expectedTimeEnergy P T (Xseq (k + 1) - X)
            ≤ Real.exp (β * T) * Eβ (step (Xseq k) - step XLim) :=
              (exp_energy_sandwich hβ.le ((hXseq_prog (k + 1)).sub hX_cont.memProgressiveL2)).1
          _ ≤ Real.exp (β * T) * ((1 / 4 : ℝ) * Eβ (Xseq k - XLim)) :=
              mul_le_mul_of_nonneg_left (hstep_contr (hXseq_prog k) hXLim_prog) (Real.exp_nonneg _)
          _ ≤ Real.exp (β * T) * (1 / 4 : ℝ) * expectedTimeEnergy P T (Xseq k - XLim) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left
                ((exp_energy_sandwich hβ.le ((hXseq_prog k).sub hXLim_prog)).2.1) (by positivity))
        (by simpa using hXLim_tend.const_mul (Real.exp (β * T) * (1 / 4 : ℝ)))
    have hsum_tend : Tendsto (fun k ↦ 2 * expectedTimeEnergy P T (Xseq (k + 1) - X) +
        2 * expectedTimeEnergy P T (Xseq (k + 1) - XLim)) atTop (𝓝 0) := by
      simpa using
        (hdiff_tend.const_mul 2).add ((hXLim_tend.comp (tendsto_add_atTop_nat 1)).const_mul 2)
    refine ae_eq_of_expectedTimeEnergy_sub_le_zero hX_cont.memProgressiveL2 hXLim_prog
      (le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend (.of_forall fun k ↦ ?_))
    have hadd := integral_exp_add_norm_sq_le 0
      (((hXseq_prog (k + 1)).sub hX_cont.memProgressiveL2).neg)
      ((hXseq_prog (k + 1)).sub hXLim_prog)
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.neg_apply, Pi.sub_apply, norm_neg] at hadd
    have hsub_eq : ∀ p : ℝ≥0 × Ω,
        -(Xseq (k + 1) p.1 p.2 - X p.1 p.2) + (Xseq (k + 1) p.1 p.2 - XLim p.1 p.2) =
          X p.1 p.2 - XLim p.1 p.2 := fun _ ↦ by abel
    simpa only [expectedTimeEnergy_apply, Pi.sub_apply, hsub_eq] using hadd
  have hexp_eq := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_congr_ae_prod hX_eq_Lim)
  refine ⟨X, hX_cont, hX_ito.congr hξ .rfl
    (memProgressiveL2_meanFieldSDEDrift hA hAHat hb hX_cont.memProgressiveL2) ?_
    (memProgressiveL2_meanFieldSDEDrift hC hCHat hσ hX_cont.memProgressiveL2) ?_
    hX_cont.1 hX_cont.2.1 fun _ _ ↦ .rfl⟩
  · filter_upwards [hX_eq_Lim, hexp_eq] with p hp hpe
    simp only [Function.uncurry, meanFieldSDEDrift_apply] at hp hpe ⊢; rw [hp, hpe]
  · filter_upwards [hX_eq_Lim, hexp_eq] with p hp hpe
    simp only [Function.uncurry, meanFieldSDEDiff_apply] at hp hpe ⊢; rw [hp, hpe]

/-- A priori `𝒮²` energy bound for any solution to the linear mean-field forward SDE. -/
theorem exists_sSup_bound_isMeanFieldLinearSDESol {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat) :
    ∃ K > 0, ∀ {hW : IsFilteredPreBrownianReal ℱ W P},
      (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) →
      ∀ {ξ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
        MemProgressiveL2 ℱ P T b → MemProgressiveL2 ℱ P T σ →
        IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X →
        ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
          K * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T b + expectedTimeEnergy P T σ) := by
  obtain ⟨L, _, hAL, hAHatL, hCL, hCHatL⟩ := exists_common_det_bound_four hA hAHat hC hCHat
  let β : ℝ := 32 * L ^ 2 + 16
  have hβ : 0 < β := by positivity
  let C₁ : ℝ := Real.exp (β * T) * max (4 / β) (max (16 / β ^ 2) (8 / β))
  let K : ℝ := (6 * (T : ℝ) + 27) + (24 * (T : ℝ) + 96) * L ^ 2 * C₁
  refine ⟨K, by positivity, fun {hW} hc {ξ b σ X} hb hσ hsol ↦ ?_⟩
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX := hsol.1.memProgressiveL2
  have hbd := (integral_exp_ito_bounds hc hsol.2 hβ).1
  have hdrift_bd : ∫ p, Real.exp (-β * (p.1 : ℝ)) *
      ‖meanFieldSDEDrift P A AHat b X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      8 * L ^ 2 * (∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        2 * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
    have hadd := integral_exp_add_norm_sq_le (-β)
      ((hX.matVecMul hA).add (hX.expectedProcess.matVecMul hAHat)) hb
    have hmat := integral_exp_matVecMul_mean_sq_le (-β) hA hAHat hAL hAHatL hX
    simp only [Pi.add_apply] at hadd; simp only [meanFieldSDEDrift_apply]; linarith
  have hdiff_bd : ∫ p, Real.exp (-β * (p.1 : ℝ)) *
      ‖meanFieldSDEDiff P C CHat σ X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
      8 * L ^ 2 * (∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P)) +
        2 * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖σ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
    have hadd := integral_exp_add_norm_sq_le (-β)
      ((hX.matVecMul hC).add (hX.expectedProcess.matVecMul hCHat)) hσ
    have hmat := integral_exp_matVecMul_mean_sq_le (-β) hC hCHat hCL hCHatL hX
    simp only [Pi.add_apply] at hadd; simp only [meanFieldSDEDiff_apply]; linarith
  have hX_exp_nn :
      0 ≤ ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) :=
    integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hcoef : (2 / β) * (8 * L ^ 2) + 8 * L ^ 2 ≤ β / 4 := by
    have h1 : (2 / β) * (8 * L ^ 2) ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hβ]; nlinarith
    nlinarith
  have hX_exp_bd : (β / 4) * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) ≤
      ∫ ω, ‖ξ ω‖ ^ 2 ∂P + (4 / β) * expectedTimeEnergy P T b + 2 * expectedTimeEnergy P T σ := by
    have h1 := mul_le_mul_of_nonneg_left hdrift_bd (show 0 ≤ 2 / β by positivity)
    have h2 := mul_le_mul_of_nonneg_left (exp_energy_sandwich hβ.le hb).2.1
      (show 0 ≤ 4 / β by positivity)
    have h3 := mul_le_mul_of_nonneg_left (exp_energy_sandwich hβ.le hσ).2.1
      (show 0 ≤ (2 : ℝ) by norm_num)
    have h4 : (2 / β) * (2 * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P)) = (4 / β) * ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖b p.1 p.2‖ ^ 2
        ∂((timeMeasure T).prod P) := by ring
    nlinarith
  have hξ0 : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hb0 := expectedTimeEnergy_nonneg P T b; have hσ0 := expectedTimeEnergy_nonneg P T σ
  have hX_en_bd : expectedTimeEnergy P T X ≤
      C₁ * (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T b + expectedTimeEnergy P T σ) := by
    have hdiv : ∫ p, Real.exp (-β * (p.1 : ℝ)) * ‖X p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤
        max (4 / β) (max (16 / β ^ 2) (8 / β)) *
          (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T b + expectedTimeEnergy P T σ) := by
      have hmul := mul_le_mul_of_nonneg_left hX_exp_bd (show 0 ≤ 4 / β by positivity)
      have h1 : (4 / β) * (β / 4) = 1 := by field_simp [hβ.ne']
      have h2 : (4 / β) * (4 / β) = 16 / β ^ 2 := by rw [div_mul_div_comm, sq]; norm_num
      have h3 : (4 / β) * 2 = 8 / β := by ring
      have hm1 : 4 / β ≤ max (4 / β) (max (16 / β ^ 2) (8 / β)) := le_max_left _ _
      have hm2 : 16 / β ^ 2 ≤ max (4 / β) (max (16 / β ^ 2) (8 / β)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : 8 / β ≤ max (4 / β) (max (16 / β ^ 2) (8 / β)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      nlinarith
    exact (exp_energy_sandwich hβ.le hX).1.trans (by
      dsimp only [C₁]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _))
  have hdoob := hsol.2.integral_sq_sSup_norm_Icc_le hc
  have hdrift0 : expectedTimeEnergy P T (meanFieldSDEDrift P A AHat b X) ≤
      8 * L ^ 2 * expectedTimeEnergy P T X + 2 * expectedTimeEnergy P T b := by
    have h1 := integral_exp_add_norm_sq_le 0
      ((hX.matVecMul hA).add (hX.expectedProcess.matVecMul hAHat)) hb
    have h2 := integral_exp_matVecMul_mean_sq_le 0 hA hAHat hAL hAHatL hX
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply] at h1 h2
    simp only [expectedTimeEnergy_apply, meanFieldSDEDrift_apply]; linarith
  have hdiff0 : expectedTimeEnergy P T (meanFieldSDEDiff P C CHat σ X) ≤
      8 * L ^ 2 * expectedTimeEnergy P T X + 2 * expectedTimeEnergy P T σ := by
    have h1 := integral_exp_add_norm_sq_le 0
      ((hX.matVecMul hC).add (hX.expectedProcess.matVecMul hCHat)) hσ
    have h2 := integral_exp_matVecMul_mean_sq_le 0 hC hCHat hCL hCHatL hX
    simp only [zero_mul, Real.exp_zero, one_mul, Pi.add_apply] at h1 h2
    simp only [expectedTimeEnergy_apply, meanFieldSDEDiff_apply]; linarith
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hstep1 : ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤
      3 * ∫ ω, ‖ξ ω‖ ^ 2 ∂P + 6 * (T : ℝ) * expectedTimeEnergy P T b +
        24 * expectedTimeEnergy P T σ +
        (24 * (T : ℝ) + 96) * L ^ 2 * expectedTimeEnergy P T X := by nlinarith
  have hstep2 : (24 * (T : ℝ) + 96) * L ^ 2 * expectedTimeEnergy P T X ≤
      (24 * (T : ℝ) + 96) * L ^ 2 * C₁ *
        (∫ ω, ‖ξ ω‖ ^ 2 ∂P + expectedTimeEnergy P T b + expectedTimeEnergy P T σ) := by
    have := mul_le_mul_of_nonneg_left hX_en_bd
      (show 0 ≤ (24 * (T : ℝ) + 96) * L ^ 2 by positivity)
    linarith
  dsimp only [K]; nlinarith

namespace IsMeanFieldLinearSDESol

/-- Uniqueness up to indistinguishability on `[0, T]` for the linear mean-field forward SDE. -/
theorem ae_eq_on_Icc {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X₁ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h₁ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X₁)
    (h₂ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X₂) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, X₁ t ω = X₂ t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, _, hK⟩ :=
    exists_sSup_bound_isMeanFieldLinearSDESol (ℱ := ℱ) (P := P) hA hAHat hC hCHat
  have hsub_cont := h₁.1.sub h₂.1
  have hexp_sub := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_sub_ae_time h₁.1.memProgressiveL2 h₂.1.memProgressiveL2)
  have hsub_sol : IsMeanFieldLinearSDESol hW T A AHat C CHat 0 0 0 (X₁ - X₂) := by
    refine ⟨hsub_cont, (h₁.2.sub hc h₂.2).congr (memAtTimeL2_zero ℱ P 0)
      (.of_forall fun _ ↦ by simp)
      (memProgressiveL2_meanFieldSDEDrift hA hAHat (memProgressiveL2_zero ℱ P T)
        hsub_cont.memProgressiveL2) ?_
      (memProgressiveL2_meanFieldSDEDrift hC hCHat (memProgressiveL2_zero ℱ P T)
        hsub_cont.memProgressiveL2) ?_ hsub_cont.1 hsub_cont.2.1 fun _ _ ↦ .rfl⟩
    · filter_upwards [hexp_sub] with p hp
      simp only [Function.uncurry, Pi.sub_apply, meanFieldSDEDrift_apply, Pi.zero_apply, ← hp,
        matVecMul_sub]; abel
    · filter_upwards [hexp_sub] with p hp
      simp only [Function.uncurry, Pi.sub_apply, meanFieldSDEDiff_apply, Pi.zero_apply, ← hp,
        matVecMul_sub]; abel
  have hsq : ∫ ω, (sSup ((fun t ↦ ‖(X₁ - X₂) t ω‖) '' Icc 0 T)) ^ 2 ∂P ≤ 0 := by
    simpa [expectedTimeEnergy_apply] using
      hK hc (memProgressiveL2_zero ℱ P T) (memProgressiveL2_zero ℱ P T) hsub_sol
  have h0_ae : (fun ω ↦ (sSup ((fun t ↦ ‖(X₁ - X₂) t ω‖) '' Icc 0 T)) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hsub_cont.2.2.integrable_sq).mp (le_antisymm hsq (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [h0_ae, hsub_cont.2.1] with ω h0 hcXY t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((le_csSup (isCompact_Icc.image_of_continuousOn hcXY.norm).bddAbove ⟨t, ht, rfl⟩).trans_eq
      (sq_eq_zero_iff.mp h0)))

/-- Addition of solutions to the linear mean-field forward SDE. -/
theorem add {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {b₁ σ₁ X₁ b₂ σ₂ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hb₁ : MemProgressiveL2 ℱ P T b₁) (hσ₁ : MemProgressiveL2 ℱ P T σ₁)
    (hb₂ : MemProgressiveL2 ℱ P T b₂) (hσ₂ : MemProgressiveL2 ℱ P T σ₂)
    (h₁ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ₁ b₁ σ₁ X₁)
    (h₂ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ₂ b₂ σ₂ X₂) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat (ξ₁ + ξ₂) (b₁ + b₂) (σ₁ + σ₂) (X₁ + X₂) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsum := h₁.1.add h₂.1
  have hexp := Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P) |>.ae
    (expectedProcess_add_ae_time h₁.1.memProgressiveL2 h₂.1.memProgressiveL2)
  refine ⟨hsum, (h₁.2.add hc h₂.2).congr (h₁.2.memAtTimeL2_init.add h₂.2.memAtTimeL2_init) .rfl
    (memProgressiveL2_meanFieldSDEDrift hA hAHat (hb₁.add hb₂) hsum.memProgressiveL2) ?_
    (memProgressiveL2_meanFieldSDEDrift hC hCHat (hσ₁.add hσ₂) hsum.memProgressiveL2) ?_
    hsum.1 hsum.2.1 fun _ _ ↦ .rfl⟩
  · filter_upwards [hexp] with p hp
    simp only [Function.uncurry, Pi.add_apply, meanFieldSDEDrift_apply, hp, matVecMul_add]; abel
  · filter_upwards [hexp] with p hp
    simp only [Function.uncurry, Pi.add_apply, meanFieldSDEDiff_apply, hp, matVecMul_add]; abel

/-- Scalar multiplication of solutions to the linear mean-field forward SDE. -/
theorem smul {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat) (r : ℝ)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hb : MemProgressiveL2 ℱ P T b) (hσ : MemProgressiveL2 ℱ P T σ)
    (h : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ b σ X) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat (fun ω ↦ r • ξ ω) (fun t ω ↦ r • b t ω)
      (fun t ω ↦ r • σ t ω) (fun t ω ↦ r • X t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsc := h.1.smul r
  have hexp (t : ℝ≥0) :
      expectedProcess P (fun s ω ↦ r • X s ω) t = r • expectedProcess P X t := by
    simp only [expectedProcess_apply, integral_smul]
  refine ⟨hsc, (h.2.smul hc r).congr (h.2.memAtTimeL2_init.smul r) .rfl
    (memProgressiveL2_meanFieldSDEDrift hA hAHat (hb.smul r) hsc.memProgressiveL2)
    (.of_forall fun p ↦ by
      simp only [Function.uncurry, meanFieldSDEDrift_apply, hexp, matVecMul_smul, smul_add])
    (memProgressiveL2_meanFieldSDEDrift hC hCHat (hσ.smul r) hsc.memProgressiveL2)
    (.of_forall fun p ↦ by
      simp only [Function.uncurry, meanFieldSDEDiff_apply, hexp, matVecMul_smul, smul_add])
    hsc.1 hsc.2.1 fun _ _ ↦ .rfl⟩

/-- Subtraction of solutions to the linear mean-field forward SDE. -/
theorem sub {hW : IsFilteredPreBrownianReal ℱ W P} (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T : ℝ≥0} {A AHat C CHat : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hA : MemDetLinfty T A) (hAHat : MemDetLinfty T AHat)
    (hC : MemDetLinfty T C) (hCHat : MemDetLinfty T CHat)
    {ξ₁ ξ₂ : Ω → EuclideanSpace ℝ (Fin d)}
    {b₁ σ₁ X₁ b₂ σ₂ X₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hb₁ : MemProgressiveL2 ℱ P T b₁) (hσ₁ : MemProgressiveL2 ℱ P T σ₁)
    (hb₂ : MemProgressiveL2 ℱ P T b₂) (hσ₂ : MemProgressiveL2 ℱ P T σ₂)
    (h₁ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ₁ b₁ σ₁ X₁)
    (h₂ : IsMeanFieldLinearSDESol hW T A AHat C CHat ξ₂ b₂ σ₂ X₂) :
    IsMeanFieldLinearSDESol hW T A AHat C CHat (ξ₁ - ξ₂) (b₁ - b₂) (σ₁ - σ₂) (X₁ - X₂) := by
  have hneg := h₂.smul hc hA hAHat hC hCHat (-1) hb₂ hσ₂
  have hneg' : IsMeanFieldLinearSDESol hW T A AHat C CHat (-ξ₂) (-b₂) (-σ₂) (-X₂) := by
    simpa only [show (fun ω ↦ (-1 : ℝ) • ξ₂ ω) = -ξ₂ by ext; simp,
      show (fun t ω ↦ (-1 : ℝ) • b₂ t ω) = -b₂ by ext; simp,
      show (fun t ω ↦ (-1 : ℝ) • σ₂ t ω) = -σ₂ by ext; simp,
      show (fun t ω ↦ (-1 : ℝ) • X₂ t ω) = -X₂ by ext; simp] using hneg
  simpa only [sub_eq_add_neg] using h₁.add hc hA hAHat hC hCHat hb₁ hσ₁ hb₂.neg hσ₂.neg hneg'

end IsMeanFieldLinearSDESol

end MeanFieldSDE

end Papers.arxiv_2412_20650

end
