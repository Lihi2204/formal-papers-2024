module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinIBP

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_00278.HalfEinsteinBias

/-!
# Static Ergodic Convergence and Dominant Martingale Variance of `heEstimator`

Uniform $L^2(\mathbf{P})$ bounds and asymptotic limits for $T^{-1} A_T$ (`heStaticTerm`) and
$T^{-1} M_T$ (`heMartingaleTerm`) from Proposition 2.6 in `arXiv:2410.00278v2` under standard
Lean axioms, without assuming $w(0) = 1$.

## Source correspondence

* `main.tex` (`arXiv:2410.00278v2`), Section 2, proof of Proposition 2.6
  (`\label{prop:var_standard_HE}`, `\eqref{eq:three_limits_M}`).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

section Helpers

private lemma l2_norm_eq_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : α → ℝ) (hu : MemLp u 2 ν) : ‖hu.toLp u‖ = Real.sqrt (∫ x, (u x) ^ 2 ∂ν) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact congrArg Real.sqrt <| integral_congr_ae <| hu.coeFn_toLp.mono fun _ h ↦ by
    simp only [h, RCLike.inner_apply, conj_trivial, sq]

/-- Cauchy–Schwarz inequality in $L^2(\nu)$ written with square-root integrals. -/
lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
    |∫ x, u x * v x ∂ν| ≤ Real.sqrt (∫ x, (u x) ^ 2 ∂ν) * Real.sqrt (∫ x, (v x) ^ 2 ∂ν) := by
  have h1 : ∫ x, u x * v x ∂ν = ⟪hu.toLp u, hv.toLp v⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with _ hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1, ← l2_norm_eq_sqrt u hu, ← l2_norm_eq_sqrt v hv]; exact abs_real_inner_le_norm _ _

/-- Pointwise square $x \mapsto u(x)^2$ belongs to $L^2(\nu)$ whenever $u \in L^4(\nu)$. -/
lemma memLp_sq_of_memLp_four {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u : α → ℝ} (hu : MemLp u 4 ν) : MemLp (fun x ↦ (u x) ^ 2) 2 ν :=
  (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.pow 2)).mpr <|
    ((integrable_pow_four_iff_memLp_four hu.aestronglyMeasurable).mpr hu).congr
      (.of_forall fun _ ↦ by dsimp only [Pi.pow_apply]; ring)

/-- $L^2(\nu)$ membership and $L^2$-norm-squared bound from a two-term quadratic majorant. -/
lemma memLp_two_and_integral_sq_le_two_sum {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v z : α → ℝ} (hz : AEStronglyMeasurable z ν) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν)
    (hpt : ∀ᵐ x ∂ν, (z x) ^ 2 ≤ 2 * (u x) ^ 2 + 2 * (v x) ^ 2) :
    MemLp z 2 ν ∧ ∫ x, (z x) ^ 2 ∂ν ≤ 2 * ∫ x, (u x) ^ 2 ∂ν + 2 * ∫ x, (v x) ^ 2 ∂ν := by
  have hdom := (hu.integrable_sq.const_mul 2).add (hv.integrable_sq.const_mul 2)
  have hz2 := hdom.mono' (hz.pow 2) <| hpt.mono fun _ h ↦ by
    dsimp only [Pi.pow_apply, Pi.add_apply]; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq hz).mpr hz2, (integral_mono_ae hz2 hdom hpt).trans_eq ?_⟩
  rw [Pi.add_def, integral_add (hu.integrable_sq.const_mul 2) (hv.integrable_sq.const_mul 2),
    integral_const_mul, integral_const_mul]

/-- A.s. interval integrability, $L^2(\mathbf{P})$ membership, and $L^2$-norm-squared bound for
$\omega \mapsto \int_0^T B(t, \omega)\,\mathrm{d}t$ from slicewise $L^2(\mathbf{P})$ bounds. -/
lemma memLp_two_and_integral_sq_interval_of_bound [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ}
    {T C : ℝ} (hT : 0 ≤ T)
    (hB_m : AEStronglyMeasurable (Function.uncurry B) ((volume.restrict (Ioc 0 T)).prod P))
    (hB_L2 : ∀ t ∈ Ioc 0 T, MemLp (B t) 2 P ∧ ∫ ω, (B t ω) ^ 2 ∂P ≤ C) :
    (∀ᵐ ω ∂P, IntervalIntegrable (fun t ↦ B t ω) volume 0 T) ∧
      MemLp (fun ω ↦ ∫ t in (0 : ℝ)..T, B t ω) 2 P ∧
      ∫ ω, (∫ t in (0 : ℝ)..T, B t ω) ^ 2 ∂P ≤ T ^ 2 * C := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T); have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hν : ν.real univ = T := by simp [ν, Measure.real, Real.volume_Ioc, hT]
  have hm2 := hB_m.pow 2
  have hB_sq : Integrable (fun p : ℝ × Ω ↦ (B p.1 p.2) ^ 2) (ν.prod P) := ⟨hm2, by
    rw [HasFiniteIntegral, lintegral_prod (fun p : ℝ × Ω ↦ ‖(B p.1 p.2) ^ 2‖ₑ) hm2.eNorm]
    refine (le_trans (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_))
      (lintegral_const (ENNReal.ofReal C)).le).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    rw [show ∫⁻ ω, ‖(B t ω) ^ 2‖ₑ ∂P = ENNReal.ofReal (∫ ω, (B t ω) ^ 2 ∂P) by
      rw [ofReal_integral_eq_lintegral_ofReal (hB_L2 t ht).1.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hB_L2 t ht).2⟩
  have hB_int := ((memLp_two_iff_integrable_sq hB_m).mpr hB_sq).integrable one_le_two
  have hsm : AEStronglyMeasurable (fun ω ↦ ∫ t in (0 : ℝ)..T, B t ω) P := by
    simp_rw [intervalIntegral.integral_of_le hT]; exact hB_int.integral_prod_right.1
  have hpt : ∀ᵐ ω ∂P, (∫ t in (0 : ℝ)..T, B t ω) ^ 2 ≤ T * ∫ t in Ioc 0 T, (B t ω) ^ 2 := by
    filter_upwards [hB_int.prod_left_ae, hB_sq.prod_left_ae] with ω h1 h2
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ) (μ := ν))
      ((memLp_two_iff_integrable_sq (by simpa [Function.uncurry] using h1.1)).mpr h2)
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, hν, mul_one] at hcs
    rw [intervalIntegral.integral_of_le hT, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (by
      rw [mul_pow, Real.sq_sqrt hT, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)])
  have hdom := hB_sq.integral_prod_right.const_mul T
  have hz2 := hdom.mono' (hsm.pow 2) (hpt.mono fun _ h ↦ by
    rwa [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨hB_int.prod_left_ae.mono fun ω h ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
    hT).mpr h, (memLp_two_iff_integrable_sq hsm).mpr hz2, (integral_mono_ae hz2 hdom hpt).trans ?_⟩
  rw [integral_const_mul, show (∫ ω, (∫ t in Ioc 0 T, (B t ω) ^ 2) ∂P) = ∫ t in Ioc 0 T,
    ∫ ω, (B t ω) ^ 2 ∂P by simpa [Function.uncurry] using
    (integral_prod_symm _ hB_sq).symm.trans (integral_prod _ hB_sq)]
  have hset : ∫ t in Ioc 0 T, ∫ ω, (B t ω) ^ 2 ∂P ≤ T * C :=
    (setIntegral_mono_on hB_sq.integral_prod_left (integrableOn_const (C := C) (hs := by simp))
      measurableSet_Ioc fun t ht ↦ (hB_L2 t ht).2).trans_eq (by
      simp [Measure.real, Real.volume_Ioc, hT])
  exact (mul_le_mul_of_nonneg_left hset hT).trans_eq (by ring)

private lemma continuous_inner_semigroup (D : StationaryItoDiffusion μ ℱ W P) (φ ψ : Lp ℝ 2 μ) :
    Continuous (fun t : ℝ ↦ ⟪φ, D.semigroup t.toNNReal ψ⟫_ℝ) :=
  continuous_const.inner <| (D.semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply
    ψ).congr fun _ ↦ by rw [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]

private lemma integral_exp_neg_mul_le {a b : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..b, Real.exp (-a * u) ≤ a⁻¹ := by
  have hd : ∀ u ∈ uIcc 0 b, HasDerivAt (fun x : ℝ ↦ -a⁻¹ * Real.exp (-a * x))
      (Real.exp (-a * u)) u := fun u _ ↦ (((Real.hasDerivAt_exp _).comp u
    ((hasDerivAt_id' u).const_mul (-a))).const_mul (-a⁻¹)).congr_deriv (by
      rw [mul_one, mul_comm _ (-a), ← mul_assoc, neg_mul, mul_neg, neg_neg,
        inv_mul_cancel₀ ha.ne', one_mul])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).intervalIntegrable 0 b)]; simp only [mul_zero,
    Real.exp_zero, mul_one]; linarith [mul_nonneg (inv_nonneg.mpr ha.le) (Real.exp_nonneg (-a * b))]

private lemma integrable_prod_sq_mul_chi (D : StationaryItoDiffusion μ ℱ W P)
    (F : ↥D.generatorDomain) {H : ℝ≥0 → Ω → ℝ}
    (hH_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ H s ω * (D.diffGrad F k) (D.traj s ω)))
    (S : ℝ≥0) : Integrable (Function.uncurry fun s ω ↦ (H s ω) ^ 2 * D.chi F (D.traj s ω))
      ((timeMeasure S).prod P) :=
  (integrable_finsetSum Finset.univ fun k _ ↦ ((hH_bi k).memLp_timeMeasure S).integrable_sq).congr
    (.of_forall fun ⟨s, ω⟩ ↦ by simp only [Function.uncurry_apply_pair, mul_pow, ← Finset.mul_sum,
      D.chi_apply])

/-- Itô isometry for `indepMultiIto` of `H s ω * (D.diffGrad F k) (D.traj s ω)`. -/
lemma integral_sq_indepMultiIto_mul_diffGrad (D : StationaryItoDiffusion μ ℱ W P)
    (F : ↥D.generatorDomain) {H : ℝ≥0 → Ω → ℝ}
    (hH_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ H s ω * (D.diffGrad F k) (D.traj s ω)))
    (S : ℝ≥0) : ∫ ω, (indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ H s ω' * (D.diffGrad F k) (D.traj s ω')) S ω) ^ 2 ∂P =
      ∫ s in Ioc 0 S, ∫ ω, (H s ω) ^ 2 * D.chi F (D.traj s ω) ∂P ∂nnvolume := by
  have := D.isProbabilityMeasure
  have hc (k : κ) : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ (H s ω * (D.diffGrad F k) (D.traj s ω)) ^ 2) (Ioc 0 S) nnvolume :=
    (((hH_bi k).memLp_timeMeasure S).integrable_sq.prod_left_ae).mono fun _ h ↦ by
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry] using h
  have hqv : multiItoQuadVar (fun k s ω ↦ H s ω * (D.diffGrad F k) (D.traj s ω)) S =ᵐ[P]
      fun ω ↦ ∫ s in Ioc 0 S, (H s ω) ^ 2 * D.chi F (D.traj s ω) ∂nnvolume :=
    (ae_all_iff.mpr hc).mono fun ω hω ↦ by
      simp only [multiItoQuadVar_apply, itoQuadVar_apply, D.chi_apply,
        ← integral_finsetSum Finset.univ fun k _ ↦ hω k]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp only [Finset.mul_sum, mul_pow]
  rw [D.isFilteredIndepPreBrownian.integral_sq_indepMultiIto D.ae_continuous_W hH_bi S,
    integral_congr_ae hqv, integral_prod_nnvolume_eq D S (integrable_prod_sq_mul_chi D F hH_bi S)]

/-- Upper bound for `∫ (indepMultiIto ...)^2 ∂P` from slicewise bounds on
`∫ ω, (H s ω)^2 * D.chi G (D.traj s ω) ∂P`. -/
lemma integral_sq_indepMultiIto_mul_diffGrad_le (D : StationaryItoDiffusion μ ℱ W P)
    (G : ↥D.generatorDomain) {H : ℝ≥0 → Ω → ℝ}
    (hH_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ H s ω * (D.diffGrad G k) (D.traj s ω)))
    (S : ℝ≥0) {φ : ℝ≥0 → ℝ} (hφ : IntegrableOn φ (Ioc 0 S) nnvolume)
    (hle : ∀ s ∈ Ioc 0 S, ∫ ω, (H s ω) ^ 2 * D.chi G (D.traj s ω) ∂P ≤ φ s) :
    ∫ ω, (indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ H s ω' * (D.diffGrad G k) (D.traj s ω')) S ω) ^ 2 ∂P ≤
      ∫ s in Ioc 0 S, φ s ∂nnvolume := by
  have := D.isProbabilityMeasure; rw [integral_sq_indepMultiIto_mul_diffGrad D G hH_bi S]
  exact setIntegral_mono_on (by simpa only [IntegrableOn, timeMeasure_eq_nnvolume_restrict,
    Function.uncurry] using (integrable_prod_sq_mul_chi D G hH_bi S).integral_prod_left)
    hφ measurableSet_Ioc hle

private lemma integral_sq_indepMultiIto_det_mul (D : StationaryItoDiffusion μ ℱ W P)
    (F : ↥D.generatorDomain) {φ : ℝ≥0 → ℝ} (hφ_m : Measurable φ) {M : ℝ} (hM : ∀ s, |φ s| ≤ M)
    (S : ℝ≥0) : ∫ ω, (indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ φ s * (D.diffGrad F k) (D.traj s ω')) S ω) ^ 2 ∂P =
      D.chiBar F * ∫ s in (0 : ℝ)..(S : ℝ), (φ s.toNNReal) ^ 2 := by
  rw [integral_sq_indepMultiIto_mul_diffGrad D F (fun k ↦ brownianIntegrable_det_mul hφ_m
    ((abs_nonneg _).trans (hM 0)) hM (brownianIntegrable_diffGrad D F k)) S]
  have hc (s : ℝ≥0) : ∫ ω, (φ s) ^ 2 * D.chi F (D.traj s ω) ∂P = (φ s) ^ 2 * D.chiBar F := by
    have ht := (D.hasLaw_traj s).integral_comp (D.measurable_chi F).aestronglyMeasurable
    dsimp only [Function.comp_apply] at ht; rw [integral_const_mul, ht, D.chiBar_def]
  have hi := intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ (φ s) ^ 2) S.coe_nonneg
  rw [Real.toNNReal_coe] at hi; simp_rw [hc, mul_comm _ (D.chiBar F), integral_const_mul, ← hi]

end Helpers

section StaticTerm

/-- $L^2(\mathbf{P})$ membership of $T^{-1} A_T$ (`T⁻¹ * heStaticTerm`) for all $T$. -/
theorem memLp_two_heStaticTerm_div_T (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hg : MemLpZero g 4 μ) (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (w : ℝ → ℝ) (T : ℝ) : MemLp (fun ω ↦ T⁻¹ * heStaticTerm D hdec hf hg w T ω) 2 P := by
  have := D.isProbabilityMeasure
  let φ : 𝒳 → ℝ := fun x ↦
    (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) x * (hf.to_two.memLp.toLp f : 𝒳 → ℝ) x
  have hφ_m : Measurable φ :=
    ((Lp.stronglyMeasurable _).measurable).mul (Lp.stronglyMeasurable _).measurable
  have hφ_L2 := memLp_two_mul_of_memLp_four hG_L4 (hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm)
  have hint_T : MemLp (fun ω ↦ ∫ t in (0 : ℝ)..T, φ (D.traj t.toNNReal ω)) 2 P := by
    rcases le_total T 0 with hT | hT
    · refine (((D.hasLaw_traj 0).memLp_comp hφ_L2).const_mul T).ae_eq (.of_forall fun ω ↦ ?_)
      rw [Function.comp_apply, show T * φ (D.traj 0 ω) = ∫ _ in (0 : ℝ)..T, φ (D.traj 0 ω) by simp]
      exact intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ by
        rw [uIoc_of_ge hT] at ht; rw [Real.toNNReal_of_nonpos ht.2])
    · exact (memLp_two_and_integral_sq_interval_of_bound (P := P)
        (B := fun t ω ↦ φ (D.traj t.toNNReal ω)) hT
        (hφ_m.comp (D.measurable_uncurry_traj.comp ((measurable_real_toNNReal.comp
        measurable_fst).prodMk measurable_snd))).aestronglyMeasurable (fun t _ ↦
        ⟨(D.hasLaw_traj t.toNNReal).memLp_comp hφ_L2, ((D.hasLaw_traj t.toNNReal).integral_comp
        (hφ_m.pow_const 2).aestronglyMeasurable).le⟩)).2.1
  simpa only [heStaticTerm_apply, φ] using (hint_T.const_mul (w 0)).const_mul T⁻¹

private lemma heSingle_eq_heEstimator_one (D : StationaryItoDiffusion μ ℱ W P) (w : ℝ → ℝ)
    (f g : 𝒳 → ℝ) (T : ℝ) : heSingle D w f g T = heEstimator (fun _ : Fin 1 ↦ D.traj) w f g T :=
  funext fun _ ↦ by rw [heSingle_apply, heEstimator_apply, Nat.cast_one, mul_one, Fin.sum_univ_one]

/-- Convergence $\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}] \to w(0) \rho(f, g)$ as
$T \to +\infty$ for general $w \in C^0([0, 1])$. -/
theorem expect_heSingle_tendsto_mul_transportCoeff
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (hg : MemLpZero g 2 μ) : Tendsto (fun T : ℝ ↦ ∫ ω, heSingle D w f g T ω ∂P) atTop
      (𝓝 (w 0 * D.transportCoeff hdec hf hg)) := by
  have hi (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Icc 0 1)) (T : ℝ) : IntervalIntegrable (fun u ↦
      φ u * (1 - u) * ⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ)
      volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr ((hφ.mul
    (continuousOn_const.sub continuousOn_id)).mul ((continuous_inner_semigroup D _ _).comp
      (continuous_id.mul continuous_const)).continuousOn).integrableOn_Icc
  have h1 := tendsto_expect_heEstimator hdec D.isIIDReplicas_one (hw.add continuousOn_const)
    (show (w + fun _ : ℝ ↦ 1 - w 0) 0 = 1 by simp) hf hg
  have h2 := (tendsto_expect_heEstimator hdec D.isIIDReplicas_one
    continuousOn_const rfl hf hg).const_mul (1 - w 0)
  refine (show Tendsto _ atTop (𝓝 (w 0 * D.transportCoeff hdec hf hg)) by
    simpa only [show D.transportCoeff hdec hf hg - (1 - w 0) * D.transportCoeff hdec hf hg =
      w 0 * D.transportCoeff hdec hf hg by ring] using h1.sub h2).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
      dsimp only; rw [heSingle_eq_heEstimator_one,
        integral_heEstimator_eq D.isIIDReplicas_one hw hf hg hT,
        integral_heEstimator_eq D.isIIDReplicas_one (hw.add continuousOn_const) hf hg hT,
        integral_heEstimator_eq D.isIIDReplicas_one continuousOn_const hf hg hT,
        mul_left_comm (1 - w 0) T, ← mul_sub, ← intervalIntegral.integral_const_mul (1 - w 0),
        ← intervalIntegral.integral_sub (hi _ (hw.add continuousOn_const) T)
          ((hi _ continuousOn_const T).const_mul (1 - w 0))]
      exact (congrArg (T * ·) <| intervalIntegral.integral_congr fun _ _ ↦ by simp; ring).symm)

/-- Uniform bound on $|\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}] - w(0)\rho(f, g)|$
for $T > 0$ and general $w \in C^0([0, 1])$. -/
theorem exists_bound_expect_heSingle_sub_mul_transportCoeff
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (hg : MemLpZero g 2 μ) : ∃ C ≥ 0, ∀ T > 0,
      |(∫ ω, heSingle D w f g T ω ∂P) - w 0 * D.transportCoeff hdec hf hg| ≤ C := by
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw
  let K := L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hdec.L_nonneg (norm_nonneg _)) (norm_nonneg _)
  refine ⟨K * ((1 + M₀) / lam + 1 / lam) + |(1 - w 0) * D.transportCoeff hdec hf hg|,
    add_nonneg (mul_nonneg hK (by positivity [hdec.lam_pos.le])) (abs_nonneg _), fun T hT ↦ ?_⟩
  have hmono : (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) ≤
      (1 + M₀) * ∫ u in (0 : ℝ)..1, Real.exp (-lam * T * u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (((continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))).abs).mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn).integrableOn_Icc)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        (1 + M₀)).intervalIntegrable 0 1) fun u hu ↦ mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by simpa only [abs_one, abs_mul] using add_le_add le_rfl ((mul_le_mul
            (clampUnit_eq_of_mem hu ▸ hw_bdd u) (abs_le.mpr ⟨by linarith [hu.2],
              by linarith [hu.1]⟩) (abs_nonneg _) hM₀).trans_eq (mul_one _)))) (by positivity)
  have h1 : T * ∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u) ≤
      (1 + M₀) / lam := by
    have hint_exp : (∫ u in (0 : ℝ)..1, Real.exp (-lam * T * u)) ≤ (lam * T)⁻¹ := by
      rw [show (fun u ↦ Real.exp (-lam * T * u)) = fun u ↦ Real.exp (-(lam * T) * u) from
        funext fun _ ↦ by rw [neg_mul, neg_mul, mul_assoc]]
      exact integral_exp_neg_mul_le (mul_pos hdec.lam_pos hT)
    have hmul := mul_le_mul_of_nonneg_left
      (hmono.trans (mul_le_mul_of_nonneg_left hint_exp (by linarith))) hT.le
    refine hmul.trans_eq ?_; rw [mul_inv_rev]
    calc T * ((1 + M₀) * (T⁻¹ * lam⁻¹)) = (1 + M₀) * (T * T⁻¹) * lam⁻¹ := by ring
      _ = (1 + M₀) / lam := by rw [mul_inv_cancel₀ hT.ne', mul_one, div_eq_mul_inv]
  have hbd := heSingle_eq_heEstimator_one D w f g T ▸ (abs_expect_heEstimator_sub_transportCoeff_le
    hdec D.isIIDReplicas_one hw hf hg hT).trans (mul_le_mul_of_nonneg_left (add_le_add h1
    (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hdec.lam_pos.le) hT.le)) hdec.lam_pos.le)) hK)
  rw [show (∫ ω, heSingle D w f g T ω ∂P) - w 0 * D.transportCoeff hdec hf hg =
    ((∫ ω, heSingle D w f g T ω ∂P) - D.transportCoeff hdec hf hg) +
      (1 - w 0) * D.transportCoeff hdec hf hg by ring]
  exact (abs_add_le _ _).trans (add_le_add hbd le_rfl)

private lemma heStaticTerm_sub_expect_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) (w : ℝ → ℝ) :
    ∃ C₀ ≥ 0, ∀ T > 0,
      ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - ∫ ω', heSingle D w f g T ω' ∂P) ^ 2 ∂P ≤
      2 * (C₀ * T⁻¹) + 2 * ((∫ ω', heSingle D w f g T ω' ∂P) -
        w 0 * D.transportCoeff hdec hf.to_two hg.to_two) ^ 2 := by
  have := D.isProbabilityMeasure; let ρ := D.transportCoeff hdec hf.to_two hg.to_two
  let φ : 𝒳 → ℝ := fun x ↦
    (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) x * (hf.to_two.memLp.toLp f : 𝒳 → ℝ) x
  have hφ_m : Measurable φ :=
    ((Lp.stronglyMeasurable _).measurable).mul (Lp.stronglyMeasurable _).measurable
  have hφ_L2 := memLp_two_mul_of_memLp_four hG_L4 (hf.memLp.ae_eq hf.to_two.memLp.coeFn_toLp.symm)
  have hmean_φ : ∫ x, φ x ∂μ = ρ := by
    rw [show ρ = ⟪(hf.to_two.memLp.toLp f : Lp ℝ 2 μ),
        (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ)⟫_ℝ from by
      dsimp only [ρ]; rw [D.transportCoeff_def, hf.to_two.coe_toMeanZeroLp, ← D.coe_poissonSol],
      L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp only [φ, RCLike.inner_apply, conj_trivial])
  let ψ := meanZeroProjFun μ φ; have hψ := memLpZero_meanZeroProjFun one_le_two hφ_L2
  let C₀ : ℝ := 2 * (w 0) ^ 2 * L * ‖hψ.memLp.toLp ψ‖ ^ 2 / lam
  refine ⟨C₀, by positivity [hdec.L_nonneg, hdec.lam_pos.le], fun T hT ↦ ?_⟩
  have hst_le : ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - w 0 * ρ) ^ 2 ∂P ≤ C₀ * T⁻¹ := by
    have heq_ae : (fun ω ↦ (T⁻¹ * heStaticTerm D hdec hf hg w T ω - w 0 * ρ) ^ 2) =ᵐ[P]
        fun ω ↦ (w 0) ^ 2 * (T⁻¹) ^ 2 * (∫ t in (0 : ℝ)..T, ψ (D.traj t.toNNReal ω)) ^ 2 := by
      filter_upwards [ae_integrableOn_traj_Icc D hφ_m one_le_two hφ_L2 T] with ω hω
      rw [heStaticTerm_apply, show ∫ t in (0 : ℝ)..T, ψ (D.traj t.toNNReal ω) =
          (∫ t in (0 : ℝ)..T, φ (D.traj t.toNNReal ω)) - T * ρ from by
        simpa [ψ, meanZeroProjFun_apply, hmean_φ] using intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hω) intervalIntegrable_const]
      dsimp only [φ]
      have hsub : T⁻¹ * (w 0 * ∫ t in (0 : ℝ)..T,
            (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
            (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω)) - w 0 * ρ =
          w 0 * T⁻¹ * ((∫ t in (0 : ℝ)..T,
            (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
            (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω)) - T * ρ) := by
        calc T⁻¹ * (w 0 * ∫ t in (0 : ℝ)..T,
              (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
              (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω)) - w 0 * ρ
            = w 0 * T⁻¹ * (∫ t in (0 : ℝ)..T,
              (D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) (D.traj t.toNNReal ω) *
              (hf.to_two.memLp.toLp f : 𝒳 → ℝ) (D.traj t.toNNReal ω)) -
              w 0 * (T⁻¹ * T) * ρ := by rw [inv_mul_cancel₀ hT.ne', mul_one]; ring
          _ = _ := by ring
      rw [hsub, mul_pow, mul_pow]
    rw [integral_congr_ae heq_ae, integral_const_mul, show ∫ ω, (∫ t in (0 : ℝ)..T,
        ψ (D.traj t.toNNReal ω)) ^ 2 ∂P = (2 * T) * ((2 * T)⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
        ψ (D.traj t.toNNReal ω)) ^ 2 ∂P) by
        rw [← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hT).ne', one_mul],
      einstein_autocorrelation_eq_integral_corr D hψ.memLp hT]
    have ht_eq (t : ℝ) : ∫ ω, ψ (D.traj 0 ω) * ψ (D.traj t.toNNReal ω) ∂P =
        ⟪hψ.memLp.toLp ψ, D.semigroup t.toNNReal (hψ.memLp.toLp ψ)⟫_ℝ := by
      simpa only [tsub_zero] using D.integral_traj_mul_eq_inner_semigroup
        (zero_le : (0 : ℝ≥0) ≤ t.toNNReal) hψ.memLp hψ.memLp
    let Cψ : ℝ := L * ‖hψ.memLp.toLp ψ‖ ^ 2; have hCψ : 0 ≤ Cψ := by positivity [hdec.L_nonneg]
    have hint_le : (∫ t in (0 : ℝ)..T,
        (∫ ω, ψ (D.traj 0 ω) * ψ (D.traj t.toNNReal ω) ∂P) * (1 - t / T)) ≤ Cψ / lam := by
      refine (intervalIntegral.integral_mono_on hT.le (by simp_rw [ht_eq]; exact
        ((continuous_inner_semigroup D _ _).mul (continuous_const.sub
          (continuous_id.div_const T))).intervalIntegrable 0 T) ((by fun_prop : Continuous fun
          t : ℝ ↦ Cψ * Real.exp (-lam * t)).intervalIntegrable 0 T) fun t ht ↦ ?_).trans
        (by rw [intervalIntegral.integral_const_mul]; exact (mul_le_mul_of_nonneg_left
          (integral_exp_neg_mul_le hdec.lam_pos) hCψ).trans_eq (div_eq_mul_inv Cψ lam).symm)
      have hle := hdec.norm_semigroup_le t.toNNReal hψ.toMeanZeroLp
      rw [Real.coe_toNNReal t ht.1, hψ.coe_toMeanZeroLp] at hle; rw [ht_eq]
      exact (le_abs_self _).trans <| (abs_mul _ _).trans_le <| (mul_le_mul
        ((abs_real_inner_le_norm (hψ.memLp.toLp ψ) _).trans <| (mul_le_mul_of_nonneg_left hle
          (norm_nonneg _)).trans_eq (by dsimp only [Cψ]; ring))
        (abs_le.mpr ⟨by linarith [(div_le_one hT).mpr ht.2], by linarith [div_nonneg ht.1 hT.le]⟩)
        (abs_nonneg _) (mul_nonneg hCψ (Real.exp_nonneg _))).trans_eq (mul_one _)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by linarith))
      (by positivity)).trans_eq ?_
    dsimp only [C₀, Cψ]
    rw [show (w 0) ^ 2 * (T⁻¹) ^ 2 * (2 * T * (L * ‖hψ.memLp.toLp ψ‖ ^ 2 / lam)) =
      (2 * (w 0) ^ 2 * L * ‖hψ.memLp.toLp ψ‖ ^ 2 / lam) * (T * T⁻¹) * T⁻¹ by ring,
      mul_inv_cancel₀ hT.ne', mul_one]
  let U : Ω → ℝ := fun ω ↦ T⁻¹ * heStaticTerm D hdec hf hg w T ω - w 0 * ρ
  let b : ℝ := (∫ ω', heSingle D w f g T ω' ∂P) - w 0 * ρ
  have hU_L2 := (memLp_two_heStaticTerm_div_T D hdec hf hg hG_L4 w T).sub (memLp_const (w 0 * ρ))
  have h2 := (memLp_two_and_integral_sq_le_two_sum (u := U) (v := fun _ ↦ b)
    (z := fun ω ↦ U ω - b) (hU_L2.aestronglyMeasurable.sub aestronglyMeasurable_const)
    hU_L2 (memLp_const b) (.of_forall fun ω ↦ by nlinarith [sq_nonneg (U ω + b)])).2
  simp only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
    one_mul] at h2
  exact (integral_congr_ae (.of_forall fun ω ↦ by dsimp only [U, b]; ring)).trans_le
    (h2.trans (add_le_add (mul_le_mul_of_nonneg_left hst_le zero_le_two) le_rfl))

/-- Uniform $L^2(\mathbf{P})$ bound for
$T^{-1} A_T - \mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}]$ when $T \ge 1$. -/
theorem exists_bound_heStaticTerm_div_T (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hg : MemLpZero g 4 μ) (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) : ∃ C_A ≥ 0, ∀ T ≥ (1 : ℝ),
      ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω - ∫ ω', heSingle D w f g T ω' ∂P) ^ 2 ∂P ≤
        C_A := by
  obtain ⟨C₀, hC₀, hst⟩ := heStaticTerm_sub_expect_le D hdec hf hg hG_L4 w
  obtain ⟨C₁, _, hm⟩ :=
    exists_bound_expect_heSingle_sub_mul_transportCoeff D hdec hw hf.to_two hg.to_two
  refine ⟨2 * C₀ + 2 * C₁ ^ 2, by positivity, fun T hT ↦ ?_⟩; have hTp : 0 < T := by linarith
  have hsq : ((∫ ω', heSingle D w f g T ω' ∂P) -
      w 0 * D.transportCoeff hdec hf.to_two hg.to_two) ^ 2 ≤ C₁ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm T hTp) 2
  exact (hst T hTp).trans ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hT) hC₀) zero_le_two)
    (mul_le_mul_of_nonneg_left hsq zero_le_two)).trans_eq (by ring))

/-- Convergence $\mathbf{E}[(T^{-1} A_T - \mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{1, T}])^2]
\to 0$ as $T \to +\infty$ for general $w \in C^0([0, 1])$. -/
theorem tendsto_heStaticTerm_div_T (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hg : MemLpZero g 4 μ) (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, (T⁻¹ * heStaticTerm D hdec hf hg w T ω -
      ∫ ω', heSingle D w f g T ω' ∂P) ^ 2 ∂P) atTop (𝓝 0) := by
  obtain ⟨C₀, _, hst⟩ := heStaticTerm_sub_expect_le D hdec hf hg hG_L4 w
  have hlim2 := ((expect_heSingle_tendsto_mul_transportCoeff D hdec hw hf.to_two hg.to_two).sub
    (tendsto_const_nhds (x := w 0 * D.transportCoeff hdec hf.to_two hg.to_two))).pow 2 |>.const_mul
    2; rw [sub_self, zero_pow two_ne_zero, mul_zero] at hlim2
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ hst T hT) (by simpa only [mul_zero, add_zero]
      using ((tendsto_inv_atTop_zero.const_mul C₀).const_mul 2).add hlim2)

end StaticTerm

section DominantMartingale

private lemma measurable_cutoff_sub_div {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {U : ℝ≥0} (hUT : (U : ℝ) ≤ T) :
    Measurable (fun s : ℝ≥0 ↦ if s ≤ U then w (((U : ℝ) - (s : ℝ)) / T) else 0) :=
  (show (fun s : ℝ≥0 ↦ if s ≤ U then w (clampUnit (((U : ℝ) - (s : ℝ)) / T)) else 0) =
      fun s ↦ if s ≤ U then w (((U : ℝ) - (s : ℝ)) / T) else 0 from funext fun s ↦ by
    split_ifs with hs; exacts [congrArg w (clampUnit_sub_div_eq hT s.coe_nonneg
      (NNReal.coe_le_coe.mpr hs) hUT), rfl]) ▸ Measurable.ite measurableSet_Iic
      ((continuous_comp_clampUnit hw).comp ((continuous_const.sub NNReal.continuous_coe).div_const
        T)).measurable measurable_const

private lemma brownianIntegrable_heMartingaleInner_integrand
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) (k : κ) :
    BrownianIntegrable ℱ P (fun s ω ↦ (if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0) *
      (D.diffGrad (D.poissonSol hdec hf.to_two) k) (D.traj s ω)) := by
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw
  refine brownianIntegrable_det_mul (measurable_cutoff_sub_div hw hT hST) hM₀ (fun s ↦ ?_)
    (brownianIntegrable_diffGrad D (D.poissonSol hdec hf.to_two) k)
  split_ifs with hs; exacts [clampUnit_sub_div_eq hT s.coe_nonneg
    (NNReal.coe_le_coe.mpr hs) hST ▸ hw_bdd _, by simp [hM₀]]

/-- Square-root fourth-moment bound on $N_S$ (`heMartingaleInner`) for $0 \le S \le T$. -/
lemma sqrt_integral_pow_four_heMartingaleInner_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hw_bdd : ∀ x : ℝ, |w (clampUnit x)| ≤ M₀) {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    Real.sqrt (∫ ω, ((heMartingaleInner D hdec hf w T S ω) ^ 2) ^ 2 ∂P) ≤
      6 * M₀ ^ 2 * (S : ℝ) * Real.sqrt (∫ x, (D.chi (D.poissonSol hdec hf.to_two) x) ^ 2 ∂μ) := by
  have hbdg := integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw hM₀
    (fun x hx ↦ clampUnit_eq_of_mem hx ▸ hw_bdd x) hT hST
  rw [show (fun ω ↦ ((heMartingaleInner D hdec hf w T S ω) ^ 2) ^ 2) =
      fun ω ↦ (heMartingaleInner D hdec hf w T S ω) ^ 4 from funext fun _ ↦ by ring]
  exact (Real.sqrt_le_sqrt hbdg).trans_eq <| by
    rw [show 36 * M₀ ^ 4 * (S : ℝ) ^ 2 * ∫ x, (D.chi (D.poissonSol hdec hf.to_two) x) ^ 2 ∂μ =
        (6 * M₀ ^ 2 * (S : ℝ)) ^ 2 * ∫ x, (D.chi (D.poissonSol hdec hf.to_two) x) ^ 2 ∂μ by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- $L^2(\mathbf{P})$ membership of $T^{-1} M_T$ (`T⁻¹ * heMartingaleTerm`) for $T > 0$. -/
theorem memLp_two_heMartingaleTerm_div_T (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hg : MemLpZero g 4 μ) (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    MemLp (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) 2 P :=
  (heMartingaleTerm_def D hdec hf hg w T ▸ D.isFilteredIndepPreBrownian.memLp_indepMultiIto
    D.ae_continuous_W (brownianIntegrable_heMartingaleTerm D hdec hf hg hchiF hchiG hw hT)
    T.toNNReal).const_mul T⁻¹

private lemma integral_sq_heMartingaleInner_eq (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    ∫ ω, (heMartingaleInner D hdec hf w T S ω) ^ 2 ∂P = D.chiBar (D.poissonSol hdec hf.to_two) *
      ∫ s in (0 : ℝ)..(S : ℝ), (w (((S : ℝ) - s) / T)) ^ 2 := by
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw
  rw [heMartingaleInner_def, integral_sq_indepMultiIto_det_mul D (D.poissonSol hdec hf.to_two)
    (measurable_cutoff_sub_div hw hT hST) (fun s ↦ by
      split_ifs with hs; exacts [clampUnit_sub_div_eq hT s.coe_nonneg
        (NNReal.coe_le_coe.mpr hs) hST ▸ hw_bdd _, by simp [hM₀]]) S]
  congr 1; refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le S.coe_nonneg] at hs
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2) h,
    Real.coe_toNNReal s hs.1.le]

private lemma residual_split_and_bound (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hg : MemLpZero g 4 μ) (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) :
    let G := D.poissonSol hdec hg.to_two; let πG := meanZeroProjFun μ (D.chi G)
    ∃ (C_res : ℝ) (R : ℝ → ℝ → ℝ), 0 ≤ C_res ∧
      (∀ T > 0, StronglyMeasurable (R T) ∧ IntegrableOn (R T) (Ioc 0 T) volume ∧
        (∀ t ∈ Ioc 0 T, R T t = ∫ ω, (heMartingaleInner D hdec hf w T t.toNNReal ω) ^ 2 *
          πG (D.traj t.toNNReal ω) ∂P ∧ |R T t| ≤ C_res * t) ∧
        variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P =
          4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
            D.transportCoeff hdec hg.to_two hg.to_two + (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, R T t) := by
  have := D.isProbabilityMeasure; let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two; let πG : 𝒳 → ℝ := meanZeroProjFun μ (D.chi G)
  have hπm : Measurable πG := by
    simp only [πG, meanZeroProjFun_def]; exact (D.measurable_chi G).sub measurable_const
  have hπL2 := memLpZero_meanZeroProjFun one_le_two hchiG
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw.continuousOn
  let C_res := 6 * M₀ ^ 2 * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) * Real.sqrt (∫ x, (πG x) ^ 2 ∂μ)
  let R : ℝ → ℝ → ℝ := fun T t ↦ ∫ ω, (if (t.toNNReal : ℝ) ≤ T then
    heMartingaleInnerCont D hdec hf w T t.toNNReal ω else 0) ^ 2 * πG (D.traj t.toNNReal ω) ∂P
  refine ⟨C_res, R, by positivity, fun T hT ↦ ?_⟩
  let N : ℝ → Ω → ℝ := fun t ↦ heMartingaleInner D hdec hf w T t.toNNReal
  have hR_sm : StronglyMeasurable (R T) := (((((isStronglyPredictable_heMartingaleInnerCont_ite D
    hdec hf hw hT).mono ℱ.predictable_le_prod).measurable.comp ((measurable_real_toNNReal.comp
    measurable_fst).prodMk measurable_snd)).pow_const 2).mul (hπm.comp
    (D.measurable_uncurry_traj.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
    measurable_snd)))).stronglyMeasurable.integral_prod_right'
  have hR_props : ∀ t ∈ Ioc 0 T, R T t = ∫ ω, (N t ω) ^ 2 * πG (D.traj t.toNNReal ω) ∂P ∧
      |R T t| ≤ C_res * t := fun t ht ↦ by
    have htT : (t.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2
    have h4 := sqrt_integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw.continuousOn hM₀
      hw_bdd hT htT; rw [Real.coe_toNNReal t ht.1.le] at h4
    have hπeq := (D.hasLaw_traj t.toNNReal).integral_comp (hπm.pow_const 2).aestronglyMeasurable
    rw [show R T t = ∫ ω, (N t ω) ^ 2 * πG (D.traj t.toNNReal ω) ∂P from integral_congr_ae
      ((heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw hT htT).mono fun _ hω ↦ by
        dsimp only; simp only [htT, ↓reduceIte, hω, N])]
    refine ⟨rfl, (abs_integral_mul_le_sqrt_mul_sqrt (memLp_sq_of_memLp_four
      (memLp_four_heMartingaleInner D hdec hf hchiF hw.continuousOn hT htT))
      ((D.hasLaw_traj t.toNNReal).memLp_comp hπL2.memLp)).trans ?_⟩
    dsimp only [Function.comp_apply] at hπeq ⊢; rw [hπeq]
    exact (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)).trans_eq (by dsimp [C_res, F]; ring)
  have hR_int : IntegrableOn (R T) (Ioc 0 T) volume := (integrableOn_const (C := C_res * T)
    (hs := by simp)).mono' hR_sm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ Real.norm_eq_abs _ ▸ (hR_props t ht).2.trans (mul_le_mul_of_nonneg_left ht.2
        (by positivity)))
  have hN_sq {t : ℝ} (ht : t ∈ Ioc 0 T) : D.chiBar G * ∫ ω, (N t ω) ^ 2 ∂P =
      D.chiBar G * D.chiBar F * ∫ s in (0 : ℝ)..t, (w ((t - s) / T)) ^ 2 := by
    simp only [N, integral_sq_heMartingaleInner_eq D hdec hf hw.continuousOn hT
      (by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2), Real.coe_toNNReal t ht.1.le]; ring
  have hsplit_t : (∫ t in (0 : ℝ)..T, ∫ ω, (N t ω) ^ 2 * D.chi G (D.traj t.toNNReal ω) ∂P) =
      (∫ t in (0 : ℝ)..T, D.chiBar G * ∫ ω, (N t ω) ^ 2 ∂P) + ∫ t in (0 : ℝ)..T, R T t := by
    rw [← intervalIntegral.integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        hT.le).mpr ((((continuousOn_conv_Icc (φ := fun x ↦ (w x) ^ 2) (hw.continuousOn.pow 2)
        hT (integrableOn_const (C := (1 : ℝ)) (hs := by simp))).const_mul (D.chiBar G *
        D.chiBar F)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun t ht ↦ by
        simp only [mul_one, hN_sq ht]) measurableSet_Ioc))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hR_int)]
    refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hT.le] at ht
    have hNL2 := memLp_sq_of_memLp_four (memLp_four_heMartingaleInner D hdec hf hchiF
      hw.continuousOn hT (by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2))
    rw [(hR_props t ht).1, show (fun ω ↦ (N t ω) ^ 2 * D.chi G (D.traj t.toNNReal ω)) =
        fun ω ↦ D.chiBar G * (N t ω) ^ 2 + (N t ω) ^ 2 * πG (D.traj t.toNNReal ω) from
      funext fun _ ↦ by simp only [πG, meanZeroProjFun_apply, D.chiBar_def]; ring,
      integral_add (f := fun ω ↦ D.chiBar G * (N t ω) ^ 2)
        (g := fun ω ↦ (N t ω) ^ 2 * πG (D.traj t.toNNReal ω))
        ((hNL2.integrable one_le_two).const_mul _)
        (hNL2.integrable_mul ((D.hasLaw_traj t.toNNReal).memLp_comp hπL2.memLp)),
      integral_const_mul]
  have hlead_eq : (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, D.chiBar G * ∫ ω, (N t ω) ^ 2 ∂P =
      4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two := by
    have hcbF : D.chiBar F = 2 * D.transportCoeff hdec hf.to_two hf.to_two := by
      linarith [D.inner_poissonSol_eq_half_chiBar hdec hf.to_two]
    have hcbG : D.chiBar G = 2 * D.transportCoeff hdec hg.to_two hg.to_two := by
      linarith [D.inner_poissonSol_eq_half_chiBar hdec hg.to_two]
    rw [show (∫ t in (0 : ℝ)..T, D.chiBar G * ∫ ω, (N t ω) ^ 2 ∂P) = (D.chiBar G * D.chiBar F) *
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, (w ((t - s) / T)) ^ 2 by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr_ae
        (.of_forall fun t ht ↦ by rw [uIoc_of_le hT.le] at ht; exact hN_sq ht),
      integral_triangle_div_eq hT (f := fun x ↦ (w x) ^ 2) (hw.continuousOn.pow 2),
      show (∫ v in (0 : ℝ)..1, (w v) ^ 2 * (1 - v)) = heWeightFactor w from by
        rw [heWeightFactor_def]; exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
      hcbG, hcbF, show (T ^ 2)⁻¹ * (2 * D.transportCoeff hdec hg.to_two hg.to_two *
        (2 * D.transportCoeff hdec hf.to_two hf.to_two) * (T ^ 2 * heWeightFactor w)) =
      (T ^ 2)⁻¹ * T ^ 2 * (4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two) by ring,
      inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'), one_mul]
  refine ⟨hR_sm, hR_int, hR_props, ?_⟩
  rw [variance_inv_mul_heMartingaleTerm_eq D hdec hf hg hchiF hchiG hw hT, hsplit_t, mul_add,
    hlead_eq]

/-- Uniform variance bound on $(0, +\infty)$ for $T^{-1} M_T$ (`T⁻¹ * heMartingaleTerm`) under
$w \in C^1([0, 1])$ and $\chi_F, \chi_G \in L^2(\mu)$. -/
theorem uniform_bound_heMartingaleTerm_div_T
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) :
    ∃ C_M ≥ 0, ∀ T > 0, variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P ≤ C_M := by
  obtain ⟨C_res, R, hC_res, hR⟩ := residual_split_and_bound D hdec hf hg hchiF hchiG hw
  have hw_nn : 0 ≤ heWeightFactor w := by
    rw [heWeightFactor_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun _ hv ↦
      mul_nonneg (sub_nonneg.mpr hv.2) (sq_nonneg _)
  have hV₀ : 0 ≤ 4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
      D.transportCoeff hdec hg.to_two hg.to_two := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    hw_nn) (D.transportCoeff_self_nonneg hdec hf.to_two))
    (D.transportCoeff_self_nonneg hdec hg.to_two)
  refine ⟨4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
      D.transportCoeff hdec hg.to_two hg.to_two + C_res / 2, by positivity, fun T hT ↦ ?_⟩
  obtain ⟨_, hR_int, hR_props, hvar⟩ := hR T hT
  have hle := setIntegral_mono_ae_restrict hR_int
    ((by fun_prop : Continuous fun t : ℝ ↦ C_res * t).intervalIntegrable 0 T).1
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (le_abs_self _).trans (hR_props t ht).2)
  rw [intervalIntegral.integral_of_le hT.le] at hvar
  have hres_le : (T ^ 2)⁻¹ * ∫ t in Ioc (0 : ℝ) T, R T t ≤ C_res / 2 :=
    (mul_le_mul_of_nonneg_left (hle.trans_eq (show ∫ t in Ioc (0 : ℝ) T, C_res * t =
      C_res / 2 * T ^ 2 by rw [← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_const_mul, integral_id]; ring)) (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm (T ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hT.ne'),
        mul_one])
  linarith [hvar, hres_le]

private lemma heMartingaleInner_sub_sq_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hw_bdd : ∀ x : ℝ, |w (clampUnit x)| ≤ M₀)
    (hw₁_bdd : ∀ x : ℝ, |derivWithin w (Icc 0 1) (clampUnit x)| ≤ M₁)
    {T : ℝ} (hT : 0 < T) {S' S : ℝ≥0} (hS'S : S' ≤ S) (hST : (S : ℝ) ≤ T) :
    ∫ ω, (heMartingaleInner D hdec hf w T S ω - heMartingaleInner D hdec hf w T S' ω) ^ 2 ∂P ≤
      D.chiBar (D.poissonSol hdec hf.to_two) * (M₁ ^ 2 * ((S : ℝ) - (S' : ℝ)) ^ 2 / T ^ 2 *
        (S' : ℝ) + M₀ ^ 2 * ((S : ℝ) - (S' : ℝ))) := by
  let F := D.poissonSol hdec hf.to_two; have hS'T := (NNReal.coe_le_coe.mpr hS'S).trans hST
  let φS : ℝ≥0 → ℝ := fun s ↦ if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0
  let φS' : ℝ≥0 → ℝ := fun s ↦ if s ≤ S' then w (((S' : ℝ) - (s : ℝ)) / T) else 0
  have hKS := brownianIntegrable_heMartingaleInner_integrand D hdec hf hw.continuousOn hT hST
  have hKS' := brownianIntegrable_heMartingaleInner_integrand D hdec hf hw.continuousOn hT hS'T
  let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
  have hstop (k : κ) : ∀ᵐ ω ∂P,
      (coord k).itoIntegral (fun s ω' ↦ φS' s * (D.diffGrad F k) (D.traj s ω')) S ω =
      (coord k).itoIntegral (fun s ω' ↦ φS' s * (D.diffGrad F k) (D.traj s ω')) S' ω := by
    have hind := ((coord k).itoIntegral_indicator_Iic_indist (D.ae_continuous_W k)
      (hKS' k) S').ae_eq_eval S
    rwa [show (fun s ω ↦ if s ≤ S' then φS' s * (D.diffGrad F k) (D.traj s ω) else 0) =
        fun s ω ↦ φS' s * (D.diffGrad F k) (D.traj s ω) from funext fun s ↦ funext fun ω ↦ by
      dsimp only [φS']; by_cases hs : s ≤ S' <;> simp [hs], min_eq_right hS'S] at hind
  have hsub_ae : (fun ω ↦ heMartingaleInner D hdec hf w T S ω -
        heMartingaleInner D hdec hf w T S' ω) =ᵐ[P] indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω ↦ (φS s - φS' s) * (D.diffGrad F k) (D.traj s ω)) S := by
    filter_upwards [ae_all_iff.mpr hstop, indepMultiIto_sub_ae_eq D hKS hKS' S] with ω h1 h2
    rw [heMartingaleInner_apply, heMartingaleInner_apply, show indepMultiIto
        D.isFilteredIndepPreBrownian (fun k s ω' ↦ φS' s * (D.diffGrad F k) (D.traj s ω')) S' ω =
      indepMultiIto D.isFilteredIndepPreBrownian
        (fun k s ω' ↦ φS' s * (D.diffGrad F k) (D.traj s ω')) S ω by
      simp only [indepMultiIto_apply]; exact Finset.sum_congr rfl fun k _ ↦ (h1 k).symm, ← h2]
    congr 1; ext k s ω'; dsimp only [φS, φS']; ring
  have hφ_bdd (s : ℝ≥0) : |φS s - φS' s| ≤ 2 * M₀ := by
    have hb {U : ℝ≥0} (hUT : (U : ℝ) ≤ T) :
        |if s ≤ U then w (((U : ℝ) - (s : ℝ)) / T) else 0| ≤ M₀ := by
      split_ifs with hs; exacts [clampUnit_sub_div_eq hT s.coe_nonneg
        (NNReal.coe_le_coe.mpr hs) hUT ▸ hw_bdd _, by simp [hM₀]]
    exact (abs_sub _ _).trans (by linarith [hb hST, hb hS'T])
  have hm := (measurable_cutoff_sub_div hw.continuousOn hT hST).sub
    (measurable_cutoff_sub_div hw.continuousOn hT hS'T)
  rw [integral_congr_ae (hsub_ae.mono fun _ hω ↦ congrArg (· ^ 2) hω),
    integral_sq_indepMultiIto_det_mul D F (φ := fun s ↦ φS s - φS' s) hm hφ_bdd S]
  refine mul_le_mul_of_nonneg_left ?_ (D.chiBar_nonneg F)
  have hS'S_r : (S' : ℝ) ≤ (S : ℝ) := NNReal.coe_le_coe.mpr hS'S
  let g : ℝ → ℝ := fun s ↦ (φS s.toNNReal - φS' s.toNNReal) ^ 2
  have hg_ii {a b : ℝ} (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ((integrableOn_const (C := (2 * M₀) ^ 2)
      (hs := by simp)).mono' ((hm.comp measurable_real_toNNReal).pow_const
      2).aestronglyMeasurable (.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bdd s.toNNReal) 2))
  let c₁ := M₁ ^ 2 * ((S : ℝ) - (S' : ℝ)) ^ 2 / T ^ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg_ii S'.coe_nonneg) (hg_ii hS'S_r)]
  refine add_le_add ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      intervalIntegral.norm_integral_le_of_norm_le_const (C := c₁) fun s hs ↦ ?_).trans_eq
      (by dsimp only [c₁]; simp [abs_of_nonneg S'.coe_nonneg])))
    ((le_abs_self _).trans ((Real.norm_eq_abs _ ▸
      intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀ ^ 2) fun s hs ↦ ?_).trans_eq
      (by simp [abs_of_nonneg (sub_nonneg.mpr hS'S_r)])))
  · rw [uIoc_of_le S'.coe_nonneg] at hs; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlip := Convex.norm_image_sub_le_of_norm_derivWithin_le (hw.differentiableOn one_ne_zero)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact clampUnit_eq_of_mem hu ▸ hw₁_bdd u)
      (convex_Icc 0 1) ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le, (div_le_one hT).mpr
        (by linarith [hs.1, hS'T])⟩ ⟨div_nonneg (sub_nonneg.mpr (hs.2.trans hS'S_r)) hT.le,
        (div_le_one hT).mpr (by linarith [hs.1, hST])⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show ((S : ℝ) - s) / T - ((S' : ℝ) - s) / T =
        ((S : ℝ) - (S' : ℝ)) / T by ring, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hS'S_r) hT.le)]
      at hlip; dsimp only [g, φS, φS']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans hS'S_r))
        h), ite_eq_left_iff.mpr (fun h ↦ absurd (Real.toNNReal_le_iff_le_coe.mpr hs.2) h),
      Real.coe_toNNReal s hs.1.le, ← sq_abs (w (((S : ℝ) - s) / T) - w (((S' : ℝ) - s) / T))]
    exact (pow_le_pow_left₀ (abs_nonneg _) hlip 2).trans_eq (by dsimp only [c₁]; ring)
  · rw [uIoc_of_le hS'S_r] at hs; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hs0 : 0 ≤ s := S'.coe_nonneg.trans hs.1.le; dsimp only [g, φS, φS']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Real.toNNReal_le_iff_le_coe.mpr hs.2) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0, not_le]; exact hs.1)),
      sub_zero, Real.coe_toNNReal s hs0, ← sq_abs (w (((S : ℝ) - s) / T))]
    exact pow_le_pow_left₀ (abs_nonneg _) (clampUnit_eq_of_mem ⟨div_nonneg (sub_nonneg.mpr hs.2)
      hT.le, (div_le_one hT).mpr (by linarith [hs0, hST])⟩ ▸ hw_bdd _) 2

private lemma tendsto_residual_pointwise
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun T : ℝ ↦ (z * T)⁻¹ * ∫ ω, (heMartingaleInner D hdec hf w T (z * T).toNNReal ω) ^ 2 *
        meanZeroProjFun μ (D.chi (D.poissonSol hdec hg.to_two)) (D.traj (z * T).toNNReal ω) ∂P)
      atTop (𝓝 0) := by
  have := D.isProbabilityMeasure; let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two; let πG := meanZeroProjFun μ (D.chi G)
  have hπm : Measurable πG := by
    simp only [πG, meanZeroProjFun_def]; exact (D.measurable_chi G).sub measurable_const
  have hπL4 := memLpZero_meanZeroProjFun (by norm_num) hchiG; have hπL2 := hπL4.to_two
  obtain ⟨M₀, hM₀, hw_bdd⟩ := exists_nonneg_bound_Icc hw.continuousOn
  obtain ⟨M₁, _, hw₁_bdd⟩ := exists_nonneg_bound_Icc (continuousOn_derivWithin_Icc hw)
  let K₁ := 6 * M₀ ^ 2 * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) * L * ‖hπL2.memLp.toLp πG‖
  let K₂ := 24 * M₀ ^ 2 * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) * Real.sqrt (∫ x, (πG x) ^ 4 ∂μ)
  have hStop : Tendsto (fun T : ℝ ↦ z * T) atTop atTop := tendsto_id.const_mul_atTop hz.1
  have hsqtop := Real.tendsto_sqrt_atTop.comp hStop
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, add_zero, Real.sqrt_zero, zero_mul,
      Function.comp_apply] using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hsqtop.const_mul_atTop hdec.lam_pos))).const_mul K₁).add (((((tendsto_inv_atTop_zero.comp
      hStop).const_mul (M₁ ^ 2)).add ((tendsto_inv_atTop_zero.comp hsqtop).const_mul
      (M₀ ^ 2))).const_mul (D.chiBar F)).sqrt.mul_const (Real.sqrt K₂)))
  filter_upwards [eventually_ge_atTop (max (z⁻¹) 1)] with T hT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT_ge)
  have hSr1 : 1 ≤ z * T := (mul_inv_cancel₀ hz.1.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hT_ge) hz.1.le)
  let Sr := z * T; let Sr' := Sr - Real.sqrt Sr
  have hSr'_nn : 0 ≤ Sr' := sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
  have hSr'_le : Sr' ≤ Sr := sub_le_self _ (Real.sqrt_nonneg _); have hSne : Sr ≠ 0 := by linarith
  have hST : Sr ≤ T := mul_le_of_le_one_left hT_pos.le hz.2
  let S := Sr.toNNReal; let S' := Sr'.toNNReal
  have hSc : (S : ℝ) = Sr := Real.coe_toNNReal Sr (by linarith)
  have hSc' : (S' : ℝ) = Sr' := Real.coe_toNNReal Sr' hSr'_nn
  have hS'S : S' ≤ S := by rw [← NNReal.coe_le_coe, hSc, hSc']; exact hSr'_le
  let NS := heMartingaleInner D hdec hf w T S; let NS' := heMartingaleInner D hdec hf w T S'
  have hNS := memLp_four_heMartingaleInner D hdec hf hchiF hw.continuousOn hT_pos (hSc ▸ hST)
  have hNS' := memLp_four_heMartingaleInner D hdec hf hchiF hw.continuousOn hT_pos
    (hSc' ▸ hSr'_le.trans hST)
  have hπS4 := (D.hasLaw_traj S).memLp_comp hπL4.memLp
  have hπS2 := (D.hasLaw_traj S).memLp_comp hπL2.memLp
  have hi1 := (memLp_sq_of_memLp_four hNS').integrable_mul hπS2
  have hi2 := ((memLp_sq_of_memLp_four hNS).sub (memLp_sq_of_memLp_four hNS')).integrable_mul hπS2
  have hterm1 :
      |Sr⁻¹ * ∫ ω, (NS' ω) ^ 2 * πG (D.traj S ω) ∂P| ≤ K₁ * Real.exp (-lam * Real.sqrt Sr) := by
    have hsm' : StronglyMeasurable[ℱ S'] NS' := by
      dsimp only [NS']; rw [heMartingaleInner_def]
      exact (D.isFilteredIndepPreBrownian.isStronglyPredictable_indepMultiIto D.ae_continuous_W
        (brownianIntegrable_heMartingaleInner_integrand D hdec hf hw.continuousOn hT_pos
          (hSc' ▸ hSr'_le.trans hST))).stronglyAdapted S'
    have hcond : ∫ ω, (NS' ω) ^ 2 * πG (D.traj S ω) ∂P =
        ∫ ω, (NS' ω) ^ 2 * (D.semigroup (S - S') (hπL2.memLp.toLp πG)) (D.traj S' ω) ∂P := by
      rw [← integral_condExp (ℱ.le S')]
      refine (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left (f := fun ω ↦ (NS' ω) ^ 2)
        (g := fun ω ↦ πG (D.traj S ω)) (hsm'.pow 2) hi1 (hπS2.integrable one_le_two))).trans
        (integral_congr_ae ?_)
      filter_upwards [D.condExp_traj hS'S πG hπL2.memLp] with ω hω
      dsimp only [Pi.mul_apply] at hω ⊢; rw [hω]
    have hsq2 : Real.sqrt
        (∫ ω, ((D.semigroup (S - S') (hπL2.memLp.toLp πG)) (D.traj S' ω)) ^ 2 ∂P) ≤
        L * ‖hπL2.memLp.toLp πG‖ * Real.exp (-lam * Real.sqrt Sr) := by
      let u := D.semigroup (S - S') (hπL2.memLp.toLp πG)
      have hlaw := (D.hasLaw_traj S').integral_comp
        ((Lp.stronglyMeasurable u).measurable.pow_const 2).aestronglyMeasurable
      have hdec_le := hdec.norm_semigroup_le (S - S') hπL2.toMeanZeroLp
      rw [hπL2.coe_toMeanZeroLp, NNReal.coe_sub hS'S, hSc, hSc',
        show Sr - (Sr - Real.sqrt Sr) = Real.sqrt Sr by ring] at hdec_le
      dsimp only [Function.comp_apply] at hlaw
      rw [hlaw, ← l2_norm_eq_sqrt (u : 𝒳 → ℝ) (Lp.memLp u), Lp.toLp_coeFn]
      exact hdec_le.trans_eq (by ring)
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (memLp_sq_of_memLp_four hNS')
      ((D.hasLaw_traj S').memLp_comp (Lp.memLp (D.semigroup (S - S') (hπL2.memLp.toLp πG))))
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by linarith)), hcond]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul
      ((sqrt_integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw.continuousOn hM₀ hw_bdd
        hT_pos (hSc' ▸ hSr'_le.trans hST)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hSc' ▸ hSr'_le) (by positivity)) (Real.sqrt_nonneg _)))
      hsq2 (Real.sqrt_nonneg _) (by positivity))) (by positivity)).trans_eq (by
        dsimp only [K₁, F]; rw [show Sr⁻¹ * (6 * M₀ ^ 2 * Sr * √(∫ x, D.chi F x ^ 2 ∂μ) *
          (L * ‖hπL2.memLp.toLp πG‖ * Real.exp (-lam * √Sr))) = Sr⁻¹ * Sr * (6 * M₀ ^ 2 *
            √(∫ x, D.chi F x ^ 2 ∂μ) * L * ‖hπL2.memLp.toLp πG‖ * Real.exp (-lam * √Sr)) by ring,
          inv_mul_cancel₀ hSne, one_mul])
  have hterm2 : |Sr⁻¹ * ∫ ω, ((NS ω) ^ 2 - (NS' ω) ^ 2) * πG (D.traj S ω) ∂P| ≤
      Real.sqrt (D.chiBar F * (M₁ ^ 2 * Sr⁻¹ + M₀ ^ 2 * (Real.sqrt Sr)⁻¹)) * Real.sqrt K₂ := by
    let A : Ω → ℝ := fun ω ↦ NS ω - NS' ω
    let B : Ω → ℝ := fun ω ↦ (NS ω + NS' ω) * πG (D.traj S ω)
    have hA :
        Sr⁻¹ * ∫ ω, (A ω) ^ 2 ∂P ≤ D.chiBar F * (M₁ ^ 2 * Sr⁻¹ + M₀ ^ 2 * (Real.sqrt Sr)⁻¹) := by
      have hsub := heMartingaleInner_sub_sq_le D hdec hf hw hM₀ hw_bdd hw₁_bdd
        hT_pos hS'S (hSc ▸ hST)
      rw [hSc, hSc', show Sr - Sr' = Real.sqrt Sr by dsimp only [Sr']; ring,
        Real.sq_sqrt (by linarith)] at hsub
      have hle_in :
          M₁ ^ 2 * Sr / T ^ 2 * Sr' + M₀ ^ 2 * Real.sqrt Sr ≤ M₁ ^ 2 + M₀ ^ 2 * Real.sqrt Sr := by
        linarith [mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hT_pos)).mpr (sq T ▸
          mul_le_mul hST (hSr'_le.trans hST) hSr'_nn hT_pos.le)) (sq_nonneg M₁),
          show M₁ ^ 2 * Sr / T ^ 2 * Sr' = M₁ ^ 2 * (Sr * Sr' / T ^ 2) by ring]
      have hsqinv : Sr⁻¹ * Real.sqrt Sr = (Real.sqrt Sr)⁻¹ := by
        rw [show Sr⁻¹ = (Real.sqrt Sr * Real.sqrt Sr)⁻¹ by rw [Real.mul_self_sqrt (by linarith)],
          mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne', mul_one]
      refine (mul_le_mul_of_nonneg_left (hsub.trans (mul_le_mul_of_nonneg_left hle_in
        (D.chiBar_nonneg F))) (by positivity)).trans_eq (by rw [← hsqinv]; ring)
    have hB : Sr⁻¹ * ∫ ω, (B ω) ^ 2 ∂P ≤ K₂ := by
      have hπeq : ∫ ω, ((πG (D.traj S ω)) ^ 2) ^ 2 ∂P = ∫ x, (πG x) ^ 4 ∂μ := by
        simpa only [Function.comp_apply, show ∀ r : ℝ, (r ^ 2) ^ 2 = r ^ 4 from fun _ ↦ by ring]
          using (D.hasLaw_traj S).integral_comp (hπm.pow_const 4).aestronglyMeasurable
      have hU {U : ℝ≥0} (hUT : (U : ℝ) ≤ T) (hUS : (U : ℝ) ≤ Sr)
          (hNU : MemLp (heMartingaleInner D hdec hf w T U) 4 P) :
          ∫ ω, (heMartingaleInner D hdec hf w T U ω * πG (D.traj S ω)) ^ 2 ∂P ≤ 6 * M₀ ^ 2 *
            Sr * Real.sqrt (∫ x, (D.chi F x) ^ 2 ∂μ) * Real.sqrt (∫ x, (πG x) ^ 4 ∂μ) := by
        rw [integral_congr_ae (.of_forall fun _ ↦ mul_pow _ _ 2)]
        have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
          (memLp_sq_of_memLp_four hNU) (memLp_sq_of_memLp_four hπS4))
        dsimp only [Function.comp_apply] at hπeq hcs; rw [hπeq] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right ((sqrt_integral_pow_four_heMartingaleInner_le D
          hdec hf hchiF hw.continuousOn hM₀ hw_bdd hT_pos hUT).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hUS (by positivity)) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _))
      have hBsp := (memLp_two_and_integral_sq_le_two_sum (u := fun ω ↦ NS ω * πG (D.traj S ω))
        (v := fun ω ↦ NS' ω * πG (D.traj S ω)) (z := B)
        (memLp_two_mul_of_memLp_four (hNS.add hNS') hπS4).aestronglyMeasurable
        (memLp_two_mul_of_memLp_four hNS hπS4) (memLp_two_mul_of_memLp_four hNS' hπS4)
        (.of_forall fun ω ↦ by
          dsimp only [B]; nlinarith [sq_nonneg ((NS ω - NS' ω) * πG (D.traj S ω))])).2
      have hB_le : ∫ ω, (B ω) ^ 2 ∂P ≤ Sr * K₂ :=
        hBsp.trans ((add_le_add (mul_le_mul_of_nonneg_left (hU (hSc ▸ hST) hSc.le hNS) zero_le_two)
          (mul_le_mul_of_nonneg_left (hU (hSc' ▸ hSr'_le.trans hST) (hSc' ▸ hSr'_le) hNS')
            zero_le_two)).trans_eq (by dsimp only [K₂, F]; ring))
      exact (mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hSne, one_mul])
    have hcs_AB := abs_integral_mul_le_sqrt_mul_sqrt ((hNS.mono_exponent (by norm_num)).sub
      (hNS'.mono_exponent (by norm_num))) (memLp_two_mul_of_memLp_four (hNS.add hNS') hπS4)
    change |∫ ω, A ω * B ω ∂P| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂P)
      at hcs_AB
    rw [show (fun ω ↦ ((NS ω) ^ 2 - (NS' ω) ^ 2) * πG (D.traj S ω)) = fun ω ↦ A ω * B ω
        from funext fun _ ↦ by dsimp only [A, B]; ring, abs_mul, abs_of_pos (inv_pos.mpr
        (by linarith))]
    exact ((mul_le_mul_of_nonneg_left hcs_AB (by positivity)).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), mul_mul_mul_comm,
        Real.mul_self_sqrt (by positivity)])).trans (mul_le_mul (Real.sqrt_le_sqrt hA)
      (Real.sqrt_le_sqrt hB) (by positivity) (by positivity))
  rw [Real.norm_eq_abs, show Sr⁻¹ * ∫ ω, (NS ω) ^ 2 * πG (D.traj S ω) ∂P = Sr⁻¹ * ∫ ω,
      (NS' ω) ^ 2 * πG (D.traj S ω) ∂P + Sr⁻¹ * ∫ ω, ((NS ω) ^ 2 - (NS' ω) ^ 2) * πG
      (D.traj S ω) ∂P from by
    rw [show (fun ω ↦ (NS ω) ^ 2 * πG (D.traj S ω)) = fun ω ↦ (NS' ω) ^ 2 * πG (D.traj S ω) +
        ((NS ω) ^ 2 - (NS' ω) ^ 2) * πG (D.traj S ω) from funext fun _ ↦ by ring,
      integral_add (f := fun ω ↦ (NS' ω) ^ 2 * πG (D.traj S ω))
        (g := fun ω ↦ ((NS ω) ^ 2 - (NS' ω) ^ 2) * πG (D.traj S ω)) hi1 hi2, mul_add]]
  exact (abs_add_le _ _).trans (add_le_add (by simpa only [neg_mul] using hterm1) hterm2)

/-- Asymptotic variance limit of the dominant outer martingale $T^{-1} M_T$: under
$w \in C^1([0, 1])$, $\chi_F \in L^2(\mu)$, and $\chi_G \in L^4(\mu)$,
$\lim_{T \to +\infty} \mathrm{Var}(T^{-1} M_T) = 4 \zeta_w \rho(f, f) \rho(g, g)$. -/
theorem tendsto_heMartingaleTerm_div_T
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) :
    Tendsto (fun T : ℝ ↦ variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P)
      atTop (𝓝 (4 * heWeightFactor w * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec hg.to_two hg.to_two)) := by
  obtain ⟨C_res, R, hC_res, hR⟩ := residual_split_and_bound D hdec hf hg hchiF
    (hchiG.mono_exponent (by norm_num)) hw
  have hres_tend : Tendsto (fun T : ℝ ↦ (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, R T t) atTop (𝓝 0) := by
    let g_T : ℝ → ℝ → ℝ := fun T z ↦ T⁻¹ * R T (z * T)
    have hlim_dct : Tendsto (fun T ↦ ∫ z in Ioc (0 : ℝ) 1, g_T T z) atTop (𝓝 0) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (F := g_T)
        (f := fun _ ↦ (0 : ℝ)) (l := atTop) (fun _ ↦ C_res)
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ((hR T hT).1.comp_measurable
          (measurable_id.mul measurable_const)).const_mul T⁻¹ |>.aestronglyMeasurable)
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (ae_restrict_mem measurableSet_Ioc).mono
          fun z hz ↦ by
            rw [Real.norm_eq_abs]; dsimp only [g_T]
            have hzT : z * T ∈ Ioc 0 T := ⟨mul_pos hz.1 hT, mul_le_of_le_one_left hT.le hz.2⟩
            calc |T⁻¹ * R T (z * T)| = T⁻¹ * |R T (z * T)| := by
                  rw [abs_mul, abs_of_pos (inv_pos.mpr hT)]
              _ ≤ T⁻¹ * (C_res * (z * T)) :=
                  mul_le_mul_of_nonneg_left ((hR T hT).2.2.1 _ hzT).2 (by positivity)
              _ = C_res * z := by
                  rw [show T⁻¹ * (C_res * (z * T)) = C_res * z * (T⁻¹ * T) by ring,
                    inv_mul_cancel₀ hT.ne', mul_one]
              _ ≤ C_res := (mul_le_mul_of_nonneg_left hz.2 hC_res).trans_eq (mul_one _))
        (integrable_const C_res (μ := volume.restrict (Ioc (0 : ℝ) 1)))
        ((ae_restrict_mem measurableSet_Ioc).mono fun z hz ↦ by
          have hpt := (tendsto_residual_pointwise D hdec hf hg hchiF hchiG hw hz).const_mul z
          rw [mul_zero] at hpt; refine hpt.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
          have hzT : z * T ∈ Ioc 0 T := ⟨mul_pos hz.1 hT, mul_le_of_le_one_left hT.le hz.2⟩
          dsimp only [g_T]; rw [((hR T hT).2.2.1 _ hzT).1]
          rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz.1.ne', one_mul])
    refine hlim_dct.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    have hcomp := intervalIntegral.integral_comp_mul_right (f := R T) hT.ne' (a := 0) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul] at hcomp
    rw [← intervalIntegral.integral_of_le zero_le_one,
      show ∫ z in (0 : ℝ)..1, g_T T z = T⁻¹ * ∫ z in (0 : ℝ)..1, R T (z * T) from
        intervalIntegral.integral_const_mul _ _, hcomp, ← mul_assoc, ← sq, inv_pow]
  refine (show Tendsto (fun T : ℝ ↦ _ + (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, R T t)
      atTop (𝓝 _) by simpa only [add_zero] using tendsto_const_nhds.add hres_tend).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (hR T hT).2.2.2.symm)

end DominantMartingale

end Papers.arxiv_2410_00278
end
end
