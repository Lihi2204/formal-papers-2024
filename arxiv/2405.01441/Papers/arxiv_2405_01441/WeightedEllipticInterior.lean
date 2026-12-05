module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.WeightedEllipticSolver
public import TauCeti.Analysis.PDE.Regularity.Interior
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.PDE.EnergyForm.Continuity
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Interior $W^{2,2}$ Elliptic Regularity for Weak Drift-Laplacian Solutions

Local interior $W^{2,2}$ elliptic regularity on bounded balls for weak solutions
$\psi \in H^1(\mu)$ of the drift-Laplacian equation
$-\Delta\psi + \langle\nabla\phi, \nabla\psi\rangle = f_0$
under $d\mu = e^{-\phi}\,dx$ with $\phi \in C^2(\mathbb{R}^n)$, supporting Proposition 1 Part B of
Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn inequality*
(`arXiv:2405.01441v1`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2405_01441.WeightedH1.exists_interior_w22_drift_laplacian`: interior $W^{2,2}$
  regularity on bounded open balls $B(0, r)$ and identification of the weak Hessian trace.

## Source correspondence

- `main.tex`, Proposition 1 (`lines 109--113`), citing
  Carrapatoso--Dolbeault--Hérau--Mischler--Mouhot `[CDHMM, Theorem 1]`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

private lemma neg_eq_sub_of_add_eq {a b c : ℝ} (h : a + b = c) : -a = b - c := by
  linarith

private lemma volume_absolutelyContinuous_withDensity_exp_neg {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ μ := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-φ x))) :=
    (Real.continuous_exp.comp hφ.neg).measurable.ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff hmeas] at hμs
  have hae0 : ∀ᵐ x ∂volume.restrict s, False := by
    filter_upwards [hμs] with x hx
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-φ x))).ne' hx
  rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae0

private lemma tsupport_gradient_subset₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : E → ℝ) : tsupport (gradient u) ⊆ tsupport u :=
  closure_minimal (fun x hx ↦ tsupport_fderiv_subset ℝ
    (subset_tsupport (fderiv ℝ u) fun h0 ↦ hx (ext_inner_right ℝ fun v ↦ by
      rw [inner_gradient_left, h0, zero_apply, inner_zero_left])))
    (isClosed_tsupport u)

private lemma contDiff_gradient_of_succ₀ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (k + 1) u) :
    ContDiff ℝ k (gradient u) :=
  ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hu.fderiv_right (m := k) (by norm_cast))

private lemma hasCompactSupport_gradient_of₀ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (gradient u) :=
  HasCompactSupport.of_support_subset_isCompact hu.isCompact
    ((subset_tsupport _).trans (tsupport_gradient_subset₀ u))

private lemma integrableOn_mul_of_hasCompactSupport₀ {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {s : Set E}
    {f g : E → ℝ} (hf : IntegrableOn f s μ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    IntegrableOn (fun x ↦ f x * g x) s μ := by
  obtain ⟨M, hM⟩ := hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine (hf.norm.const_mul (max M 0)).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  have hbd : |g x| ≤ max M 0 := by
    by_cases hx : x ∈ tsupport g
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma energyFormH1_testFunction_eq_of_weak_sol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (f₀ : Lp ℝ 2 μ) (ψ : WeightedH1 μ)
    (hψ_sol : ∀ θ : WeightedH1 μ,
      ∫ x, ⟪WeightedH1.gradL ψ x, WeightedH1.gradL θ x⟫_ℝ ∂μ =
        ∫ x, f₀ x * WeightedH1.valL θ x ∂μ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (ψ_Ω : TauCeti.W1p volume Omega 2)
    (hψΩ_grad : (TauCeti.W1p.gradient ψ_Ω :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Omega : Set _)]
      WeightedH1.gradL ψ)
    (f₀_Ω : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hf₀Ω_ae : (f₀_Ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] f₀)
    (χ : 𝓓(Omega, ℝ)) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (gradient φ)
      (fun _ ↦ (0 : ℝ)) ψ_Ω (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) x := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.exp (φ x) * χ x
  have hg_cd : ContDiff ℝ 1 g :=
    (Real.contDiff_exp.comp hφ).mul (χ.contDiff.of_le (by simp))
  have hg_supp : HasCompactSupport g := χ.hasCompactSupport.mul_left
  have hgrad_g (x : EuclideanSpace ℝ (Fin n)) :
      gradient g x =
        Real.exp (φ x) •
          (gradient (χ : EuclideanSpace ℝ (Fin n) → ℝ) x + χ x • gradient φ x) := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y ↦ Real.exp (φ y)) (Real.exp (φ x) • fderiv ℝ φ x) x :=
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_exp (φ x))
        (hφ.differentiable one_ne_zero x).hasFDerivAt
    have h2 := (χ.contDiff.differentiable (by simp) x).hasGradientAt.hasFDerivAt
    refine (h1.mul h2).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, inner_gradient_left]
    ring
  obtain ⟨θ_g, hθ_val, hθ_grad⟩ :=
    WeightedH1.ofContDiffCompactSupport hφ.continuous hμ hg_cd hg_supp
  have hsol_g := hψ_sol θ_g
  have hva : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ μ :=
    volume_absolutelyContinuous_withDensity_exp_neg hφ.continuous hμ
  have hv_χ := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) χ
  have hg_χ :
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Omega : Set _)]
        gradient (χ : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 χ
  have hlhs_eq : ∫ x, ⟪WeightedH1.gradL ψ x, WeightedH1.gradL θ_g x⟫_ℝ ∂μ =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (gradient φ)
        (fun _ ↦ (0 : ℝ)) ψ_Ω (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) := by
    rw [integral_withDensity_exp_neg hφ.continuous hμ, TauCeti.PDE.energyFormH1_def,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hva.ae_eq hθ_grad, ae_imp_of_ae_restrict hψΩ_grad,
      ae_imp_of_ae_restrict hv_χ, ae_imp_of_ae_restrict hg_χ] with x hx_θ hx_ψ hx_vχ hx_gχ
    simp only [smul_eq_mul]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxΩ, hx_θ, hgrad_g x,
        TauCeti.PDE.jetField_apply ψ_Ω x,
        TauCeti.PDE.jetField_apply (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) x,
        TauCeti.PDE.energyIntegrand_apply]
      dsimp only
      rw [hx_ψ hxΩ, hx_vχ hxΩ, hx_gχ hxΩ,
        TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec, TauCeti.PDE.driftForm_apply,
        TauCeti.PDE.massForm_apply, real_inner_smul_right, inner_add_right,
        real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm]
      have hexp1 : Real.exp (-φ x) * Real.exp (φ x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← mul_assoc, hexp1, one_mul, real_inner_comm (gradient φ x)]
      ring
    · have hg0 : gradient g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hxΩ (χ.tsupport_subset (tsupport_mul_subset_right (tsupport_gradient_subset₀ g h)))
      rw [Set.indicator_of_notMem hxΩ]
      exact mul_eq_zero_of_right _
        ((congr_arg _ ((hx_θ : _ = gradient g x).trans hg0)).trans (inner_zero_right _))
  have hrhs_eq : ∫ x, f₀ x * WeightedH1.valL θ_g x ∂μ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x *
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ) x := by
    rw [integral_withDensity_exp_neg hφ.continuous hμ,
      ← integral_indicator Omega.isOpen.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [hva.ae_eq hθ_val, ae_imp_of_ae_restrict hf₀Ω_ae,
      ae_imp_of_ae_restrict hv_χ] with x hx_θ hx_f hx_vχ
    simp only [smul_eq_mul]
    by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxΩ, hx_θ, ← hx_f hxΩ, hx_vχ hxΩ]
      dsimp only [g]
      have hexp1 : Real.exp (-φ x) * Real.exp (φ x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-φ x) * (f₀_Ω x * (Real.exp (φ x) * χ x))
          = (Real.exp (-φ x) * Real.exp (φ x)) * (f₀_Ω x * χ x) := by ring
        _ = f₀_Ω x * χ x := by rw [hexp1, one_mul]
    · have hg0 : g x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦
          hxΩ (χ.tsupport_subset (tsupport_mul_subset_right h))
      rw [Set.indicator_of_notMem hxΩ]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ((hx_θ : _ = g x).trans hg0))
  exact hlhs_eq.symm.trans (hsol_g.trans hrhs_eq)

/-- **Interior $W^{2,2}$ elliptic regularity for weak drift-Laplacian solutions**: if
$\psi \in H^1(\mu)$ satisfies $\int \langle \nabla\psi, \nabla\theta \rangle\,d\mu =
\int f_0\theta\,d\mu$ for all $\theta \in H^1(\mu)$ under $d\mu = e^{-\phi}\,dx$ with
$\phi \in C^2(\mathbb{R}^n)$, then on every open ball $V = B(0, r)$ ($r > 0$), $\psi|_V$ lifts to
$\Psi_V \in W^{2,2}(V)$ with trace of its weak Hessian equal a.e. on $V$ to
$\langle \nabla\phi, \nabla\psi \rangle - f_0$. -/
theorem WeightedH1.exists_interior_w22_drift_laplacian {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))))
    (f₀ : Lp ℝ 2 μ) (ψ : WeightedH1 μ)
    (hψ_sol : ∀ θ : WeightedH1 μ,
      ∫ x, ⟪WeightedH1.gradL ψ x, WeightedH1.gradL θ x⟫_ℝ ∂μ =
        ∫ x, f₀ x * WeightedH1.valL θ x ∂μ)
    {r : ℝ} (hr : 0 < r) :
    let V : Opens (EuclideanSpace ℝ (Fin n)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, Metric.isOpen_ball⟩
    ∃ Ψ_V : TauCeti.Wkp volume V 2 2,
      (TauCeti.Wkp.value 2 Ψ_V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)]
        WeightedH1.valL ψ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)]
        WeightedH1.gradL ψ ∧
      IntegrableOn (fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x) (V : Set _) volume ∧
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (TauCeti.Wkp.iteratedGradient 1 Ψ_V x)) =ᵐ[volume.restrict (V : Set _)]
        fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x := by
  intro V
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) :=
    ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r + 1), Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hV_cl_sub : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Omega : Set _) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hV_comp : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨ψ_Ω, hψΩ_val, hψΩ_grad⟩ :=
    WeightedH1.exists_w1p_restrict (Omega := Omega) hφ.continuous hμ Metric.isBounded_ball ψ
  obtain ⟨x_max, _, hx_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩ hφ.continuous.continuousOn
  let C_Ω : ℝ≥0∞ := ENNReal.ofReal (Real.exp (φ x_max))
  have hle_Ω : volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))) ≤ C_Ω • μ := by
    rw [Measure.le_iff]
    intro s hs
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (Real.exp (-φ x))) :=
      (Real.continuous_exp.comp hφ.continuous.neg).measurable.ennreal_ofReal
    calc volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))) s
        = ∫⁻ _ in s ∩ (Omega : Set _), 1 ∂volume := by
            rw [Measure.restrict_apply hs, setLIntegral_one]
      _ ≤ ∫⁻ x in s ∩ (Omega : Set _), C_Ω * ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          setLIntegral_mono' (hs.inter Omega.isOpen.measurableSet) fun x hx ↦ by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            exact ENNReal.ofReal_le_ofReal
              (Real.one_le_exp (sub_nonneg.mpr (hx_max (Metric.ball_subset_closedBall hx.2))))
      _ = C_Ω * ∫⁻ x in s ∩ (Omega : Set _), ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          lintegral_const_mul _ hmeas
      _ ≤ C_Ω * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-φ x)) ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set Set.inter_subset_left) zero_le
      _ = (C_Ω • μ) s := by rw [smul_apply, smul_eq_mul, hμ, withDensity_apply _ hs]
  let f₀_Ω : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.ofReal_ne_top hle_Ω f₀
  have hf₀Ω_ae : (f₀_Ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] f₀ :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle_Ω f₀
  have hgradφ_cont : Continuous (gradient φ) := (contDiff_gradient_of_succ₀ hφ).continuous
  have hcoeff_Ω : MemLp
      (fun x ↦ TauCeti.PDE.energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) (gradient φ x) 0)
      ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.PDE.energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) (gradient φ x) 0) :=
      continuous_const.energyIntegrand hgradφ_cont continuous_const
    obtain ⟨M_c, hMc⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1)).exists_bound_of_continuousOn
        hcont.continuousOn
    refine memLp_top_of_bound hcont.aestronglyMeasurable M_c ?_
    rw [ae_restrict_iff' Omega.isOpen.measurableSet]
    exact ae_of_all _ fun x hx ↦ hMc x (Metric.ball_subset_closedBall hx)
  have hpde_test (χ : 𝓓(Omega, ℝ)) :=
    energyFormH1_testFunction_eq_of_weak_sol (hφ.of_le one_le_two) hμ f₀ ψ hψ_sol ψ_Ω hψΩ_grad
      f₀_Ω hf₀Ω_ae χ
  have hpde_all (v : TauCeti.W1p0 volume Omega 2) :
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (gradient φ)
        (fun _ ↦ (0 : ℝ)) ψ_Ω (v : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x *
          TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) x := by
    let lhsCLM : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
      TauCeti.PDE.energyFormH1L hcoeff_Ω ψ_Ω
    let rhsCLM : TauCeti.W1p volume Omega 2 →L[ℝ] ℝ :=
      (innerSL ℝ f₀_Ω).comp TauCeti.W1p.valueL
    have hrhs_val (w : TauCeti.W1p volume Omega 2) :
        rhsCLM w = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          f₀_Ω x * TauCeti.W1p.value w x := by
      simp only [rhsCLM, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        TauCeti.W1p.valueL_apply, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [RCLike.inner_apply, RCLike.conj_to_real]; ring)
    have hclosed : IsClosed {w : TauCeti.W1p volume Omega 2 | lhsCLM w = rhsCLM w} :=
      isClosed_eq lhsCLM.continuous rhsCLM.continuous
    have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun χ ↦ by
      simp only [Set.mem_ofPred_eq, lhsCLM, TauCeti.PDE.energyFormH1L_apply, hrhs_val]
      exact hpde_test χ) v.2
    simpa only [Set.mem_ofPred_eq, lhsCLM, TauCeti.PDE.energyFormH1L_apply, hrhs_val] using hmem
  have hA_ell : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
    have h1 : ‖ξ‖ ^ 2 = dotProduct ξ ξ := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [one_mul, h1, Matrix.one_mulVec]
  obtain ⟨Mφ_Ω, hMφ_Ω⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1)).exists_bound_of_continuousOn
      hgradφ_cont.continuousOn
  have hb_Ω : MemLp (gradient φ) ⊤ (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine memLp_top_of_bound hgradφ_cont.aestronglyMeasurable Mφ_Ω ?_
    rw [ae_restrict_iff' Omega.isOpen.measurableSet]
    exact ae_of_all _ fun x hx ↦ hMφ_Ω x (Metric.ball_subset_closedBall hx)
  have hc_Ω : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) ⊤
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_const (0 : ℝ)
  obtain ⟨Ψ_V, hΨ_low⟩ := TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (lam := 1) zero_lt_one hA_ell hb_Ω hc_Ω hpde_all
    hV_comp hV_cl_sub
  let hVO : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hV_cl_sub)
  have hΨ_val :
      (TauCeti.Wkp.value 2 Ψ_V : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)]
        WeightedH1.valL ψ := by
    rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one, hΨ_low]
    exact (TauCeti.W1p.value_restrictL_ae hVO ψ_Ω).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO) hψΩ_val)
  have hΨ_grad :
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)]
        WeightedH1.gradL ψ := by
    rw [hΨ_low]
    exact (TauCeti.W1p.gradient_restrictL_ae hVO ψ_Ω).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO) hψΩ_grad)
  have hf₀V_ae : (f₀_Ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (V : Set _)] f₀ :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO) hf₀Ω_ae
  let gΨ_V : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ - f₀_Ω x
  have hgΨ_int : IntegrableOn gΨ_V (V : Set (EuclideanSpace ℝ (Fin n))) volume := by
    have hg1 : Integrable
        (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (volume.restrict (V : Set _)) := (Lp.memLp _).integrable one_le_two
    have hg1' : Integrable
        (fun x ↦ ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)
        (volume.restrict (V : Set _)) := by
      refine (hg1.norm.const_mul (max Mφ_Ω 0)).mono'
        (hgradφ_cont.aestronglyMeasurable.inner hg1.aestronglyMeasurable) ?_
      rw [ae_restrict_iff' V.isOpen.measurableSet]
      refine ae_of_all _ fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      have hx_cb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r + 1) :=
        Metric.ball_subset_closedBall (SetLike.coe_subset_coe.mpr hVO hx)
      calc |⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ|
          ≤ ‖gradient φ x‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ max Mφ_Ω 0 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x‖ :=
            mul_le_mul_of_nonneg_right ((hMφ_Ω x hx_cb).trans (le_max_left _ _)) (norm_nonneg _)
    have hf1 : IntegrableOn (f₀_Ω : EuclideanSpace ℝ (Fin n) → ℝ) (V : Set _) volume :=
      IntegrableOn.mono_set ((Lp.memLp f₀_Ω).integrable one_le_two)
        (SetLike.coe_subset_coe.mpr hVO)
    exact hg1'.sub hf1
  have hΨ_tr :
      (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (TauCeti.Wkp.iteratedGradient 1 Ψ_V x)) =ᵐ[volume.restrict (V : Set _)] gΨ_V := by
    rw [← TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff Ψ_V hgΨ_int.locallyIntegrableOn]
    intro θ
    have hlap_ibp := (TauCeti.W1p.hasWeakFDerivOn
      (TauCeti.Wkp.lowerOrder 1 Ψ_V)).integral_laplacian_smul_eq_neg_integral_inner θ
    rw [TauCeti.Wkp.value_succ, TauCeti.Wkp.value_one, hlap_ibp]
    let χ_θ : 𝓓(Omega, ℝ) :=
      ⟨(θ : EuclideanSpace ℝ (Fin n) → ℝ), θ.contDiff, θ.hasCompactSupport,
        θ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hVO)⟩
    have hpde_θ := hpde_test χ_θ
    have hv_χ := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega) (p := 2) χ_θ
    have hg_χ :
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ_θ) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (Omega : Set _)]
          gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 χ_θ
    have hpde_V :
        ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          (⟪gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x,
              TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ +
            ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ * θ x) =
          ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x * θ x := by
      have hl1 :
          TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (gradient φ)
            (fun _ ↦ (0 : ℝ)) ψ_Ω (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ_θ) =
            ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
              (⟪gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x,
                  TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ +
                ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ * θ x) := by
        rw [TauCeti.PDE.energyFormH1_def, ← integral_indicator Omega.isOpen.measurableSet,
          ← integral_indicator V.isOpen.measurableSet]
        refine integral_congr_ae ?_
        have hgrad_rel :
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume.restrict (V : Set _)]
              TauCeti.W1p.gradient ψ_Ω := by
          rw [hΨ_low]; exact TauCeti.W1p.gradient_restrictL_ae hVO ψ_Ω
        filter_upwards [ae_imp_of_ae_restrict hv_χ, ae_imp_of_ae_restrict hg_χ,
          ae_imp_of_ae_restrict hgrad_rel] with x hvx hgx hgrx
        by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin n)))
        · have hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
            SetLike.coe_subset_coe.mpr hVO hxV
          have hχθ_x : χ_θ x = θ x := rfl
          rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxV,
            TauCeti.PDE.jetField_apply ψ_Ω x,
            TauCeti.PDE.jetField_apply (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ_θ) x,
            TauCeti.PDE.energyIntegrand_apply]
          dsimp only
          rw [hvx hxΩ, hgx hxΩ, hgrx hxV, hχθ_x,
            TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec, TauCeti.PDE.driftForm_apply,
            TauCeti.PDE.massForm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          ring
        · rw [Set.indicator_of_notMem hxV]
          by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
          · have hθ0 : θ x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hxV (θ.tsupport_subset h)
            have hgθ0 : gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦
                hxV (θ.tsupport_subset (tsupport_gradient_subset₀ _ h))
            have hχθ_x : χ_θ x = θ x := rfl
            rw [Set.indicator_of_mem hxΩ,
              TauCeti.PDE.jetField_apply ψ_Ω x,
              TauCeti.PDE.jetField_apply (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ_θ) x,
              TauCeti.PDE.energyIntegrand_apply]
            dsimp only
            rw [hvx hxΩ, hgx hxΩ, hχθ_x,
              TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec,
              TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
            have ht1 :
                (gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp ⬝ᵥ
                  (TauCeti.W1p.gradient ψ_Ω x).ofLp = 0 := by
              rw [hgθ0, WithLp.ofLp_zero, zero_dotProduct]
            have ht2 : ⟪gradient φ x, TauCeti.W1p.gradient ψ_Ω x⟫_ℝ * θ x = 0 :=
              mul_eq_zero_of_right _ hθ0
            have ht3 : 0 * TauCeti.W1p.value ψ_Ω x * θ x = 0 := by ring
            refine (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ht1 ht2) ht3).trans ?_
            ring
          · rw [Set.indicator_of_notMem hxΩ]
      have hr1 :
          (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 χ_θ) x) =
            ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), f₀_Ω x * θ x := by
        rw [← integral_indicator Omega.isOpen.measurableSet,
          ← integral_indicator V.isOpen.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [ae_imp_of_ae_restrict hv_χ] with x hvx
        by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin n)))
        · have hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
            SetLike.coe_subset_coe.mpr hVO hxV
          rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxV, hvx hxΩ]; rfl
        · rw [Set.indicator_of_notMem hxV]
          by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
          · have hθ0 : θ x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hxV (θ.tsupport_subset h)
            rw [Set.indicator_of_mem hxΩ, hvx hxΩ]
            exact mul_eq_zero_of_right _ hθ0
          · rw [Set.indicator_of_notMem hxΩ]
      exact hl1.symm.trans (hpde_θ.trans hr1)
    have hi_gθ : IntegrableOn
        (fun x ↦ ⟪gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)
        (V : Set _) volume := by
      have hg1 : Integrable
          (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (volume.restrict (V : Set _)) := (Lp.memLp _).integrable one_le_two
      have hgradθ_cont : Continuous (gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
        (contDiff_gradient_of_succ₀ (k := 0) (θ.contDiff.of_le (by simp))).continuous
      obtain ⟨Mθ, hMθ⟩ :=
        (hasCompactSupport_gradient_of₀ θ.hasCompactSupport).isCompact.exists_bound_of_continuousOn
          hgradθ_cont.continuousOn
      refine (hg1.norm.const_mul (max Mθ 0)).mono'
        (hgradθ_cont.aestronglyMeasurable.inner hg1.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hgx : ‖gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ max Mθ 0 := by
        by_cases hx : x ∈ tsupport (gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ))
        · exact (hMθ x hx).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
          exact le_max_right _ _
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgx (norm_nonneg _))
    have hi_dθ : IntegrableOn
        (fun x ↦ ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ * θ x)
        (V : Set _) volume := by
      have hg1 : IntegrableOn
          (fun x ↦ ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ)
          (V : Set _) volume := by
        have hg0 : Integrable
            (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            (volume.restrict (V : Set _)) := (Lp.memLp _).integrable one_le_two
        refine (hg0.norm.const_mul (max Mφ_Ω 0)).mono'
          (hgradφ_cont.aestronglyMeasurable.inner hg0.aestronglyMeasurable) ?_
        rw [ae_restrict_iff' V.isOpen.measurableSet]
        exact ae_of_all _ fun x hx ↦ (Real.norm_eq_abs _).trans_le
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((hMφ_Ω x (Metric.ball_subset_closedBall (SetLike.coe_subset_coe.mpr hVO hx))).trans
              (le_max_left _ _)) (norm_nonneg _)))
      exact integrableOn_mul_of_hasCompactSupport₀ hg1 θ.continuous θ.hasCompactSupport
    have hi_fθ : IntegrableOn (fun x ↦ f₀_Ω x * θ x) (V : Set _) volume :=
      IntegrableOn.mono_set (integrableOn_mul_of_hasCompactSupport₀
        ((Lp.memLp f₀_Ω).integrable one_le_two) θ.continuous θ.hasCompactSupport)
        (SetLike.coe_subset_coe.mpr hVO)
    rw [integral_add hi_gθ hi_dθ] at hpde_V
    have hset_g : (∫ x, ⟪gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x,
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ) =
        ∫ x in (V : Set _), ⟪gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x,
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ := by
      rw [← integral_indicator V.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxV]
      · have hgθ0 : gradient (θ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hxV (θ.tsupport_subset (tsupport_gradient_subset₀ _ h))
        rw [Set.indicator_of_notMem hxV]
        exact (congr_arg
          (⟪·, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ) hgθ0).trans
          (inner_zero_left _)
    have hset_rhs : (∫ x, (θ : EuclideanSpace ℝ (Fin n) → ℝ) x • gΨ_V x) =
        (∫ x in (V : Set _),
          ⟪gradient φ x, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 Ψ_V) x⟫_ℝ * θ x) -
          ∫ x in (V : Set _), f₀_Ω x * θ x := by
      rw [← integral_sub hi_dθ hi_fθ, ← integral_indicator V.isOpen.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin n)))
      · rw [Set.indicator_of_mem hxV]; dsimp only [gΨ_V]; simp only [smul_eq_mul]; ring
      · have hθ0 : (θ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hxV (θ.tsupport_subset h)
        rw [Set.indicator_of_notMem hxV]
        exact (congr_arg (· • gΨ_V x) hθ0).trans (zero_smul ℝ _)
    rw [hset_g, hset_rhs]
    exact neg_eq_sub_of_add_eq hpde_V
  have hgΨ_ae : gΨ_V =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ⟪gradient φ x, WeightedH1.gradL ψ x⟫_ℝ - f₀ x := by
    filter_upwards [hΨ_grad, hf₀V_ae] with x hg hf
    dsimp only [gΨ_V]
    rw [hg, hf]
  exact ⟨Ψ_V, hΨ_val, hΨ_grad, hgΨ_int.congr hgΨ_ae, hΨ_tr.trans hgΨ_ae⟩

end Papers.arxiv_2405_01441
