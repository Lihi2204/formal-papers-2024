module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.BregmanTransport
public import Papers.arxiv_2406_08938.ConvergenceRates
public import Papers.arxiv_2406_08938.WassersteinCalculus
public import Papers.arxiv_2406_08938.WassersteinDistGrad
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef

/-!
# Kalman–Wasserstein Bregman Divergence, Operator Mirror Schemes, and OT Maps

Formalization of `appendix/mirror_descent.tex:289–332` (`\label{section:functionals_not_pc}`,
`\label{eq:scheme_operators}`):

* **Linear operator mirror descent** (`operatorMirror_step_iff`, `eq:scheme_operators`):
  first-order equivalence `T_{k+1} = id - τ P_μ⁻¹ gF` for self-adjoint invertible linear
  preconditioners `P_μ : L²(μ) →L[ℝ] L²(μ)`.
* **Covariance positive definiteness**: `posDef_covMatrix_of_absolutelyContinuous` and
  `posDef_kalmanCovInv_of_absolutelyContinuous` via `TauCeti.covMatrix` and
  `Measure.addHaar_submodule`.
* **Kalman–Wasserstein Bregman divergence**: `gateauxBregmanDiv_kalmanWasserstein` and its
  squared-root coupling expansion `gateauxBregmanDiv_kalmanWasserstein_eq_half_norm_sq_sqrt`
  (`(1 / 2) ∫ ‖C^{1/2}(x - y)‖^2 dγ`).
* **Kalman–Wasserstein OT equivalence and Brenier maps**: equivalence to the bilinear cost
  `-∫ ⟪x, C y⟫ dγ` (`kalman_bregman_ot_eq_neg_inner`), unique Brenier OT maps for fixed SPD `C`
  (`exists_unique_bregmanOptimalCoupling_kalmanWasserstein`) and for `C = (Cov(μ))⁻¹`
  (`exists_unique_bregmanOptimalCoupling_kalmanCovInv`), and `SatisfiesBregmanTriangle` for fixed
  SPD `C` (`satisfiesBregmanTriangle_kalmanWasserstein_const`).

## Formalization notes

* `appendix/mirror_descent.tex:303`: the claim that state-dependent `C(μ) = (Cov(μ))⁻¹`
  satisfies `assumption:min` (`SatisfiesBregmanTriangle`) fails when `C(ρ)` exceeds `C(μ)`; see
  `Errata.kalman_wasserstein_bregman_triangle_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section OperatorMirrorScheme

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma quad_operator_expansion {μ : WassersteinSpace 2 E}
    (P : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hP_symm : ∀ T S, ⟪P T, S⟫_ℝ = ⟪T, P S⟫_ℝ)
    (S v : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    (1 / 2 : ℝ) * ⟪S + t • v, P (S + t • v)⟫_ℝ =
      (1 / 2 : ℝ) * ⟪S, P S⟫_ℝ + t * ⟪P S, v⟫_ℝ +
        t ^ 2 * ((1 / 2 : ℝ) * ⟪v, P v⟫_ℝ) := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    ← hP_symm S v, real_inner_comm v (P S)]
  ring

/-- **Linear operator mirror descent update** (`eq:scheme_operators`,
`appendix/mirror_descent.tex:291–294`): for a self-adjoint positive-semidefinite continuous linear
operator `P : L²(μ) →L[ℝ] L²(μ)` with inverse `P_inv` and `φ_μ(T) = (1 / 2) ⟪T, P T⟫`,
`T_next` minimizes `D_{φ_μ}(T, id) + τ ⟪gF, T - id⟫` iff `P T_next = P (idLp μ) - τ • gF`,
equivalently `T_next = idLp μ - τ • P_inv gF`. -/
theorem operatorMirror_step_iff {μ : WassersteinSpace 2 E}
    (P P_inv : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) →L[ℝ]
      Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hP_symm : ∀ T S, ⟪P T, S⟫_ℝ = ⟪T, P S⟫_ℝ)
    (hP_nonneg : ∀ T, 0 ≤ ⟪T, P T⟫_ℝ)
    (hP_inv : ∀ T, P_inv (P T) = T)
    (hinv_P : ∀ T, P (P_inv T) = T)
    (gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (T_next : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    IsMinOn (fun T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) ↦
        gateauxBregmanDiv (fun Q ↦ (1 / 2 : ℝ) * ⟪Q, P Q⟫_ℝ) T (idLp μ) +
          τ * ⟪gF, T - idLp μ⟫_ℝ) Set.univ T_next ↔
      T_next = idLp μ - τ • P_inv gF := by
  let φ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ :=
    fun Q ↦ (1 / 2 : ℝ) * ⟪Q, P Q⟫_ℝ
  have hgd : ∀ S, HasGateauxDerivAt φ (innerSL ℝ (P S)) S := fun S v ↦ by
    change HasDerivAt (fun t : ℝ ↦ φ (S + t • v)) ((innerSL ℝ (P S)) v) 0
    rw [show (fun t : ℝ ↦ φ (S + t • v)) =
          fun t : ℝ ↦ φ S + t * ⟪P S, v⟫_ℝ + t ^ 2 * φ v from
        funext (quad_operator_expansion P hP_symm S v), innerSL_apply_apply]
    have hd := (((hasDerivAt_id (0 : ℝ)).mul_const ⟪P S, v⟫_ℝ).const_add (φ S)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (φ v))
    exact hd.congr_deriv (by simp)
  have hφ_diff : ∀ S, GateauxDifferentiableAt ℝ φ S :=
    fun S ↦ (hgd S).gateauxDifferentiableAt
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).2 fun T S ↦ ?_
    have hq := quad_operator_expansion P hP_symm S (T - S) 1
    rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul] at hq
    rw [gateauxBregmanDiv_def, gateauxGrad_eq_of_hasGateauxDerivAt (hgd S)]
    dsimp only [φ] at hq ⊢
    linarith [hP_nonneg (T - S)]
  have hgrad : ∀ S, gateauxGrad φ S = P S :=
    fun S ↦ gateauxGrad_eq_of_hasGateauxDerivAt (hgd S)
  rw [md_first_order_iff hφ_conv hφ_diff gF τ T_next, hgrad T_next, hgrad (idLp μ)]
  constructor
  · intro h
    calc T_next = P_inv (P T_next) := (hP_inv T_next).symm
      _ = P_inv (P (idLp μ) - τ • gF) := by rw [h]
      _ = idLp μ - τ • P_inv gF := by rw [map_sub, map_smul, hP_inv]
  · intro h
    rw [h, map_sub, map_smul, hinv_P]

end OperatorMirrorScheme

section CovariancePosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An absolutely continuous probability measure `μ ≪ volume` with finite second moment on
`EuclideanSpace ℝ ι` has a strictly positive definite covariance matrix `TauCeti.covMatrix μ`. -/
theorem posDef_covMatrix_of_absolutelyContinuous (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (hμ : μ ≪ volume) (hm : MemLp id 2 μ) :
    (TauCeti.covMatrix μ).PosDef := by
  classical
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨TauCeti.isHermitian_covMatrix μ, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ ι := (WithLp.equiv 2 (ι → ℝ)).symm x
  have hv_ne : v ≠ 0 := fun h ↦ hx (by
    change v.ofLp = 0
    rw [h]; rfl)
  have hdot :
      star x ⬝ᵥ (TauCeti.covMatrix μ *ᵥ x) = ⟪v, (TauCeti.covMatrix μ).toEuclideanLin v⟫_ℝ := by
    simp only [star_trivial, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, dotProduct, mul_comm]
    rfl
  rw [hdot, ← TauCeti.covarianceBilin_eq_covMatrix μ hm v v,
    ProbabilityTheory.covarianceBilin_self hm v]
  have hvar_nn : 0 ≤ Var[fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ; μ] := variance_nonneg _ μ
  rcases eq_or_lt_of_le hvar_nn with hzero | hpos
  · exfalso
    have hv_mem : MemLp (fun u : EuclideanSpace ℝ ι ↦ ⟪v, u⟫_ℝ) 2 μ :=
      (innerSL ℝ v).comp_memLp' hm
    have hae := ae_eq_integral_of_variance_eq_zero hv_mem hzero.symm
    set c : ℝ := ∫ u : EuclideanSpace ℝ ι, ⟪v, u⟫_ℝ ∂μ
    let u₀ : EuclideanSpace ℝ ι := (c / ‖v‖ ^ 2) • v
    have hu₀ : ⟪v, u₀⟫_ℝ = c := by
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv2]
    let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
      LinearMap.ker (innerSL ℝ v : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ)
    have hK_ne : K ≠ ⊤ := by
      intro htop
      have hv_memK : v ∈ K := htop ▸ Submodule.mem_top
      have hv0 : ⟪v, v⟫_ℝ = 0 := hv_memK
      exact hv_ne (inner_self_eq_zero.1 hv0)
    have hvolK : (volume : Measure (EuclideanSpace ℝ ι)) (K : Set (EuclideanSpace ℝ ι)) = 0 :=
      Measure.addHaar_submodule volume K hK_ne
    have hsub_eq : {u : EuclideanSpace ℝ ι | ⟪v, u⟫_ℝ = c} =
        (fun u ↦ u + (-u₀)) ⁻¹' (K : Set (EuclideanSpace ℝ ι)) := by
      ext u
      simp only [mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, mem_ofPred_eq, ← sub_eq_add_neg, inner_sub_right, hu₀, sub_eq_zero]
    have hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ ι)) :=
      ((isClosed_singleton (x := (0 : ℝ))).preimage
        (continuous_const.inner continuous_id)).measurableSet
    have hmeas_tr : Measurable (fun u : EuclideanSpace ℝ ι ↦ u + (-u₀)) :=
      (continuous_id.add continuous_const).measurable
    have hvolH : (volume : Measure (EuclideanSpace ℝ ι))
        {u : EuclideanSpace ℝ ι | ⟪v, u⟫_ℝ = c} = 0 := by
      rw [hsub_eq, ← Measure.map_apply hmeas_tr hK_meas]
      simpa only [MeasureTheory.map_add_right_eq_self volume (-u₀)] using hvolK
    have hμH : μ {u : EuclideanSpace ℝ ι | ⟪v, u⟫_ℝ = c} = 0 := hμ hvolH
    have hμHc : μ ({u : EuclideanSpace ℝ ι | ⟪v, u⟫_ℝ = c}ᶜ) = 0 := ae_iff.1 hae
    have huniv : μ Set.univ ≤ μ {u | ⟪v, u⟫_ℝ = c} + μ ({u | ⟪v, u⟫_ℝ = c}ᶜ) := by
      calc μ Set.univ = μ ({u | ⟪v, u⟫_ℝ = c} ∪ {u | ⟪v, u⟫_ℝ = c}ᶜ) := by rw [union_compl_self]
        _ ≤ μ {u | ⟪v, u⟫_ℝ = c} + μ ({u | ⟪v, u⟫_ℝ = c}ᶜ) := measure_union_le _ _
    rw [measure_univ, hμH, hμHc, add_zero] at huniv
    exact one_ne_zero (le_antisymm huniv zero_le_one)
  · exact hpos

/-- Inverse covariance matrix `C(μ) = (Cov(μ))⁻¹` of a probability measure `μ ∈ P₂(ℝ^ι)`
(`appendix/mirror_descent.tex:303`). -/
@[expose] def kalmanCovInv (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  (TauCeti.covMatrix ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι)))⁻¹

/-- Definitional formula for `kalmanCovInv`. -/
theorem kalmanCovInv_def (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    kalmanCovInv μ = (TauCeti.covMatrix ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)))⁻¹ := rfl

/-- `kalmanCovInv μ` is Hermitian for every `μ ∈ P₂(ℝ^ι)`. -/
theorem isHermitian_kalmanCovInv (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    (kalmanCovInv μ).IsHermitian :=
  (TauCeti.isHermitian_covMatrix _).inv

/-- `kalmanCovInv μ` is positive semidefinite for every `μ ∈ P₂(ℝ^ι)`. -/
theorem posSemidef_kalmanCovInv (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    (kalmanCovInv μ).PosSemidef :=
  (TauCeti.posSemidef_covMatrix _ μ.hasFiniteMoment.memLp_id).inv

/-- When `μ ≪ volume`, `kalmanCovInv μ` is strictly positive definite. -/
theorem posDef_kalmanCovInv_of_absolutelyContinuous
    {μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hμ : ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)) ≪ volume) :
    (kalmanCovInv μ).PosDef :=
  (posDef_covMatrix_of_absolutelyContinuous _ hμ μ.hasFiniteMoment.memLp_id).inv

end CovariancePosDef

section KalmanWassersteinBregman

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kalman–Wasserstein Bregman potential on `L²(μ; ℝ^ι)` associated with matrix `C`:
`φ_μ^C(T) = (1 / 2) * ∫ ⟪T x, C (T x)⟫ dμ(x)` (`appendix/mirror_descent.tex:303–310`). -/
@[expose] def kalmanEnergy (C : Matrix ι ι ℝ) (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (T : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ⟪T x, C.toEuclideanLin (T x)⟫_ℝ
    ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))

/-- Definitional formula for `kalmanEnergy`. -/
theorem kalmanEnergy_def (C : Matrix ι ι ℝ) (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (T : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    kalmanEnergy C μ T = (1 / 2 : ℝ) * ∫ x, ⟪T x, C.toEuclideanLin (T x)⟫_ℝ
      ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := rfl

/-- Target quadratic potential on `WassersteinSpace 2 (EuclideanSpace ℝ ι)`:
`φ^C(η) = (1 / 2) * ∫ ⟪x, C x⟫ dη(x)`. -/
@[expose] def kalmanQuadFunctional (C : Matrix ι ι ℝ)
    (η : WassersteinSpace 2 (EuclideanSpace ℝ ι)) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ⟪x, C.toEuclideanLin x⟫_ℝ
    ∂((η : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))

/-- Definitional formula for `kalmanQuadFunctional`. -/
theorem kalmanQuadFunctional_def (C : Matrix ι ι ℝ)
    (η : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    kalmanQuadFunctional C η = (1 / 2 : ℝ) * ∫ x, ⟪x, C.toEuclideanLin x⟫_ℝ
      ∂((η : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := rfl

/-- `kalmanEnergy C μ` equals `pullbackReal (kalmanQuadFunctional C) μ`. -/
theorem kalmanEnergy_eq_pullbackReal (C : Matrix ι ι ℝ)
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    kalmanEnergy C μ = pullbackReal (kalmanQuadFunctional C) μ := by
  ext T
  rw [kalmanEnergy_def, pullbackReal_apply, kalmanQuadFunctional_def, coe_pushforwardMeasure]
  have hm : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ ⟪x, C.toEuclideanLin x⟫_ℝ)
      (((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)).map T) :=
    (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).aestronglyMeasurable
  rw [integral_map (Lp.aestronglyMeasurable T).aemeasurable hm]

private lemma toEuclideanCLM_apply_eq (C : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C) x = C.toEuclideanLin x := rfl

/-- Composition of `C.toEuclideanLin` with `S ∈ L²(μ)` remains in `L²(μ)`. -/
theorem memLp_toEuclideanLin (C : Matrix ι ι ℝ) (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (S : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    MemLp (fun x ↦ C.toEuclideanLin (S x)) 2
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' (Lp.memLp S)

private lemma integrable_inner_toEuclideanLin_lp {μm : Measure (EuclideanSpace ℝ ι)}
    (C : Matrix ι ι ℝ) (T S : Lp (EuclideanSpace ℝ ι) 2 μm) :
    Integrable (fun x ↦ ⟪T x, C.toEuclideanLin (S x)⟫_ℝ) μm := by
  have h1 := Lp.memLp T
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' (Lp.memLp S)
  refine (((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).1 h1).add
    ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2)).mono'
      (h1.aestronglyMeasurable.inner h2.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply, Function.comp_apply, Real.norm_eq_abs, toEuclideanCLM_apply_eq]
  nlinarith [abs_real_inner_le_norm (T x) (C.toEuclideanLin (S x)),
    sq_nonneg (‖T x‖ - ‖C.toEuclideanLin (S x)‖)]

private lemma kalmanEnergy_quad_expansion {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (S v : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) (t : ℝ) :
    kalmanEnergy C μ (S + t • v) =
      kalmanEnergy C μ S + t * ⟪(memLp_toEuclideanLin C μ S).toLp _, v⟫_ℝ +
        t ^ 2 * kalmanEnergy C μ v := by
  let E := EuclideanSpace ℝ ι
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  have hsym : ∀ x y : E, ⟪x, C.toEuclideanLin y⟫_ℝ = ⟪C.toEuclideanLin x, y⟫_ℝ := fun x y ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC x y).symm
  have hae : (fun x : E ↦ ⟪(S + t • v : Lp E 2 μm) x, C.toEuclideanLin ((S + t • v) x)⟫_ℝ) =ᵐ[μm]
      fun x : E ↦ ⟪S x, C.toEuclideanLin (S x)⟫_ℝ +
        (2 * t) * ⟪C.toEuclideanLin (S x), v x⟫_ℝ +
        t ^ 2 * ⟪v x, C.toEuclideanLin (v x)⟫_ℝ := by
    filter_upwards [Lp.coeFn_add S (t • v), Lp.coeFn_smul t v] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, map_add, map_smul, inner_add_left,
      inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hsym (S x) (v x),
      real_inner_comm (v x) (C.toEuclideanLin (S x))]
    ring
  have hi1 := integrable_inner_toEuclideanLin_lp C S S
  have hi2 : Integrable (fun x : E ↦ ⟪C.toEuclideanLin (S x), v x⟫_ℝ) μm :=
    (integrable_inner_toEuclideanLin_lp C S v).congr
      (.of_forall fun x ↦ hsym (S x) (v x))
  have hi3 := integrable_inner_toEuclideanLin_lp C v v
  have ha1 := integral_add (hi1.add (hi2.const_mul (2 * t))) (hi3.const_mul (t ^ 2))
  have ha2 := integral_add hi1 (hi2.const_mul (2 * t))
  have hinner_lp :
      ⟪(memLp_toEuclideanLin C μ S).toLp _, v⟫_ℝ = ∫ x, ⟪C.toEuclideanLin (S x), v x⟫_ℝ ∂μm := by
    rw [L2.inner_def]
    exact integral_congr_ae ((memLp_toEuclideanLin C μ S).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx])
  dsimp only [kalmanEnergy]
  rw [integral_congr_ae hae]
  dsimp only [Pi.add_apply] at ha1 ha2
  rw [ha1, ha2, integral_const_mul, integral_const_mul, hinner_lp]
  ring

/-- Gâteaux gradient of `kalmanEnergy C μ` for Hermitian `C`: `x ↦ C x`. -/
theorem hasGateauxDerivAt_kalmanEnergy {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (S : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    HasGateauxDerivAt (kalmanEnergy C μ)
      (innerSL ℝ ((memLp_toEuclideanLin C μ S).toLp _)) S :=
  fun v ↦ by
    change HasDerivAt (fun t : ℝ ↦ kalmanEnergy C μ (S + t • v))
      ((innerSL ℝ ((memLp_toEuclideanLin C μ S).toLp _)) v) 0
    rw [show (fun t : ℝ ↦ kalmanEnergy C μ (S + t • v)) =
          fun t : ℝ ↦ kalmanEnergy C μ S +
            t * ⟪(memLp_toEuclideanLin C μ S).toLp _, v⟫_ℝ +
            t ^ 2 * kalmanEnergy C μ v from
        funext (kalmanEnergy_quad_expansion hC μ S v), innerSL_apply_apply]
    have hd := (((hasDerivAt_id (0 : ℝ)).mul_const
      ⟪(memLp_toEuclideanLin C μ S).toLp _, v⟫_ℝ).const_add (kalmanEnergy C μ S)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (kalmanEnergy C μ v))
    exact hd.congr_deriv (by simp)

/-- **Kalman–Wasserstein Bregman divergence formula** (`appendix/mirror_descent.tex:305–310`):
for Hermitian `C`, `D_{φ_μ^C}(T, S) = (1 / 2) * ∫ ⟪T x - S x, C (T x - S x)⟫ dμ(x)`. -/
theorem gateauxBregmanDiv_kalmanWasserstein {C : Matrix ι ι ℝ} (hC : C.IsHermitian)
    (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (T S : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    gateauxBregmanDiv (kalmanEnergy C μ) T S =
      (1 / 2 : ℝ) * ∫ x, ⟪T x - S x, C.toEuclideanLin (T x - S x)⟫_ℝ
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := by
  let μm := ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
  have hq := kalmanEnergy_quad_expansion hC μ S (T - S) 1
  rw [one_smul, add_sub_cancel, one_mul, one_pow, one_mul] at hq
  rw [gateauxBregmanDiv_def, gateauxGrad_eq_of_hasGateauxDerivAt
    (hasGateauxDerivAt_kalmanEnergy hC μ S), hq]
  have hnorm : kalmanEnergy C μ (T - S) =
      (1 / 2 : ℝ) * ∫ x, ⟪T x - S x, C.toEuclideanLin (T x - S x)⟫_ℝ ∂μm := by
    dsimp only [kalmanEnergy]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub T S] with x hx
    rw [hx, Pi.sub_apply]
  linarith

/-- Specialization of `gateauxBregmanDiv_kalmanWasserstein` to `C = kalmanCovInv μ`. -/
theorem gateauxBregmanDiv_kalmanCovInv (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (T S : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    gateauxBregmanDiv (kalmanEnergy (kalmanCovInv μ) μ) T S =
      (1 / 2 : ℝ) * ∫ x, ⟪T x - S x, (kalmanCovInv μ).toEuclideanLin (T x - S x)⟫_ℝ
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) :=
  gateauxBregmanDiv_kalmanWasserstein (isHermitian_kalmanCovInv μ) μ T S

private lemma inner_toEuclideanLin_eq_norm_sqrt_sq {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, C.toEuclideanLin v⟫_ℝ = ‖(CFC.sqrt C).toEuclideanLin v‖ ^ 2 := by
  have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin C (1 : Matrix ι ι ℝ) v
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self C hC.nonneg,
    show (1 : Matrix ι ι ℝ).toEuclideanLin = LinearMap.id from by ext; simp,
    LinearMap.id_apply, toEuclideanCLM_apply_eq, real_inner_self_eq_norm_sq] at h1
  exact h1.symm

/-- **Quadratic root coupling form of the Kalman–Wasserstein Bregman divergence**
(`appendix/mirror_descent.tex:308–314`): for `C.PosSemidef`,
`D_{φ_μ^C}(T, S) = (1 / 2) ∫ ‖C^{1/2}(T x - S x)‖^2 dμ = (1 / 2) ∫ ‖C^{1/2}(x - y)‖^2 dγ`
with `γ = (T, S)_# μ`. -/
theorem gateauxBregmanDiv_kalmanWasserstein_eq_half_norm_sq_sqrt {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (μ : WassersteinSpace 2 (EuclideanSpace ℝ ι))
    (T S : Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) :
    gateauxBregmanDiv (kalmanEnergy C μ) T S =
      (1 / 2 : ℝ) * ∫ x, ‖(CFC.sqrt C).toEuclideanLin (T x - S x)‖ ^ 2
        ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
    gateauxBregmanDiv (kalmanEnergy C μ) T S =
      (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2
          ∂(((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)).map
            fun x ↦ (T x, S x)) := by
  let E := EuclideanSpace ℝ ι
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  have h1 : gateauxBregmanDiv (kalmanEnergy C μ) T S =
      (1 / 2 : ℝ) * ∫ x, ‖(CFC.sqrt C).toEuclideanLin (T x - S x)‖ ^ 2 ∂μm := by
    rw [gateauxBregmanDiv_kalmanWasserstein hC.isHermitian μ T S]
    congr 1
    exact integral_congr_ae (.of_forall fun x ↦ inner_toEuclideanLin_eq_norm_sqrt_sq hC (T x - S x))
  have hm_pair : AEMeasurable (fun x : E ↦ (T x, S x)) μm :=
    (Lp.aestronglyMeasurable T).aemeasurable.prodMk (Lp.aestronglyMeasurable S).aemeasurable
  have hm_fn : AEStronglyMeasurable
      (fun z : E × E ↦ ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2)
      (μm.map fun x ↦ (T x, S x)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt C)).continuous.comp
      (continuous_fst.sub continuous_snd) |>.norm.pow 2 |>.aestronglyMeasurable
  refine ⟨h1, h1.trans (congrArg ((1 / 2 : ℝ) * ·) (integral_map hm_pair hm_fn).symm)⟩

/-- **OT equivalence for the Kalman–Wasserstein Bregman cost**
(`appendix/mirror_descent.tex:315–319`): for `C.PosSemidef` and `α, β ∈ P₂(ℝ^ι)`,
1. On every coupling `γ ∈ Π(α, β)`, the Bregman cost `(1 / 2) ∫ ‖C^{1/2}(x - y)‖^2 dγ` equals
   `(1 / 2) ∫ ⟪x, C x⟫ dα + (1 / 2) ∫ ⟪y, C y⟫ dβ - ∫ ⟪x, C y⟫ dγ`, and agrees with
   `bregmanOptimalCost (kalmanQuadFunctional C) (fun _ ↦ C.toEuclideanLin) α β`.
2. Minimizing `∫ ‖C^{1/2}(x - y)‖^2 dγ` over `γ ∈ Π(α, β)` is equivalent to minimizing
   `-∫ ⟪x, C y⟫ dγ` over `γ ∈ Π(α, β)`. -/
theorem kalman_bregman_ot_eq_neg_inner {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (α β : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    (∀ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      IsCoupling γ ((α : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι))
        ((β : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) →
      (1 / 2 : ℝ) * ∫ z, ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 ∂γ =
        kalmanQuadFunctional C α + kalmanQuadFunctional C β +
          (-∫ z, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ)) ∧
    bregmanOptimalCost (kalmanQuadFunctional C) (fun _ y ↦ C.toEuclideanLin y) α β =
      sInf {r : ℝ | ∃ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
        IsCoupling γ ((α : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι))
          ((β : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
        r = (1 / 2 : ℝ) * ∫ z, ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 ∂γ} ∧
    bregmanOptimalCost (kalmanQuadFunctional C) (fun _ y ↦ C.toEuclideanLin y) α β =
      kalmanQuadFunctional C α + kalmanQuadFunctional C β +
        sInf {r : ℝ | ∃ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
          IsCoupling γ ((α : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))
            ((β : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
          r = -∫ z, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ} := by
  let E := EuclideanSpace ℝ ι
  let αm := ((α : ProbabilityMeasure E) : Measure E)
  let βm := ((β : ProbabilityMeasure E) : Measure E)
  have hsym : ∀ x y : E, ⟪x, C.toEuclideanLin y⟫_ℝ = ⟪C.toEuclideanLin x, y⟫_ℝ := fun x y ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian x y).symm
  have hcoupling_eq : ∀ {γ : Measure (E × E)}, IsCoupling γ αm βm →
      kalmanQuadFunctional C α - kalmanQuadFunctional C β -
          ∫ z, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ =
        (1 / 2 : ℝ) * ∫ z, ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 ∂γ ∧
      (1 / 2 : ℝ) * ∫ z, ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 ∂γ =
        kalmanQuadFunctional C α + kalmanQuadFunctional C β +
          (-∫ z, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ) := fun {γ} hγ ↦ by
    have hx_mem : MemLp (fun z : E × E ↦ z.1) 2 γ :=
      α.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
    have hy_mem : MemLp (fun z : E × E ↦ z.2) 2 γ :=
      β.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
    have hCx_mem : MemLp (fun z : E × E ↦ C.toEuclideanLin z.1) 2 γ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' hx_mem
    have hCy_mem : MemLp (fun z : E × E ↦ C.toEuclideanLin z.2) 2 γ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' hy_mem
    have hint_cpl : ∀ (f g : E × E → E), MemLp f 2 γ → MemLp g 2 γ →
        Integrable (fun z : E × E ↦ ⟪f z, g z⟫_ℝ) γ := fun f g hf hg ↦ by
      have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
      have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
      refine (hf2.add hg2).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [abs_real_inner_le_norm (f z) (g z), sq_nonneg (‖f z‖ - ‖g z‖)]
    have hixx : Integrable (fun z : E × E ↦ ⟪z.1, C.toEuclideanLin z.1⟫_ℝ) γ :=
      hint_cpl _ _ hx_mem hCx_mem
    have hiyy : Integrable (fun z : E × E ↦ ⟪z.2, C.toEuclideanLin z.2⟫_ℝ) γ :=
      hint_cpl _ _ hy_mem hCy_mem
    have hixy : Integrable (fun z : E × E ↦ ⟪z.1, C.toEuclideanLin z.2⟫_ℝ) γ :=
      hint_cpl _ _ hx_mem hCy_mem
    have hint_α : ∫ z : E × E, ⟪z.1, C.toEuclideanLin z.1⟫_ℝ ∂γ =
        ∫ x, ⟪x, C.toEuclideanLin x⟫_ℝ ∂αm := by
      refine hγ.integral_comp_fst (f := fun x : E ↦ ⟪x, C.toEuclideanLin x⟫_ℝ) ?_
      exact (continuous_id.inner
        (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).aestronglyMeasurable
    have hint_β : ∫ z : E × E, ⟪z.2, C.toEuclideanLin z.2⟫_ℝ ∂γ =
        ∫ y, ⟪y, C.toEuclideanLin y⟫_ℝ ∂βm := by
      refine hγ.integral_comp_snd (f := fun y : E ↦ ⟪y, C.toEuclideanLin y⟫_ℝ) ?_
      exact (continuous_id.inner
        (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).aestronglyMeasurable
    have hpt1 : ∀ z : E × E,
        (1 / 2 : ℝ) * ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 =
          (1 / 2 : ℝ) * ⟪z.1, C.toEuclideanLin z.1⟫_ℝ +
            (1 / 2 : ℝ) * ⟪z.2, C.toEuclideanLin z.2⟫_ℝ -
            ⟪z.1, C.toEuclideanLin z.2⟫_ℝ := fun z ↦ by
      rw [← inner_toEuclideanLin_eq_norm_sqrt_sq hC (z.1 - z.2), map_sub, inner_sub_left,
        inner_sub_right, inner_sub_right, hsym z.1 z.2, real_inner_comm z.2 (C.toEuclideanLin z.1)]
      ring
    have hpt2 : ∀ z : E × E, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ =
        ⟪z.1, C.toEuclideanLin z.2⟫_ℝ - ⟪z.2, C.toEuclideanLin z.2⟫_ℝ := fun z ↦ by
      rw [inner_sub_right, real_inner_comm (C.toEuclideanLin z.2) z.1,
        real_inner_comm (C.toEuclideanLin z.2) z.2]
    have hsum1 := integral_congr_ae (μ := γ) (.of_forall hpt1)
    have ha1 := integral_sub
      ((hixx.const_mul (1 / 2 : ℝ)).add (hiyy.const_mul (1 / 2 : ℝ))) hixy
    have ha2 := integral_add (hixx.const_mul (1 / 2 : ℝ)) (hiyy.const_mul (1 / 2 : ℝ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
    have heq_quad : (1 / 2 : ℝ) * ∫ z : E × E, ‖(CFC.sqrt C).toEuclideanLin (z.1 - z.2)‖ ^ 2 ∂γ =
        kalmanQuadFunctional C α + kalmanQuadFunctional C β +
          (-∫ z : E × E, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ) := by
      rw [← integral_const_mul, hsum1, ha1, ha2, integral_const_mul, integral_const_mul,
        hint_α, hint_β]
      dsimp only [kalmanQuadFunctional]; ring
    have heq_lin : ∫ z : E × E, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ =
        ∫ z : E × E, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ -
          ∫ z : E × E, ⟪z.2, C.toEuclideanLin z.2⟫_ℝ ∂γ := by
      rw [integral_congr_ae (.of_forall hpt2)]
      exact integral_sub hixy hiyy
    refine ⟨?_, heq_quad⟩
    rw [heq_lin, hint_β]
    dsimp only [kalmanQuadFunctional] at heq_quad ⊢
    linarith
  refine ⟨fun γ hγ ↦ (hcoupling_eq hγ).2, ?_, ?_⟩
  · rw [bregmanOptimalCost_def]
    congr 1; ext r; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun γ ↦ and_congr_right fun hγ ↦ by rw [(hcoupling_eq hγ).1]
  · rw [bregmanOptimalCost_def]
    let c : ℝ := kalmanQuadFunctional C α + kalmanQuadFunctional C β
    let S_neg : Set ℝ := {r : ℝ | ∃ γ : Measure (E × E),
      IsCoupling γ αm βm ∧ r = -∫ z, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ}
    have hS_ne : S_neg.Nonempty :=
      ⟨_, αm.prod βm, TauCeti.isCoupling_prod αm βm, rfl⟩
    have hS_bdd : BddBelow S_neg := by
      have hG : MemLp (fun y : E ↦ C.toEuclideanLin y) 2 βm :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' β.hasFiniteMoment.memLp_id
      obtain ⟨B, hB⟩ := bregmanOptimalCost_bddBelow (φ := kalmanQuadFunctional C)
        (G := fun _ y ↦ C.toEuclideanLin y) (ν := α) (μ := β) hG
      refine ⟨B - c, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩
      have hr := hB ⟨γ, hγ, rfl⟩
      rw [(hcoupling_eq hγ).1, (hcoupling_eq hγ).2] at hr
      dsimp only [c] at hr ⊢
      linarith
    have hset_eq : {r : ℝ | ∃ γ : Measure (E × E), IsCoupling γ αm βm ∧
          r = kalmanQuadFunctional C α - kalmanQuadFunctional C β -
            ∫ z, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ} =
        (fun s ↦ c + s) '' S_neg := by
      ext r; constructor
      · rintro ⟨γ, hγ, rfl⟩
        refine ⟨-∫ z, ⟪z.1, C.toEuclideanLin z.2⟫_ℝ ∂γ, ⟨γ, hγ, rfl⟩, ?_⟩
        rw [(hcoupling_eq hγ).1, (hcoupling_eq hγ).2]
      · rintro ⟨s, ⟨γ, hγ, rfl⟩, rfl⟩
        refine ⟨γ, hγ, ?_⟩
        rw [(hcoupling_eq hγ).1, (hcoupling_eq hγ).2]
    rw [hset_eq]
    have hne1 : ((fun s : ℝ ↦ c + s) '' S_neg).Nonempty := hS_ne.image _
    have hbdd1 : BddBelow ((fun s : ℝ ↦ c + s) '' S_neg) := by
      obtain ⟨B, hB⟩ := hS_bdd
      exact ⟨c + B, by rintro _ ⟨s, hs, rfl⟩; linarith [hB hs]⟩
    refine le_antisymm ?_ ?_
    · have hle : sInf ((fun s : ℝ ↦ c + s) '' S_neg) - c ≤ sInf S_neg :=
        le_csInf hS_ne fun s hs ↦ by linarith [csInf_le hbdd1 ⟨s, hs, rfl⟩]
      linarith
    · refine le_csInf hne1 ?_
      rintro _ ⟨s, hs, rfl⟩
      linarith [csInf_le hS_bdd hs]

end KalmanWassersteinBregman

section KalmanOptimalTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma linear_map_posDef_bijective {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    Function.Bijective C.toEuclideanLin := by
  have hu := hC.det_pos.ne'
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have h := congrArg (C⁻¹.toEuclideanLin) hxy
    have hx : ∀ z : EuclideanSpace ℝ ι, C⁻¹.toEuclideanLin (C.toEuclideanLin z) = z := fun z ↦ by
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.2 hu), Matrix.one_mulVec]
    rwa [hx x, hx y] at h
  · refine ⟨C⁻¹.toEuclideanLin y, ?_⟩
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.2 hu), Matrix.one_mulVec]

private lemma map_toEuclideanLin_absolutelyContinuous
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {μ : Measure (EuclideanSpace ℝ ι)} (hμ : μ ≪ volume) :
    μ.map C.toEuclideanLin ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
  have hm_C : Measurable (C.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.measurable
  rw [Measure.map_apply hm_C hN_meas]
  have hpre : C.toEuclideanLin ⁻¹' N = C⁻¹.toEuclideanLin '' N := by
    have hu := hC.det_pos.ne'
    ext x; constructor
    · intro hx
      refine ⟨C.toEuclideanLin x, hx, ?_⟩
      ext i
      simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.2 hu), Matrix.one_mulVec]
    · rintro ⟨y, hy, rfl⟩
      have hcy : C.toEuclideanLin (C⁻¹.toEuclideanLin y) = y := by
        ext i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.2 hu), Matrix.one_mulVec]
      simpa only [mem_preimage, hcy] using hy
  have himg_vol : volume (C⁻¹.toEuclideanLin '' N) = 0 := by
    rw [Measure.addHaar_image_linearMap volume (C⁻¹.toEuclideanLin : _ →ₗ[ℝ] _) N, hN_vol,
      mul_zero]
  exact hμ (hpre ▸ himg_vol)

private lemma hasTangentWassersteinGradAt_kalmanQuadFunctional
    {C : Matrix ι ι ℝ} (hC : C.PosDef) (ρ : WassersteinSpace 2 (EuclideanSpace ℝ ι)) :
    let gρ : Lp (EuclideanSpace ℝ ι) 2 ((ρ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι)) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp'
        ρ.hasFiniteMoment.memLp_id).toLp C.toEuclideanLin
    HasTangentWassersteinGradAt
      (fun η ↦ (kalmanQuadFunctional C η : EReal)) ρ gρ := by
  let E := EuclideanSpace ℝ ι
  let ρm := ((ρ : ProbabilityMeasure E) : Measure E)
  let g_mem : MemLp C.toEuclideanLin 2 ρm :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' ρ.hasFiniteMoment.memLp_id
  let gρ : Lp E 2 ρm := g_mem.toLp C.toEuclideanLin
  have hsym : ∀ x y : E, ⟪x, C.toEuclideanLin y⟫_ℝ = ⟪C.toEuclideanLin x, y⟫_ℝ := fun x y ↦
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian x y).symm
  have hf_diff : ∀ x : E, HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ)
      (C.toEuclideanLin x) x := fun x ↦ by
    have hq : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ)
        (InnerProductSpace.toDual ℝ E (C.toEuclideanLin x)) x := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      set L : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C‖
      have hpos : 0 < (1 / 2 : ℝ) * L + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : E) (div_pos hc hpos)] with h hh
      rw [Metric.mem_ball, dist_zero_right] at hh
      have hexp : (1 / 2 : ℝ) * ⟪x + h, C.toEuclideanLin (x + h)⟫_ℝ -
          (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ -
          (InnerProductSpace.toDual ℝ E (C.toEuclideanLin x)) h =
          (1 / 2 : ℝ) * ⟪h, C.toEuclideanLin h⟫_ℝ := by
        have hxh : ⟪h, C.toEuclideanLin x⟫_ℝ = ⟪x, C.toEuclideanLin h⟫_ℝ := by
          rw [real_inner_comm, ← hsym x h]
        have hxh2 : ⟪C.toEuclideanLin x, h⟫_ℝ = ⟪x, C.toEuclideanLin h⟫_ℝ := (hsym x h).symm
        rw [InnerProductSpace.toDual_apply_apply, map_add, inner_add_left, inner_add_right,
          inner_add_right, hxh, hxh2]
        ring
      rw [hexp, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs := (abs_real_inner_le_norm h (C.toEuclideanLin h)).trans
        (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).le_opNorm h)
          (norm_nonneg h))
      have hbd : (1 / 2 : ℝ) * (L * ‖h‖) ≤ c := by
        have h1 : (1 / 2 : ℝ) * L * ‖h‖ ≤ (1 / 2 : ℝ) * L * (c / ((1 / 2 : ℝ) * L + 1)) :=
          mul_le_mul_of_nonneg_left hh.le (by positivity)
        have hfrac : (1 / 2 : ℝ) * L / ((1 / 2 : ℝ) * L + 1) ≤ 1 :=
          (div_le_one hpos).2 (by linarith)
        calc (1 / 2 : ℝ) * (L * ‖h‖) = (1 / 2 : ℝ) * L * ‖h‖ := by ring
          _ ≤ (1 / 2 : ℝ) * L * (c / ((1 / 2 : ℝ) * L + 1)) := h1
          _ = ((1 / 2 : ℝ) * L / ((1 / 2 : ℝ) * L + 1)) * c := by ring
          _ ≤ 1 * c := mul_le_mul_of_nonneg_right hfrac hc.le
          _ = c := one_mul c
      calc (1 / 2 : ℝ) * |⟪h, C.toEuclideanLin h⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖h‖ * (L * ‖h‖)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ = (1 / 2 : ℝ) * (L * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg h)
    exact hasGradientAt_iff_hasFDerivAt.mpr hq
  have hgrad_eq : ∇ (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ) = C.toEuclideanLin :=
    funext fun x ↦ (hf_diff x).gradient
  have hf_conv : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ) := by
    have heq : (fun z : E ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ) =
        fun z : E ↦ (1 / 2 : ℝ) * ‖(CFC.sqrt C).toEuclideanLin z‖ ^ 2 :=
      funext fun z ↦ congrArg ((1 / 2 : ℝ) * ·)
        (inner_toEuclideanLin_eq_norm_sqrt_sq hC.posSemidef z)
    rw [heq]
    refine ConvexOn.smul (by norm_num) ?_
    have hnorm : ConvexOn ℝ Set.univ (fun z : E ↦ ‖(CFC.sqrt C).toEuclideanLin z‖) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
      simp only [map_add, map_smul, smul_eq_mul]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    exact hnorm.pow (fun _ _ ↦ norm_nonneg _) 2
  have htan : gρ ∈ TauCeti.wassersteinTangentSpace ρm := by
    let f_quad : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ⟪z, C.toEuclideanLin z⟫_ℝ
    let u : E → EReal := fun z ↦ (f_quad z : EReal)
    have hu_conv : Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} := by
      intro p hp q hq a b ha hb hab
      change (f_quad p.1 : EReal) ≤ (p.2 : EReal) at hp
      change (f_quad q.1 : EReal) ≤ (q.2 : EReal) at hq
      change (f_quad (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
      rw [EReal.coe_le_coe_iff] at hp hq ⊢
      have hc := hf_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab
      change f_quad (a • p.1 + b • q.1) ≤ a * f_quad p.1 + b * f_quad q.1 at hc
      nlinarith
    have hu_toReal : (fun z : E ↦ (u z).toReal) = f_quad :=
      funext fun z ↦ EReal.toReal_coe _
    have hu_mem : MemLp (∇ fun x ↦ (u x).toReal) 2 ρm := by
      simpa only [hu_toReal, f_quad, hgrad_eq] using g_mem
    have h0 := gradient_convex_ereal_mem_wassersteinTangentSpace ρm hu_conv
      (fun _ ↦ EReal.coe_ne_bot _)
      (.of_forall fun z ↦ ⟨.of_forall fun _ ↦ EReal.coe_ne_top _,
        ((hf_diff z).differentiableAt).congr_of_eventuallyEq
          (.of_forall fun w ↦ EReal.toReal_coe _)⟩)
      hu_mem
    convert h0 using 1
    apply Lp.ext
    filter_upwards [g_mem.coeFn_toLp, hu_mem.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, hu_toReal]
    change C.toEuclideanLin x = ∇ f_quad x
    rw [← hgrad_eq]
  have hdiff_bound : ∀ (η : WassersteinSpace 2 E) (γ : Measure (E × E)),
      IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) γ ρm
        ((η : ProbabilityMeasure E) : Measure E) →
      |kalmanQuadFunctional C η - kalmanQuadFunctional C ρ -
          ∫ z, ⟪gρ z.1, z.2 - z.1⟫_ℝ ∂γ| ≤
        (1 / 2 : ℝ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C)‖ * dist ρ η ^ 2 := fun η γ hγ ↦ by
    have h1_mem : MemLp (fun z : E × E ↦ z.1) 2 γ :=
      ρ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_fst
    have h2_mem : MemLp (fun z : E × E ↦ z.2) 2 γ :=
      η.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.toIsCoupling.measurePreserving_snd
    have hg_ae : (fun z : E × E ↦ ⟪gρ z.1, z.2 - z.1⟫_ℝ) =ᵐ[γ]
        fun z : E × E ↦ ⟪C.toEuclideanLin z.1, z.2 - z.1⟫_ℝ := by
      filter_upwards [hγ.toIsCoupling.measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
        g_mem.coeFn_toLp] with z hz
      dsimp only [Function.comp_apply] at hz
      rw [hz]
    rw [integral_congr_ae hg_ae]
    have hpt : ∀ z : E × E,
        (1 / 2 : ℝ) * ⟪z.2, C.toEuclideanLin z.2⟫_ℝ -
          (1 / 2 : ℝ) * ⟪z.1, C.toEuclideanLin z.1⟫_ℝ - ⟪C.toEuclideanLin z.1, z.2 - z.1⟫_ℝ =
          (1 / 2 : ℝ) * ⟪z.2 - z.1, C.toEuclideanLin (z.2 - z.1)⟫_ℝ := fun z ↦ by
      have h1 : ⟪C.toEuclideanLin z.1, z.1⟫_ℝ = ⟪z.1, C.toEuclideanLin z.1⟫_ℝ :=
        (hsym z.1 z.1).symm
      have h2 : ⟪z.2, C.toEuclideanLin z.1⟫_ℝ = ⟪z.1, C.toEuclideanLin z.2⟫_ℝ := by
        rw [real_inner_comm, ← hsym z.1 z.2]
      have h3 : ⟪C.toEuclideanLin z.1, z.2⟫_ℝ = ⟪z.1, C.toEuclideanLin z.2⟫_ℝ :=
        (hsym z.1 z.2).symm
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_right, h1, h2, h3]
      ring
    have hi1 : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ⟪z.1, C.toEuclideanLin z.1⟫_ℝ) γ := by
      have hm : AEStronglyMeasurable (fun x : E ↦ (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ) ρm :=
        ((continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).const_mul
          (1 / 2 : ℝ)).aestronglyMeasurable
      refine hγ.toIsCoupling.integrable_comp_fst
        (f := fun x : E ↦ (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ) ?_
      have hCx := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' ρ.hasFiniteMoment.memLp_id
      have hf2 := (memLp_two_iff_integrable_sq_norm
        ρ.hasFiniteMoment.memLp_id.aestronglyMeasurable).1 ρ.hasFiniteMoment.memLp_id
      have hg2 := (memLp_two_iff_integrable_sq_norm hCx.aestronglyMeasurable).1 hCx
      exact ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' hm (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply, id_eq, Real.norm_eq_abs,
          toEuclideanCLM_apply_eq]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have ha := abs_real_inner_le_norm x (C.toEuclideanLin x)
        nlinarith [sq_nonneg (‖x‖ - ‖C.toEuclideanLin x‖)])
    have hi2 : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ⟪z.2, C.toEuclideanLin z.2⟫_ℝ) γ := by
      have hm : AEStronglyMeasurable (fun x : E ↦ (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ)
          ((η : ProbabilityMeasure E) : Measure E) :=
        ((continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).const_mul
          (1 / 2 : ℝ)).aestronglyMeasurable
      refine hγ.toIsCoupling.integrable_comp_snd
        (f := fun x : E ↦ (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ) ?_
      have hCx := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' η.hasFiniteMoment.memLp_id
      have hf2 := (memLp_two_iff_integrable_sq_norm
        η.hasFiniteMoment.memLp_id.aestronglyMeasurable).1 η.hasFiniteMoment.memLp_id
      have hg2 := (memLp_two_iff_integrable_sq_norm hCx.aestronglyMeasurable).1 hCx
      exact ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono' hm (.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply, id_eq, Real.norm_eq_abs,
          toEuclideanCLM_apply_eq]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have ha := abs_real_inner_le_norm x (C.toEuclideanLin x)
        nlinarith [sq_nonneg (‖x‖ - ‖C.toEuclideanLin x‖)])
    have hi3 : Integrable (fun z : E × E ↦ ⟪C.toEuclideanLin z.1, z.2 - z.1⟫_ℝ) γ := by
      have hf := (Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' h1_mem
      have hg := h2_mem.sub h1_mem
      have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
      have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
      exact (hf2.add hg2).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
        (.of_forall fun z ↦ by
          dsimp only [Pi.add_apply, Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs,
            toEuclideanCLM_apply_eq]
          nlinarith [abs_real_inner_le_norm (C.toEuclideanLin z.1) (z.2 - z.1),
            sq_nonneg (‖C.toEuclideanLin z.1‖ - ‖z.2 - z.1‖)])
    have hη_eq : kalmanQuadFunctional C η =
        ∫ z : E × E, (1 / 2 : ℝ) * ⟪z.2, C.toEuclideanLin z.2⟫_ℝ ∂γ := by
      dsimp only [kalmanQuadFunctional]
      rw [← integral_const_mul]
      have hm : AEStronglyMeasurable (fun y : E ↦ (1 / 2 : ℝ) * ⟪y, C.toEuclideanLin y⟫_ℝ)
          ((η : ProbabilityMeasure E) : Measure E) :=
        ((continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).const_mul
          (1 / 2 : ℝ)).aestronglyMeasurable
      exact (hγ.toIsCoupling.integral_comp_snd hm).symm
    have hρ_eq : kalmanQuadFunctional C ρ =
        ∫ z : E × E, (1 / 2 : ℝ) * ⟪z.1, C.toEuclideanLin z.1⟫_ℝ ∂γ := by
      dsimp only [kalmanQuadFunctional]
      rw [← integral_const_mul]
      have hm : AEStronglyMeasurable (fun x : E ↦ (1 / 2 : ℝ) * ⟪x, C.toEuclideanLin x⟫_ℝ) ρm :=
        ((continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous).const_mul
          (1 / 2 : ℝ)).aestronglyMeasurable
      exact (hγ.toIsCoupling.integral_comp_fst hm).symm
    have hdiff_eq : kalmanQuadFunctional C η - kalmanQuadFunctional C ρ -
          ∫ z, ⟪C.toEuclideanLin z.1, z.2 - z.1⟫_ℝ ∂γ =
        ∫ z : E × E, (1 / 2 : ℝ) * ⟪z.2 - z.1, C.toEuclideanLin (z.2 - z.1)⟫_ℝ ∂γ := by
      have hs1 := integral_sub hi2 hi1
      have hs2 := integral_sub (hi2.sub hi1) hi3
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [hη_eq, hρ_eq, ← hs1, ← hs2]
      exact integral_congr_ae (.of_forall hpt)
    have hsq_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
      (memLp_two_iff_integrable_sq_norm (h1_mem.sub h2_mem).aestronglyMeasurable).1
        (h1_mem.sub h2_mem)
    have hquad_int : Integrable (fun z : E × E ↦ (1 / 2 : ℝ) * ⟪z.2 - z.1,
        C.toEuclideanLin (z.2 - z.1)⟫_ℝ) γ :=
      ((hi2.sub hi1).sub hi3).congr (.of_forall hpt)
    rw [hdiff_eq]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z : E × E, |(1 / 2 : ℝ) * ⟪z.2 - z.1, C.toEuclideanLin (z.2 - z.1)⟫_ℝ| ∂γ
        ≤ ∫ z : E × E, ((1 / 2 : ℝ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C)‖) *
            ‖z.1 - z.2‖ ^ 2 ∂γ := by
          refine integral_mono hquad_int.abs (hsq_int.const_mul _) fun z ↦ ?_
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hcs := (abs_real_inner_le_norm (z.2 - z.1) (C.toEuclideanLin (z.2 - z.1))).trans
            (mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).le_opNorm (z.2 - z.1))
              (norm_nonneg _))
          rw [norm_sub_rev z.1 z.2]
          nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) C), norm_nonneg (z.2 - z.1)]
      _ = (1 / 2 : ℝ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C)‖ *
            ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ :=
          integral_const_mul _ _
      _ = (1 / 2 : ℝ) * ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) C)‖ * dist ρ η ^ 2 := by
          rw [← TauCeti.WassersteinSpace.dist_sq_eq_integral hγ]
  have hsub : gρ ∈ TauCeti.wassersteinSubdifferential
      (fun η ↦ (kalmanQuadFunctional C η : EReal)) ρ := by
    rw [TauCeti.mem_wassersteinSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    set L : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C‖
    set δ : ℝ := (2 * ε) / (L + 1)
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.ball_mem_nhds ρ hδ] with η hη γ hγ
    rw [Metric.mem_ball, dist_comm] at hη
    have hb := (abs_le.1 (hdiff_bound η γ hγ)).1
    have hsq : (1 / 2 : ℝ) * L * dist ρ η ^ 2 ≤ ε * dist ρ η := by
      have h1 : (1 / 2 : ℝ) * L * dist ρ η ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left hη.le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) C)))
        have hpos : 0 < L + 1 := by positivity
        have hfrac : L / (L + 1) ≤ 1 := (div_le_one hpos).2 (by linarith)
        have h2 : (1 / 2 : ℝ) * L * δ ≤ ε := by
          calc (1 / 2 : ℝ) * L * δ = (L / (L + 1)) * ε := by dsimp only [δ]; ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hfrac hε.le
            _ = ε := one_mul ε
        linarith
      nlinarith [dist_nonneg (x := ρ) (y := η)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  have hsup : gρ ∈ wassersteinSuperdifferential
      (fun η ↦ (kalmanQuadFunctional C η : EReal)) ρ := by
    rw [mem_wassersteinSuperdifferential_iff_le]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    set L : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) C‖
    set δ : ℝ := (2 * ε) / (L + 1)
    have hδ : 0 < δ := by positivity
    filter_upwards [Metric.ball_mem_nhds ρ hδ] with η hη γ hγ
    rw [Metric.mem_ball, dist_comm] at hη
    have hb := (abs_le.1 (hdiff_bound η γ hγ)).2
    have hsq : (1 / 2 : ℝ) * L * dist ρ η ^ 2 ≤ ε * dist ρ η := by
      have h1 : (1 / 2 : ℝ) * L * dist ρ η ≤ ε := by
        have hm := mul_le_mul_of_nonneg_left hη.le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) C)))
        have hpos : 0 < L + 1 := by positivity
        have hfrac : L / (L + 1) ≤ 1 := (div_le_one hpos).2 (by linarith)
        have h2 : (1 / 2 : ℝ) * L * δ ≤ ε := by
          calc (1 / 2 : ℝ) * L * δ = (L / (L + 1)) * ε := by dsimp only [δ]; ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hfrac hε.le
            _ = ε := one_mul ε
        linarith
      nlinarith [dist_nonneg (x := ρ) (y := η)]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact ⟨⟨hsub, hsup⟩, htan⟩

/-- **Brenier OT map existence for Kalman–Wasserstein** (`appendix/mirror_descent.tex:319`):
for any symmetric positive-definite `C : Matrix ι ι ℝ` and `μ ≪ volume`, there exists a unique
optimal coupling `γ* = (T_opt, id)_# μ` with `T_opt = ∇ u ∘ C` minimizing
`(1 / 2) ∫ ‖C^{1/2}(x - y)‖^2 dγ` over `Π(ν, μ)`, and symmetric inverse Brenier map
`T̄_opt = C⁻¹ ∘ ∇ v` when `ν ≪ volume`. -/
theorem exists_unique_bregmanOptimalCoupling_kalmanWasserstein
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {μ ν : WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hμ : ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)) ≪ volume) :
    ∃ (u : EuclideanSpace ℝ ι → EReal) (T_opt : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧ Measurable T_opt ∧
      T_opt = (∇ fun z ↦ (u z).toReal) ∘ C.toEuclideanLin ∧
      HasLaw T_opt ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
      (let γ_star := ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι)).map (fun y ↦ (T_opt y, y))
       IsCoupling γ_star ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι))
         ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
       kalmanQuadFunctional C ν - kalmanQuadFunctional C μ -
           ∫ z, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ_star =
         bregmanOptimalCost (kalmanQuadFunctional C) (fun _ ↦ C.toEuclideanLin) ν μ ∧
       (∀ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
         IsCoupling γ ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))
           ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) →
         kalmanQuadFunctional C ν - kalmanQuadFunctional C μ -
           ∫ z, ⟪C.toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ =
           bregmanOptimalCost (kalmanQuadFunctional C) (fun _ ↦ C.toEuclideanLin) ν μ →
         γ = γ_star)) ∧
      (((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι)) ≪ volume →
        ∃ (v : EuclideanSpace ℝ ι → EReal) (T_bar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
          Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | v p.1 ≤ p.2} ∧ LowerSemicontinuous v ∧
          (∀ x, v x ≠ ⊥) ∧ Measurable T_bar ∧
          T_bar = Function.invFun C.toEuclideanLin ∘ (∇ fun x ↦ (v x).toReal) ∧
          HasLaw T_bar ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))
            ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
          ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι)).map (fun x ↦ (x, T_bar x)) =
            ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
              Measure (EuclideanSpace ℝ ι)).map (fun y ↦ (T_opt y, y)) ∧
          T_opt ∘ T_bar =ᵐ[((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))] id ∧
          T_bar ∘ T_opt =ᵐ[((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))] id) :=
  exists_unique_bregmanOptimalCoupling (kalmanQuadFunctional C) (fun _ ↦ C.toEuclideanLin) hμ
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.measurable
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' μ.hasFiniteMoment.memLp_id)
    (linear_map_posDef_bijective hC)
    (map_toEuclideanLin_absolutelyContinuous hC hμ)

/-- Specialization of `exists_unique_bregmanOptimalCoupling_kalmanWasserstein` to
`C = kalmanCovInv μ` when `μ ≪ volume` (`appendix/mirror_descent.tex:319`). -/
theorem exists_unique_bregmanOptimalCoupling_kalmanCovInv
    {μ ν : WassersteinSpace 2 (EuclideanSpace ℝ ι)}
    (hμ : ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)) ≪ volume) :
    ∃ (u : EuclideanSpace ℝ ι → EReal) (T_opt : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧
      (∀ x, u x ≠ ⊥) ∧ Measurable T_opt ∧
      T_opt = (∇ fun z ↦ (u z).toReal) ∘ (kalmanCovInv μ).toEuclideanLin ∧
      HasLaw T_opt ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
      (let γ_star := ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι)).map (fun y ↦ (T_opt y, y))
       IsCoupling γ_star ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι))
         ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
       kalmanQuadFunctional (kalmanCovInv μ) ν - kalmanQuadFunctional (kalmanCovInv μ) μ -
           ∫ z, ⟪(kalmanCovInv μ).toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ_star =
         bregmanOptimalCost (kalmanQuadFunctional (kalmanCovInv μ))
           (fun _ ↦ (kalmanCovInv μ).toEuclideanLin) ν μ ∧
       (∀ γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
         IsCoupling γ ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))
           ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) →
         kalmanQuadFunctional (kalmanCovInv μ) ν - kalmanQuadFunctional (kalmanCovInv μ) μ -
           ∫ z, ⟪(kalmanCovInv μ).toEuclideanLin z.2, z.1 - z.2⟫_ℝ ∂γ =
           bregmanOptimalCost (kalmanQuadFunctional (kalmanCovInv μ))
             (fun _ ↦ (kalmanCovInv μ).toEuclideanLin) ν μ →
         γ = γ_star)) ∧
      (((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι)) ≪ volume →
        ∃ (v : EuclideanSpace ℝ ι → EReal) (T_bar : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
          Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | v p.1 ≤ p.2} ∧ LowerSemicontinuous v ∧
          (∀ x, v x ≠ ⊥) ∧ Measurable T_bar ∧
          T_bar = Function.invFun (kalmanCovInv μ).toEuclideanLin ∘ (∇ fun x ↦ (v x).toReal) ∧
          HasLaw T_bar ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))
            ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ∧
          ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι)).map (fun x ↦ (x, T_bar x)) =
            ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
              Measure (EuclideanSpace ℝ ι)).map (fun y ↦ (T_opt y, y)) ∧
          T_opt ∘ T_bar =ᵐ[((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))] id ∧
          T_bar ∘ T_opt =ᵐ[((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
            Measure (EuclideanSpace ℝ ι))] id) :=
  exists_unique_bregmanOptimalCoupling_kalmanWasserstein
    (posDef_kalmanCovInv_of_absolutelyContinuous hμ) hμ

/-- **Fixed-matrix Kalman–Wasserstein satisfies `SatisfiesBregmanTriangle`**: when `C` is a
fixed SPD matrix independent of `μ`, `kalmanEnergy C` is pushforward compatible with
`kalmanQuadFunctional C`, so `SatisfiesBregmanTriangle (kalmanEnergy C)` holds (in contrast to
the state-dependent `kalmanCovInv μ`; see `Errata`). -/
theorem satisfiesBregmanTriangle_kalmanWasserstein_const
    {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    SatisfiesBregmanTriangle (kalmanEnergy C) := by
  have hpb : (kalmanEnergy C : ∀ μ : WassersteinSpace 2 (EuclideanSpace ℝ ι),
      Lp (EuclideanSpace ℝ ι) 2 ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι)) → ℝ) =
      fun μ ↦ pullbackReal (kalmanQuadFunctional C) μ :=
    funext (kalmanEnergy_eq_pullbackReal C)
  rw [hpb]
  refine satisfiesBregmanTriangle_of_pushforwardCompatible (kalmanQuadFunctional C)
    (fun _ ↦ C.toEuclideanLin) fun ρ hρ_ac ↦ ?_
  let gρ : Lp (EuclideanSpace ℝ ι) 2 ((ρ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)) :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' ρ.hasFiniteMoment.memLp_id).toLp
      C.toEuclideanLin
  exact ⟨gρ, hasTangentWassersteinGradAt_kalmanQuadFunctional hC ρ,
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) C).comp_memLp' ρ.hasFiniteMoment.memLp_id).coeFn_toLp.symm,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) C).continuous.measurable,
    linear_map_posDef_bijective hC,
    map_toEuclideanLin_absolutelyContinuous hC hρ_ac⟩

end KalmanOptimalTransport

end Papers.arxiv_2406_08938
