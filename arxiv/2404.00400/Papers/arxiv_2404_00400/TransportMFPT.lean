module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v3, https://arxiv.org/abs/2404.00400v3, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RankOneTurn
public import Papers.arxiv_2404_00400.LinearFeaturesAndDiscretization
public import Papers.arxiv_2404_00400.PolarRadialMFPT
public import Papers.arxiv_2404_00400.TurningDistributions

import Papers.arxiv_2404_00400.DomainIBP
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Transport Equations, Survival Probability, and Diffusive MFPT

Formalization of Sections 2–3 (Eqs. (1)–(37), excluding Section 2.3 in
`TurningDistributions.lean`) of Hillen–D'Orsogna–Mantooth–Lindsay
(*Mean First Passage Times for Transport Equations*, arXiv:2404.00400).

## Main declarations
- **§2 (`OperatorsAndAdjoint`)**: `adjointTurnKernel`, `forwardTurnOp`, `backwardTurnOp`, rank-one
  and `L²(V)` duality, `forwardTransportGen`, `backwardTransportGen`, spatial IBP on general
  bounded open domains (`integral_mul_fderiv_eq_neg`) and boxes (`integral_Icc_mul_fderiv_eq_neg`),
  `L²(Ω × V)` adjointness (`integral_integral_mul_forwardTransportGen_eq`, Eq. (15)),
  and `chapmanKolmogorov_forward_eq_backward`.
- **§2.5 (`SurvivalAndMoments`)**: `velAvg`, `survivalProb`, `probFlux`, `marginalSurvival`,
  `marginalFlux`, `deriv_survivalProb_eq_backwardTransportGen`, `meanFirstPassageTime`,
  `marginalMFPT`, `survivalMoment`, `backwardTransportGen_meanFirstPassageTime_eq`, and
  `backwardTransportGen_survivalMoment_eq`.
- **§3 (`DiffusiveMFPT`)**: `vectorDiv`, `tensorDiv`, `doubleDivTensor`, `doubleContractionHessian`
  (bridges to `anisotropicMFPTOp` and `Δ`), Eq. (31), Eq. (33),
  Eqs. (34a)–(34b), `generalMFPT_eq_neg_one`, and
  `ndimdiff_eq_of_uniformVelocityMeasure`.
- **Witnesses**: `transportAdjoint_box_witness`, `transportAdjoint_ball_witness`,
  `survivalMoment_exp_witness`, `ndimdiff_ball_witness`.

## Source correspondence
`main.tex`: §2 (Eqs. (1)–(18), L414–433, Eq. (15)), §2.5 (Eqs. (19)–(28)),
and §3 (Eqs. (29)–(37)). -/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2404_00400

open KineticTransport

private lemma integral_add3 {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : α → F} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ a, f a + (g a + h a) ∂μ = (∫ a, f a ∂μ) + ((∫ a, g a ∂μ) + ∫ a, h a ∂μ) := by
  rw [integral_add hf (hg.fun_add hh), integral_add hg hh]

private lemma fderiv_const_mul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (x : E) : fderiv ℝ (fun y ↦ c * f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0; · subst hc; simp
  by_cases hf : DifferentiableAt ℝ f x; · exact (hf.hasFDerivAt.const_mul c).fderiv
  rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt fun h ↦ hf (by
    rw [show f = fun y ↦ c⁻¹ * (c * f y) from funext fun y ↦ by field_simp]
    exact h.const_mul c⁻¹), smul_zero]

private lemma integral_smul_eq_zero_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) {g : E → ℝ} (hg_even : ∀ v, g (-v) = g v)
    (hint : Integrable (fun v ↦ g v • v) ν) : ∫ v, g v • v ∂ν = 0 := by
  have hneg : ∫ v, g (-v) • (-v) ∂ν = ∫ v, g v • v ∂ν := (integral_map measurable_neg.aemeasurable
    (hν ▸ hint.aestronglyMeasurable)).symm.trans (by rw [hν])
  have hflip : ∫ v, g (-v) • (-v) ∂ν = -(∫ v, g v • v ∂ν) := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [hg_even v])
  exact (smul_eq_zero.mp (by rw [two_smul]; conv_rhs =>
    rw [← add_neg_cancel (∫ v, g v • v ∂ν), ← hflip, hneg] :
    (2 : ℝ) • ∫ v, g v • v ∂ν = 0)).resolve_left two_ne_zero

private lemma deriv_integral_of_dom {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure V} {G G' : ℝ → V → F} {t : ℝ} {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hG_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (G τ) ν) (hG_int : Integrable (G t) ν)
    (hG'_meas : AEStronglyMeasurable (G' t) ν) {b : V → ℝ} (hb_int : Integrable b ν)
    (hb : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖G' τ v‖ ≤ b v)
    (hd : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, HasDerivAt (fun s ↦ G s v) (G' τ v) τ) :
    HasDerivAt (fun τ ↦ ∫ v, G τ v ∂ν) (∫ v, G' t v ∂ν) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hVt hG_meas hG_int hG'_meas hb hb_int hd).2

private lemma fderiv_integral_apply_eq {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace V] {ν : Measure V} {F : E → V → ℝ} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) ν) (hF_int : Integrable (F x) ν)
    (hF'_meas : AEStronglyMeasurable (fun v ↦ fderiv ℝ (F · v) x) ν) {b : V → ℝ}
    (hb_int : Integrable b ν) (hb : ∀ᵐ v ∂ν, ∀ y ∈ U, ‖fderiv ℝ (F · v) y‖ ≤ b v)
    (hdiff : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (F · v) y) (w : E) :
    fderiv ℝ (fun y ↦ ∫ v, F y v ∂ν) x w = ∫ v, fderiv ℝ (F · v) x w ∂ν := by
  rw [(hasFDerivAt_integral_of_dominated_of_fderiv_le hU hF_meas hF_int hF'_meas hb hb_int
    (hdiff.mono fun v hv y hy ↦ (hv y hy).hasFDerivAt)).fderiv, ContinuousLinearMap.integral_apply
    (hb_int.mono' hF'_meas (hb.mono fun _ hv ↦ hv x (mem_of_mem_nhds hU))) w]

/-! ### 1. Turning Operators, Transport Generators, and `L²(Ω × V)` Adjointness -/
section OperatorsAndAdjoint
variable {E V : Type*}

/-- Adjoint turning kernel `K*(x, v, v') = K(x, v', v)`. -/
@[expose] def adjointTurnKernel (K : E → V → V → ℝ) (x : E) (v v' : V) : ℝ := K x v' v
theorem adjointTurnKernel_def (K : E → V → V → ℝ) (x : E) (v v' : V) :
    adjointTurnKernel K x v v' = K x v' v := rfl
@[simp, grind =] theorem adjointTurnKernel_apply (K : E → V → V → ℝ) (x : E) (v v' : V) :
    adjointTurnKernel K x v v' = K x v' v := rfl
variable [MeasurableSpace V]

/-- Forward turning operator `L φ(x, v) = -μ φ(x, v) + μ ∫_V K(x, v, v') φ(x, v') dv'`. -/
def forwardTurnOp (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ) (φ : E → V → ℝ) (x : E) (v : V) :
    ℝ := -μ * φ x v + μ * ∫ v', K x v v' * φ x v' ∂ν
theorem forwardTurnOp_def (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ) (φ : E → V → ℝ) (x : E)
    (v : V) : forwardTurnOp ν μ K φ x v = -μ * φ x v + μ * ∫ v', K x v v' * φ x v' ∂ν :=
  by rw [forwardTurnOp]
@[simp, grind =] theorem forwardTurnOp_apply (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ)
    (φ : E → V → ℝ) (x : E) (v : V) : forwardTurnOp ν μ K φ x v =
      -μ * φ x v + μ * ∫ v', K x v v' * φ x v' ∂ν := by rw [forwardTurnOp]
/-- Backward turning operator `L* φ(x, v) = -μ φ(x, v) + μ ∫_V K*(x, v, v') φ(x, v') dv'`. -/
def backwardTurnOp (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ) (φ : E → V → ℝ) (x : E) (v : V) :
    ℝ := -μ * φ x v + μ * ∫ v', adjointTurnKernel K x v v' * φ x v' ∂ν
theorem backwardTurnOp_def (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ) (φ : E → V → ℝ) (x : E)
    (v : V) : backwardTurnOp ν μ K φ x v = -μ * φ x v + μ * ∫ v', adjointTurnKernel K x v v' *
      φ x v' ∂ν := by rw [backwardTurnOp]
@[simp, grind =] theorem backwardTurnOp_apply (ν : Measure V) (μ : ℝ) (K : E → V → V → ℝ)
    (φ : E → V → ℝ) (x : E) (v : V) : backwardTurnOp ν μ K φ x v =
      -μ * φ x v + μ * ∫ v', K x v' v * φ x v' ∂ν := by
  rw [backwardTurnOp_def]; simp only [adjointTurnKernel_apply]
/-- Bridge to `RankOneTurn.rankOneTurnOp` when `K x v v' = q x v`. -/
theorem forwardTurnOp_rankOne_eq (ν : Measure V) (μ : ℝ) {K : E → V → V → ℝ} {q : E → V → ℝ}
    (hK : ∀ x v v', K x v v' = q x v) (φ : E → V → ℝ) (x : E) (v : V) :
    forwardTurnOp ν μ K φ x v = rankOneTurnOp ν μ (q x) (φ x) v := by
  rw [forwardTurnOp_apply, rankOneTurnOp_apply]; simp_rw [hK x v, integral_const_mul]; ring
/-- Bridge to `RankOneTurn.rankOneTurnAdjoint` when `K x v v' = q x v`. -/
theorem backwardTurnOp_rankOne_eq (ν : Measure V) (μ : ℝ) {K : E → V → V → ℝ} {q : E → V → ℝ}
    (hK : ∀ x v v', K x v v' = q x v) (φ : E → V → ℝ) (x : E) (v : V) :
    backwardTurnOp ν μ K φ x v = rankOneTurnAdjoint ν μ (q x) (φ x) v := by
  rw [backwardTurnOp_apply, rankOneTurnAdjoint_apply]; simp_rw [hK x _ v]; ring
/-- **Velocity formal duality**: `∫ φ (L ψ) dν = ∫ (L* φ) ψ dν` for fixed `x`. -/
theorem integral_mul_forwardTurnOp_eq {ν : Measure V} [SFinite ν] (μ : ℝ) {K : E → V → V → ℝ}
    {φ ψ : E → V → ℝ} {x : E} (hφψ : Integrable (fun v ↦ φ x v * ψ x v) ν)
    (hprod : Integrable (fun p : V × V ↦ φ x p.1 * K x p.1 p.2 * ψ x p.2) (ν.prod ν)) :
    ∫ v, φ x v * forwardTurnOp ν μ K ψ x v ∂ν = ∫ v, backwardTurnOp ν μ K φ x v * ψ x v ∂ν := by
  rw [show (fun v ↦ φ x v * forwardTurnOp ν μ K ψ x v) = fun v ↦ (-μ) * (φ x v * ψ x v) +
      μ * ∫ v', φ x v * K x v v' * ψ x v' ∂ν from funext fun v ↦ by
        rw [forwardTurnOp_apply, mul_add, mul_left_comm (φ x v) μ, ← integral_const_mul]
        simp only [mul_assoc]; ring,
    show (fun v' ↦ backwardTurnOp ν μ K φ x v' * ψ x v') = fun v' ↦ (-μ) * (φ x v' * ψ x v') +
      μ * ∫ v, φ x v * K x v v' * ψ x v' ∂ν from funext fun v' ↦ by
        rw [backwardTurnOp_apply, add_mul, mul_assoc μ, ← integral_mul_const, show
          (fun v ↦ K x v v' * φ x v * ψ x v') = fun v ↦ φ x v * K x v v' * ψ x v' from
            funext fun _ ↦ by ring]; ring,
    integral_add (hφψ.const_mul (-μ)) (hprod.integral_prod_left.const_mul μ),
    integral_add (hφψ.const_mul (-μ)) (hprod.integral_prod_right.const_mul μ)]
  simp only [integral_const_mul]
  rw [MeasureTheory.integral_integral_swap (f := fun v₁ v₂ ↦ φ x v₁ * K x v₁ v₂ * ψ x v₂) hprod]
section SpatialGenerators
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Forward transport generator `A φ(x, v) = - v · ∇_x φ(x, v) + L φ(x, v)`. -/
def forwardTransportGen (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ) (φ : E → E → ℝ) (x v : E) :
    ℝ := -fderiv ℝ (fun y ↦ φ y v) x v + forwardTurnOp ν μ K φ x v
theorem forwardTransportGen_def (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ) (φ : E → E → ℝ)
    (x v : E) : forwardTransportGen ν μ K φ x v =
      -fderiv ℝ (fun y ↦ φ y v) x v + forwardTurnOp ν μ K φ x v := by rw [forwardTransportGen]
@[simp, grind =] theorem forwardTransportGen_apply (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ)
    (φ : E → E → ℝ) (x v : E) : forwardTransportGen ν μ K φ x v =
      -fderiv ℝ (fun y ↦ φ y v) x v + forwardTurnOp ν μ K φ x v := by rw [forwardTransportGen]
/-- Backward transport generator `A* φ(x, v) = v · ∇_x φ(x, v) + L* φ(x, v)`. -/
def backwardTransportGen (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ) (φ : E → E → ℝ) (x v : E) :
    ℝ := fderiv ℝ (fun y ↦ φ y v) x v + backwardTurnOp ν μ K φ x v
theorem backwardTransportGen_def (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ) (φ : E → E → ℝ)
    (x v : E) : backwardTransportGen ν μ K φ x v =
      fderiv ℝ (fun y ↦ φ y v) x v + backwardTurnOp ν μ K φ x v := by rw [backwardTransportGen]
@[simp, grind =] theorem backwardTransportGen_apply (ν : Measure E) (μ : ℝ) (K : E → E → E → ℝ)
    (φ : E → E → ℝ) (x v : E) : backwardTransportGen ν μ K φ x v =
      fderiv ℝ (fun y ↦ φ y v) x v + backwardTurnOp ν μ K φ x v := by rw [backwardTransportGen]
section InnerGrad
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F]
/-- Gradient-inner-product representation of `forwardTransportGen`. -/
theorem forwardTransportGen_eq_sub_inner_gradient (ν : Measure F) (μ : ℝ) (K : F → F → F → ℝ)
    (φ : F → F → ℝ) (x v : F) : forwardTransportGen ν μ K φ x v =
      -⟪v, ∇ (fun y ↦ φ y v) x⟫_ℝ + forwardTurnOp ν μ K φ x v := by
  rw [forwardTransportGen_apply, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient]
/-- Gradient-inner-product representation of `backwardTransportGen`. -/
theorem backwardTransportGen_eq_add_inner_gradient (ν : Measure F) (μ : ℝ) (K : F → F → F → ℝ)
    (φ : F → F → ℝ) (x v : F) : backwardTransportGen ν μ K φ x v =
      ⟪v, ∇ (fun y ↦ φ y v) x⟫_ℝ + backwardTurnOp ν μ K φ x v := by
  rw [backwardTransportGen_apply, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    toDual_gradient]
end InnerGrad
end SpatialGenerators
section BoxIntegrationByParts
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

private lemma integral_mul_forwardTransportGen_eq_of_ibp {Ω : Set Euc}
    {ν : Measure Euc} [SFinite ν] (μ : ℝ) (K : Euc → Euc → Euc → ℝ) {φ ψ : Euc → Euc → ℝ}
    (hibp : ∀ v, IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ φ y v) x v * ψ x v) Ω →
      IntegrableOn (fun x ↦ φ x v * fderiv ℝ (fun y ↦ ψ y v) x v) Ω →
      ∫ x in Ω, φ x v * fderiv ℝ (fun y ↦ ψ y v) x v =
        -∫ x in Ω, fderiv ℝ (fun y ↦ φ y v) x v * ψ x v)
    (hφ_deriv_int : Integrable (fun p : Euc × Euc ↦ fderiv ℝ (fun y ↦ φ y p.2) p.1 p.2 *
      ψ p.1 p.2) ((volume.restrict Ω).prod ν))
    (hψ_deriv_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 *
      fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2) ((volume.restrict Ω).prod ν))
    (hφψ_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 * ψ p.1 p.2)
      ((volume.restrict Ω).prod ν))
    (hker_int : Integrable (fun q : Euc × Euc × Euc ↦ φ q.1 q.2.1 * K q.1 q.2.1 q.2.2 *
      ψ q.1 q.2.2) ((volume.restrict Ω).prod (ν.prod ν))) :
    ∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν =
      ∫ v, ∫ x in Ω, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν := by
  let μΩ := volume.restrict Ω; have mp1 := MeasureTheory.measurePreserving_prodAssoc μΩ ν ν
  have hka := (mp1.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hker_int
  have hLk := hka.integral_prod_left.congr (ae_of_all _ fun p ↦ by
    change ∫ y, φ p.1 p.2 * K p.1 p.2 y * ψ p.1 y ∂ν = _
    rw [show (fun y ↦ φ p.1 p.2 * K p.1 p.2 y * ψ p.1 y) = fun y ↦
      φ p.1 p.2 * (K p.1 p.2 y * ψ p.1 y) from funext fun _ ↦ by ring, integral_const_mul])
  have hRk := (((mp1.trans (((MeasurePreserving.id μΩ).prod (Measure.measurePreserving_swap :
      MeasurePreserving (MeasurableEquiv.prodComm : Euc × Euc ≃ᵐ _) (ν.prod ν) (ν.prod ν))).trans
      mp1.symm)).integrable_comp_emb ((MeasurableEquiv.prodAssoc : (Euc × Euc) × Euc ≃ᵐ _).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Euc) MeasurableEquiv.prodComm).trans
        (MeasurableEquiv.prodAssoc : (Euc × Euc) × Euc ≃ᵐ _).symm)).measurableEmbedding).mpr
      hka).integral_prod_left.congr (ae_of_all _ fun p ↦ by
    change ∫ y, φ p.1 y * K p.1 y p.2 * ψ p.1 p.2 ∂ν = _
    rw [show (fun y ↦ φ p.1 y * K p.1 y p.2 * ψ p.1 p.2) = fun y ↦
      (K p.1 y p.2 * φ p.1 y) * ψ p.1 p.2 from funext fun _ ↦ by ring, integral_mul_const])
  have hLt : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 * forwardTurnOp ν μ K ψ p.1 p.2)
      (μΩ.prod ν) := ((hφψ_int.const_mul (-μ)).add (hLk.const_mul μ)).congr (ae_of_all _ fun p ↦
    by simp only [Pi.add_apply]; rw [forwardTurnOp_apply]; ring)
  have hRt : Integrable (fun p : Euc × Euc ↦ backwardTurnOp ν μ K φ p.1 p.2 * ψ p.1 p.2)
      (μΩ.prod ν) := ((hφψ_int.const_mul (-μ)).add (hRk.const_mul μ)).congr (ae_of_all _ fun p ↦
    by simp only [Pi.add_apply]; rw [backwardTurnOp_apply]; ring)
  have hψn : Integrable (fun p : Euc × Euc ↦ -(φ p.1 p.2 * fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2))
      (μΩ.prod ν) := hψ_deriv_int.neg
  calc ∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν
      = (∫ x in Ω, ∫ v, -(φ x v * fderiv ℝ (fun y ↦ ψ y v) x v) ∂ν) +
          ∫ x in Ω, ∫ v, φ x v * forwardTurnOp ν μ K ψ x v ∂ν := by
        rw [← integral_add hψn.integral_prod_left hLt.integral_prod_left]
        refine integral_congr_ae ((hψn.prod_right_ae.and hLt.prod_right_ae).mono fun x ⟨h1, h2⟩ ↦
          ?_); dsimp only at h1 h2 ⊢; rw [← integral_add h1 h2]
        exact integral_congr_ae (ae_of_all _ fun v ↦ by
          dsimp only; rw [forwardTransportGen_apply]; ring)
    _ = ∫ v, ∫ x in Ω, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν := by
        rw [integral_integral_swap hψn, integral_congr_ae ((hφψ_int.prod_right_ae.and
            hker_int.prod_right_ae).mono fun _ ⟨h1, h2⟩ ↦ integral_mul_forwardTurnOp_eq μ h1 h2),
          integral_congr_ae ((hφ_deriv_int.prod_left_ae.and hψ_deriv_int.prod_left_ae).mono
            fun v ⟨hv1, hv2⟩ ↦ by rw [integral_neg, hibp v hv1 hv2, neg_neg]),
          integral_integral_swap (f := fun x v ↦ backwardTurnOp ν μ K φ x v * ψ x v) hRt,
          ← integral_add hφ_deriv_int.integral_prod_right hRt.integral_prod_right]
        refine integral_congr_ae ((hφ_deriv_int.prod_left_ae.and hRt.prod_left_ae).mono
          fun v ⟨h1, h2⟩ ↦ ?_); dsimp only at h1 h2 ⊢; rw [← integral_add h1 h2]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [backwardTransportGen_apply]; ring)

/-- **Full `L²(Ω × V)` formal adjointness on `Set.Icc a b`**: under `φ = 0 ∨ ψ = 0` on
`frontier (Set.Icc a b)`, `∫ x in Icc a b, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν =
  ∫ v, ∫ x in Icc a b, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν`. -/
theorem integral_Icc_integral_mul_forwardTransportGen_eq {a b : Euc} (hle : a ≤ b)
    {ν : Measure Euc} [SFinite ν] (μ : ℝ) (K : Euc → Euc → Euc → ℝ) {φ ψ : Euc → Euc → ℝ}
    (hφc : ∀ v, ContinuousOn (fun x ↦ φ x v) (Set.Icc a b))
    (hψc : ∀ v, ContinuousOn (fun x ↦ ψ x v) (Set.Icc a b))
    (hφd : ∀ v, ∀ x ∈ interior (Set.Icc a b), DifferentiableAt ℝ (fun y ↦ φ y v) x)
    (hψd : ∀ v, ∀ x ∈ interior (Set.Icc a b), DifferentiableAt ℝ (fun y ↦ ψ y v) x)
    (hbdy : ∀ x ∈ frontier (Set.Icc a b), ∀ v, φ x v = 0 ∨ ψ x v = 0)
    (hφ_deriv_int : Integrable (fun p : Euc × Euc ↦ fderiv ℝ (fun y ↦ φ y p.2) p.1 p.2 *
      ψ p.1 p.2) ((volume.restrict (Set.Icc a b)).prod ν))
    (hψ_deriv_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 *
      fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2) ((volume.restrict (Set.Icc a b)).prod ν))
    (hφψ_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 * ψ p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod ν))
    (hker_int : Integrable (fun q : Euc × Euc × Euc ↦ φ q.1 q.2.1 * K q.1 q.2.1 q.2.2 *
      ψ q.1 q.2.2) ((volume.restrict (Set.Icc a b)).prod (ν.prod ν))) :
    ∫ x in Set.Icc a b, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν =
      ∫ v, ∫ x in Set.Icc a b, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν :=
  integral_mul_forwardTransportGen_eq_of_ibp μ K
    (fun v hv1 hv2 ↦ integral_Icc_mul_fderiv_eq_neg hle v (hφc v) (hψc v) (hφd v) (hψd v)
      hv1 hv2 (fun x hx ↦ hbdy x hx v)) hφ_deriv_int hψ_deriv_int hφψ_int hker_int

/-- **Full `L²(Ω × V)` formal adjointness on a bounded open domain `Ω`**: under `φ = 0 ∨ ψ = 0`
on `frontier Ω`, `∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν =
  ∫ v, ∫ x in Ω, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν`. -/
theorem integral_integral_mul_forwardTransportGen_eq {Ω : Set Euc} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {ν : Measure Euc} [SFinite ν] (μ : ℝ)
    (K : Euc → Euc → Euc → ℝ) {φ ψ : Euc → Euc → ℝ}
    (hφc : ∀ v, ContinuousOn (fun x ↦ φ x v) (closure Ω))
    (hψc : ∀ v, ContinuousOn (fun x ↦ ψ x v) (closure Ω))
    (hφd : ∀ v, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ φ y v) x)
    (hψd : ∀ v, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ ψ y v) x)
    (hbdy : ∀ x ∈ frontier Ω, ∀ v, φ x v = 0 ∨ ψ x v = 0)
    (hφ_deriv_int : Integrable (fun p : Euc × Euc ↦ fderiv ℝ (fun y ↦ φ y p.2) p.1 p.2 *
      ψ p.1 p.2) ((volume.restrict Ω).prod ν))
    (hψ_deriv_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 *
      fderiv ℝ (fun y ↦ ψ y p.2) p.1 p.2) ((volume.restrict Ω).prod ν))
    (hφψ_int : Integrable (fun p : Euc × Euc ↦ φ p.1 p.2 * ψ p.1 p.2)
      ((volume.restrict Ω).prod ν))
    (hker_int : Integrable (fun q : Euc × Euc × Euc ↦ φ q.1 q.2.1 * K q.1 q.2.1 q.2.2 *
      ψ q.1 q.2.2) ((volume.restrict Ω).prod (ν.prod ν))) :
    ∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν μ K ψ x v ∂ν =
      ∫ v, ∫ x in Ω, backwardTransportGen ν μ K φ x v * ψ x v ∂volume ∂ν :=
  integral_mul_forwardTransportGen_eq_of_ibp μ K
    (fun v hv1 hv2 ↦ integral_mul_fderiv_eq_neg hΩ_open hΩ_bdd v (hφc v) (hψc v) (hφd v) (hψd v)
      hv1 hv2 (fun x hx ↦ hbdy x hx v)) hφ_deriv_int hψ_deriv_int hφψ_int hker_int

/-- **Chapman–Kolmogorov generator transfer**: differentiating the Chapman–Kolmogorov
representation on a bounded open domain `Ω` transfers `forwardTransportGen` acting on
`p(x', v', t - τ | x, v)` to `backwardTransportGen` acting on `p(xBar, vBar, τ | x', v')`. -/
theorem chapmanKolmogorov_forward_eq_backward {Ω : Set Euc} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {ν : Measure Euc} [SFinite ν] (μ : ℝ)
    (K : Euc → Euc → Euc → ℝ) {p : Euc → Euc → ℝ → Euc → Euc → ℝ}
    {xBar vBar x v : Euc} {t τ : ℝ} {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hck : ∀ s ∈ V_t, p xBar vBar s x v =
      ∫ x' in Ω, ∫ v', p xBar vBar τ x' v' * p x' v' (s - τ) x v ∂ν)
    (hfwd : ∀ x' ∈ Ω, ∀ v', deriv (fun s ↦ p x' v' (s - τ) x v) t =
      forwardTransportGen ν μ K (fun y w ↦ p y w (t - τ) x v) x' v')
    (hp_t_int : ∀ s ∈ V_t, Integrable (fun q : Euc × Euc ↦ p xBar vBar τ q.1 q.2 *
      p q.1 q.2 (s - τ) x v) ((volume.restrict Ω).prod ν))
    (hdp_meas : AEStronglyMeasurable (fun q : Euc × Euc ↦ p xBar vBar τ q.1 q.2 *
      deriv (fun s ↦ p q.1 q.2 (s - τ) x v) t) ((volume.restrict Ω).prod ν))
    {b_t : Euc × Euc → ℝ} (hb_t_int : Integrable b_t ((volume.restrict Ω).prod ν))
    (hb_t : ∀ᵐ q ∂((volume.restrict Ω).prod ν), ∀ s ∈ V_t,
      ‖p xBar vBar τ q.1 q.2 * deriv (fun σ ↦ p q.1 q.2 (σ - τ) x v) s‖ ≤ b_t q)
    (hderiv_t : ∀ᵐ q ∂((volume.restrict Ω).prod ν), ∀ s ∈ V_t,
      DifferentiableAt ℝ (fun σ ↦ p q.1 q.2 (σ - τ) x v) s)
    (hφc : ∀ w, ContinuousOn (fun y ↦ p xBar vBar τ y w) (closure Ω))
    (hψc : ∀ w, ContinuousOn (fun y ↦ p y w (t - τ) x v) (closure Ω))
    (hφd : ∀ w, ∀ y ∈ Ω, DifferentiableAt ℝ (fun z ↦ p xBar vBar τ z w) y)
    (hψd : ∀ w, ∀ y ∈ Ω, DifferentiableAt ℝ (fun z ↦ p z w (t - τ) x v) y)
    (hbdy : ∀ y ∈ frontier Ω, ∀ w, p xBar vBar τ y w = 0 ∨ p y w (t - τ) x v = 0)
    (hφ_deriv_int : Integrable (fun q : Euc × Euc ↦ fderiv ℝ (fun z ↦ p xBar vBar τ z q.2)
      q.1 q.2 * p q.1 q.2 (t - τ) x v) ((volume.restrict Ω).prod ν))
    (hψ_deriv_int : Integrable (fun q : Euc × Euc ↦ p xBar vBar τ q.1 q.2 *
      fderiv ℝ (fun z ↦ p z q.2 (t - τ) x v) q.1 q.2) ((volume.restrict Ω).prod ν))
    (hker_int : Integrable (fun r : Euc × Euc × Euc ↦ p xBar vBar τ r.1 r.2.1 *
      K r.1 r.2.1 r.2.2 * p r.1 r.2.2 (t - τ) x v) ((volume.restrict Ω).prod (ν.prod ν))) :
    deriv (fun s ↦ p xBar vBar s x v) t =
      ∫ v', ∫ x' in Ω, backwardTransportGen ν μ K (fun y w ↦ p xBar vBar τ y w) x' v' *
        p x' v' (t - τ) x v ∂volume ∂ν := by
  let μΩ := volume.restrict Ω
  have : IsFiniteMeasure μΩ := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
  have hev : (fun s ↦ p xBar vBar s x v) =ᶠ[𝓝 t]
      fun s ↦ ∫ q, p xBar vBar τ q.1 q.2 * p q.1 q.2 (s - τ) x v ∂(μΩ.prod ν) :=
    eventually_of_mem hVt fun s hs ↦ by dsimp only; rw [hck s hs, MeasureTheory.integral_prod
      (fun q : Euc × Euc ↦ p xBar vBar τ q.1 q.2 * p q.1 q.2 (s - τ) x v) (hp_t_int s hs)]
  have hd := deriv_integral_of_dom hVt (eventually_of_mem hVt fun s hs ↦
      (hp_t_int s hs).aestronglyMeasurable) (hp_t_int t (mem_of_mem_nhds hVt)) hdp_meas
    hb_t_int hb_t (hderiv_t.mono fun q hq s hs ↦ (hq s hs).hasDerivAt.const_mul _)
  rw [hev.deriv_eq, hd.deriv, MeasureTheory.integral_prod (fun q : Euc × Euc ↦
      p xBar vBar τ q.1 q.2 * deriv (fun s ↦ p q.1 q.2 (s - τ) x v) t) (hb_t_int.mono' hdp_meas
      (hb_t.mono fun _ hq ↦ hq t (mem_of_mem_nhds hVt))),
    ← integral_integral_mul_forwardTransportGen_eq hΩ_open hΩ_bdd μ K hφc hψc hφd hψd hbdy
      hφ_deriv_int hψ_deriv_int (hp_t_int t (mem_of_mem_nhds hVt)) hker_int]
  exact setIntegral_congr_fun hΩ_open.measurableSet fun x' hx' ↦
    integral_congr_ae (ae_of_all _ fun v' ↦ by dsimp only; rw [hfwd x' hx' v'])
end BoxIntegrationByParts
end OperatorsAndAdjoint

/-! ### 2. Survival Probability, Flux, MFPT `Θ`, and Higher Moments `Θ_m` -/
section SurvivalAndMoments
section VelAvg
variable {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Velocity-space average `|V|⁻¹ ∫_V f(v) dν(v)`. -/
@[expose] def velAvg (ν : Measure V) (f : V → F) : F := (ν.real Set.univ)⁻¹ • ∫ v, f v ∂ν
theorem velAvg_def (ν : Measure V) (f : V → F) : velAvg ν f = (ν.real Set.univ)⁻¹ • ∫ v, f v ∂ν :=
  rfl
@[simp, grind =] theorem velAvg_apply (ν : Measure V) (f : V → F) :
    velAvg ν f = (ν.real Set.univ)⁻¹ • ∫ v, f v ∂ν := rfl
/-- Velocity average of a constant function on a finite positive measure space. -/
theorem velAvg_const [CompleteSpace F] {ν : Measure V} (hν : 0 < ν.real Set.univ) (c : F) :
    velAvg ν (fun _ ↦ c) = c := by rw [velAvg_apply, integral_const, smul_smul,
  inv_mul_cancel₀ hν.ne', one_smul]
end VelAvg
section ProbAndSurvival
variable {E V : Type*}
/-- Survival probability `s(x, v, t) = ∫_V ∫_Ω p(x̄, v̄, t | x, v) dx̄ dv̄`. -/
@[expose] def survivalProb [MeasurableSpace E] [MeasurableSpace V] (μΩ : Measure E) (ν : Measure V)
    (p : E → V → ℝ → E → V → ℝ) (x : E) (v : V) (t : ℝ) : ℝ :=
  ∫ vBar, ∫ xBar, p xBar vBar t x v ∂μΩ ∂ν
theorem survivalProb_def [MeasurableSpace E] [MeasurableSpace V] (μΩ : Measure E) (ν : Measure V)
    (p : E → V → ℝ → E → V → ℝ) (x : E) (v : V) (t : ℝ) :
    survivalProb μΩ ν p x v t = ∫ vBar, ∫ xBar, p xBar vBar t x v ∂μΩ ∂ν := rfl
@[simp, grind =] theorem survivalProb_apply [MeasurableSpace E] [MeasurableSpace V]
    (μΩ : Measure E) (ν : Measure V) (p : E → V → ℝ → E → V → ℝ) (x : E) (v : V) (t : ℝ) :
    survivalProb μΩ ν p x v t = ∫ vBar, ∫ xBar, p xBar vBar t x v ∂μΩ ∂ν := rfl
/-- Probability flux `j(x, v, t) = v s(x, v, t)`. -/
@[expose] def probFlux [SMul ℝ E] (s : E → E → ℝ → ℝ) (x v : E) (t : ℝ) : E := s x v t • v
theorem probFlux_def [SMul ℝ E] (s : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    probFlux s x v t = s x v t • v := rfl
@[simp, grind =] theorem probFlux_apply [SMul ℝ E] (s : E → E → ℝ → ℝ) (x v : E) (t : ℝ) :
    probFlux s x v t = s x v t • v := rfl
/-- Equivalence `v s(x, v, t) = ∫_V ∫_Ω v p(x̄, v̄, t | x, v) dx̄ dv̄`. -/
theorem probFlux_survivalProb_eq_integral [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μΩ ν : Measure E) (p : E → E → ℝ → E → E → ℝ)
    (x v : E) (t : ℝ) : probFlux (survivalProb μΩ ν p) x v t =
      ∫ vBar, ∫ xBar, p xBar vBar t x v • v ∂μΩ ∂ν := by
  rw [probFlux_apply, survivalProb_apply]; simp_rw [integral_smul_const]
/-- Marginal survival probability `S(x, t) = |V|⁻¹ ∫_V s(x, v, t) dv`. -/
def marginalSurvival [MeasurableSpace V] (ν : Measure V) (s : E → V → ℝ → ℝ) (x : E) (t : ℝ) :
    ℝ := velAvg ν (fun v ↦ s x v t)
theorem marginalSurvival_def [MeasurableSpace V] (ν : Measure V) (s : E → V → ℝ → ℝ) (x : E)
    (t : ℝ) : marginalSurvival ν s x t = velAvg ν (fun v ↦ s x v t) := by rw [marginalSurvival]
@[simp, grind =] theorem marginalSurvival_apply [MeasurableSpace V] (ν : Measure V)
    (s : E → V → ℝ → ℝ) (x : E) (t : ℝ) : marginalSurvival ν s x t =
      (ν.real Set.univ)⁻¹ * ∫ v, s x v t ∂ν := by
  rw [marginalSurvival_def, velAvg_apply, smul_eq_mul]
/-- Initial condition `S(x, 0) = 1` when `s(x, v, 0) = 1`. -/
theorem marginalSurvival_zero_eq_one [MeasurableSpace V] {ν : Measure V}
    (hν : 0 < ν.real Set.univ) {s : E → V → ℝ → ℝ} {x : E} (hs0 : ∀ v, s x v 0 = 1) :
    marginalSurvival ν s x 0 = 1 := by rw [marginalSurvival_def,
  show (fun v ↦ s x v 0) = fun _ ↦ (1 : ℝ) from funext hs0, velAvg_const hν]
/-- Marginal probability flux `J(x, t) = |V|⁻¹ ∫_V v s(x, v, t) dv`. -/
def marginalFlux [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] (ν : Measure E)
    (s : E → E → ℝ → ℝ) (x : E) (t : ℝ) : E := velAvg ν (fun v ↦ probFlux s x v t)
theorem marginalFlux_def [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (ν : Measure E) (s : E → E → ℝ → ℝ) (x : E) (t : ℝ) :
    marginalFlux ν s x t = velAvg ν (fun v ↦ probFlux s x v t) := by rw [marginalFlux]
@[simp, grind =] theorem marginalFlux_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (s : E → E → ℝ → ℝ) (x : E) (t : ℝ) :
    marginalFlux ν s x t = (ν.real Set.univ)⁻¹ • ∫ v, s x v t • v ∂ν := by
  rw [marginalFlux_def, velAvg_apply]; simp_rw [probFlux_apply]
/-- **Survival probability PDE**: integrating the Kolmogorov backward equation over `(x̄, v̄)`
yields `∂_t s(x, v, t) = A* s(x, v, t)`. -/
theorem deriv_survivalProb_eq_backwardTransportGen [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μΩ ν : Measure E} [SFinite μΩ] [SFinite ν] (μ : ℝ)
    (K : E → E → E → ℝ) {p : E → E → ℝ → E → E → ℝ} {x v : E} {t : ℝ} {U : Set E} (hU : U ∈ 𝓝 x)
    {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hpde : ∀ xBar vBar, deriv (fun τ ↦ p xBar vBar τ x v) t =
      backwardTransportGen ν μ K (fun y w ↦ p xBar vBar t y w) x v)
    (hp_t_int : ∀ τ ∈ V_t, Integrable (fun q : E × E ↦ p q.1 q.2 τ x v) (μΩ.prod ν))
    (hdp_meas : AEStronglyMeasurable
      (fun q : E × E ↦ deriv (fun τ ↦ p q.1 q.2 τ x v) t) (μΩ.prod ν))
    {b_t : E × E → ℝ} (hb_t_int : Integrable b_t (μΩ.prod ν))
    (hb_t : ∀ᵐ q ∂(μΩ.prod ν), ∀ τ ∈ V_t, ‖deriv (fun s ↦ p q.1 q.2 s x v) τ‖ ≤ b_t q)
    (hderiv_t : ∀ᵐ q ∂(μΩ.prod ν), ∀ τ ∈ V_t, DifferentiableAt ℝ (fun s ↦ p q.1 q.2 s x v) τ)
    (hp_x_int : ∀ y ∈ U, Integrable (fun q : E × E ↦ p q.1 q.2 t y v) (μΩ.prod ν))
    (hF'_meas : AEStronglyMeasurable (fun q : E × E ↦ fderiv ℝ (fun y ↦ p q.1 q.2 t y v) x)
      (μΩ.prod ν)) {b_x : E × E → ℝ} (hb_x_int : Integrable b_x (μΩ.prod ν))
    (hb_x : ∀ᵐ q ∂(μΩ.prod ν), ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ p q.1 q.2 t z v) y‖ ≤ b_x q)
    (hdiff_x : ∀ᵐ q ∂(μΩ.prod ν), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ p q.1 q.2 t z v) y)
    (hker_int : Integrable (fun r : (E × E) × E ↦ K x r.2 v * p r.1.1 r.1.2 t x r.2)
      ((μΩ.prod ν).prod ν)) :
    deriv (survivalProb μΩ ν p x v) t =
      backwardTransportGen ν μ K (fun y w ↦ survivalProb μΩ ν p y w t) x v := by
  have hxU := mem_of_mem_nhds hU; have htVt := mem_of_mem_nhds hVt
  have hev_t : survivalProb μΩ ν p x v =ᶠ[𝓝 t]
      fun τ ↦ ∫ q : E × E, p q.1 q.2 τ x v ∂(μΩ.prod ν) := eventually_of_mem hVt fun τ hτ ↦ by
    dsimp only; rw [survivalProb_apply, MeasureTheory.integral_prod_symm _ (hp_t_int τ hτ)]
  have hdt_eq : deriv (survivalProb μΩ ν p x v) t =
      ∫ q, deriv (fun τ ↦ p q.1 q.2 τ x v) t ∂(μΩ.prod ν) := by
    rw [hev_t.deriv_eq, (deriv_integral_of_dom hVt (eventually_of_mem hVt fun τ hτ ↦
      (hp_t_int τ hτ).aestronglyMeasurable) (hp_t_int t htVt) hdp_meas hb_t_int hb_t
      (hderiv_t.mono fun _ hq τ hτ ↦ (hq τ hτ).hasDerivAt)).deriv]
  have hev_x : (fun y ↦ survivalProb μΩ ν p y v t) =ᶠ[𝓝 x]
      fun y ↦ ∫ q : E × E, p q.1 q.2 t y v ∂(μΩ.prod ν) := eventually_of_mem hU fun y hy ↦ by
    dsimp only; rw [survivalProb_apply, MeasureTheory.integral_prod_symm _ (hp_x_int y hy)]
  have hdx_eq : fderiv ℝ (fun y ↦ survivalProb μΩ ν p y v t) x v =
      ∫ q, fderiv ℝ (fun y ↦ p q.1 q.2 t y v) x v ∂(μΩ.prod ν) := by
    rw [hev_x.fderiv_eq, fderiv_integral_apply_eq hU (eventually_of_mem hU fun y hy ↦
      (hp_x_int y hy).aestronglyMeasurable) (hp_x_int x hxU) hF'_meas hb_x_int hb_x hdiff_x v]
  have hker_swap : (∫ q, ∫ v', K x v' v * p q.1 q.2 t x v' ∂ν ∂(μΩ.prod ν)) =
      ∫ v', K x v' v * survivalProb μΩ ν p x v' t ∂ν := by
    rw [MeasureTheory.integral_integral_swap (f := fun (q : E × E) (v' : E) ↦
      K x v' v * p q.1 q.2 t x v') hker_int]
    refine integral_congr_ae (hker_int.prod_left_ae.mono fun v' hv' ↦ ?_); dsimp only at hv' ⊢
    by_cases hk : K x v' v = 0; · simp [hk]
    rw [integral_const_mul, survivalProb_apply, MeasureTheory.integral_prod_symm _
      ((hv'.const_mul (K x v' v)⁻¹).congr (ae_of_all _ fun q ↦ by simp [hk]))]
  have hF'v_int : Integrable (fun q : E × E ↦ fderiv ℝ (fun y ↦ p q.1 q.2 t y v) x v)
      (μΩ.prod ν) := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
    (hb_x_int.mono' hF'_meas (hb_x.mono fun _ hq ↦ hq x hxU))
  rw [hdt_eq, show (fun q : E × E ↦ deriv (fun τ ↦ p q.1 q.2 τ x v) t) = fun q ↦
      fderiv ℝ (fun y ↦ p q.1 q.2 t y v) x v + ((-μ) * p q.1 q.2 t x v +
        μ * ∫ v', K x v' v * p q.1 q.2 t x v' ∂ν) from funext fun q ↦ by
      rw [hpde q.1 q.2, backwardTransportGen_apply, backwardTurnOp_apply],
    integral_add3 hF'v_int ((hp_t_int t htVt).const_mul (-μ))
      (hker_int.integral_prod_left.const_mul μ), integral_const_mul, integral_const_mul, hker_swap,
    ← hdx_eq, MeasureTheory.integral_prod_symm _ (hp_t_int t htVt),
    ← survivalProb_apply, backwardTransportGen_apply, backwardTurnOp_apply]
/-- Velocity-resolved MFPT `Θ(x, v) = ∫_0^∞ s(x, v, t) dt`. -/
def meanFirstPassageTime (s : E → V → ℝ → ℝ) (x : E) (v : V) : ℝ := ∫ t in Ioi (0 : ℝ), s x v t
theorem meanFirstPassageTime_def (s : E → V → ℝ → ℝ) (x : E) (v : V) :
    meanFirstPassageTime s x v = ∫ t in Ioi (0 : ℝ), s x v t := by rw [meanFirstPassageTime]
@[simp, grind =] theorem meanFirstPassageTime_apply (s : E → V → ℝ → ℝ) (x : E) (v : V) :
    meanFirstPassageTime s x v = ∫ t in Ioi (0 : ℝ), s x v t := by rw [meanFirstPassageTime]
/-- Marginal mean first passage time `T(x) = |V|⁻¹ ∫_V Θ(x, v) dv`. -/
def marginalMFPT [MeasurableSpace V] (ν : Measure V) (Θ : E → V → ℝ) (x : E) : ℝ := velAvg ν (Θ x)
theorem marginalMFPT_def [MeasurableSpace V] (ν : Measure V) (Θ : E → V → ℝ) (x : E) :
    marginalMFPT ν Θ x = velAvg ν (Θ x) := by rw [marginalMFPT]
@[simp, grind =] theorem marginalMFPT_apply [MeasurableSpace V] (ν : Measure V) (Θ : E → V → ℝ)
    (x : E) : marginalMFPT ν Θ x = (ν.real Set.univ)⁻¹ * ∫ v, Θ x v ∂ν := by
  rw [marginalMFPT_def, velAvg_apply, smul_eq_mul]
/-- Equivalence `T(x) = |V|⁻¹ ∫_V Θ(x, v) dv = ∫_0^∞ S(x, t) dt`. -/
theorem marginalMFPT_eq_integral_marginalSurvival [MeasurableSpace V] (ν : Measure V) [SFinite ν]
    {s : E → V → ℝ → ℝ} {x : E}
    (hs_int : Integrable (fun p : ℝ × V ↦ s x p.2 p.1) ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    marginalMFPT ν (meanFirstPassageTime s) x = ∫ t in Ioi (0 : ℝ), marginalSurvival ν s x t := by
  rw [marginalMFPT_apply]; simp_rw [meanFirstPassageTime_apply, marginalSurvival_apply,
    integral_const_mul]; rw [← MeasureTheory.integral_integral_swap (f := fun t v ↦ s x v t) hs_int]
/-- Integration-by-parts formula `-∫_0^∞ t S_t(x, t) dt = ∫_0^∞ S(x, t) dt`. -/
theorem marginalMFPT_eq_neg_integral_mul_deriv [MeasurableSpace V] (ν : Measure V)
    {s : E → V → ℝ → ℝ} {x : E} (hcont : ContinuousWithinAt (marginalSurvival ν s x) (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (marginalSurvival ν s x) (deriv (marginalSurvival ν s x) t) t)
    (hint_d : IntegrableOn (fun t ↦ t * deriv (marginalSurvival ν s x) t) (Ioi (0 : ℝ)))
    (hint_s : IntegrableOn (marginalSurvival ν s x) (Ioi (0 : ℝ)))
    (htop : Tendsto (fun t ↦ t * marginalSurvival ν s x t) atTop (𝓝 0)) :
    -∫ t in Ioi (0 : ℝ), t * deriv (marginalSurvival ν s x) t =
      ∫ t in Ioi (0 : ℝ), marginalSurvival ν s x t := by
  have hs0 : Tendsto (fun t ↦ t * marginalSurvival ν s x t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0
      Ioi_subset_Ici_self)).mul (hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  rw [MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (fun t _ ↦ hasDerivAt_id' t) hderiv
    hint_d (hint_s.congr (ae_of_all _ fun t ↦ (one_mul _).symm)) hs0 htop]; simp
/-- Higher exit-time moments `Θ_m(x, v) := -∫_0^∞ t^m s_t(x, v, t) dt`. -/
@[expose] def survivalMoment (m : ℕ) (s : E → V → ℝ → ℝ) (x : E) (v : V) : ℝ :=
  -∫ t in Ioi (0 : ℝ), t ^ m * deriv (s x v) t
theorem survivalMoment_def (m : ℕ) (s : E → V → ℝ → ℝ) (x : E) (v : V) :
    survivalMoment m s x v = -∫ t in Ioi (0 : ℝ), t ^ m * deriv (s x v) t := rfl
@[simp, grind =] theorem survivalMoment_apply (m : ℕ) (s : E → V → ℝ → ℝ) (x : E) (v : V) :
    survivalMoment m s x v = -∫ t in Ioi (0 : ℝ), t ^ m * deriv (s x v) t := rfl
/-- Zeroth exit-time moment equals total probability `Θ_0(x, v) = 1`. -/
theorem survivalMoment_zero_eq_one {s : E → V → ℝ → ℝ} {x : E} {v : V} (hs0 : s x v 0 = 1)
    (hcont : ContinuousWithinAt (s x v) (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s x v) (deriv (s x v) t) t)
    (hint : IntegrableOn (deriv (s x v)) (Ioi (0 : ℝ))) (htop : Tendsto (s x v) atTop (𝓝 0)) :
    survivalMoment 0 s x v = 1 := by
  rw [survivalMoment_apply]; simp_rw [pow_zero, one_mul]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop, hs0]; ring
/-- Integration-by-parts formula `Θ_m(x, v) = m ∫_0^∞ t^{m - 1} s(x, v, t) dt` for `1 ≤ m`. -/
theorem survivalMoment_eq_mul_integral {m : ℕ} (hm : 1 ≤ m) {s : E → V → ℝ → ℝ} {x : E} {v : V}
    (hcont : ContinuousWithinAt (s x v) (Ici 0) 0)
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s x v) (deriv (s x v) t) t)
    (hint_d : IntegrableOn (fun t ↦ t ^ m * deriv (s x v) t) (Ioi (0 : ℝ)))
    (hint_s : IntegrableOn (fun t ↦ (m : ℝ) * t ^ (m - 1) * s x v t) (Ioi (0 : ℝ)))
    (htop : Tendsto (fun t ↦ t ^ m * s x v t) atTop (𝓝 0)) :
    survivalMoment m s x v = (m : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * s x v t := by
  have hs0_lim : Tendsto (fun t ↦ t ^ m * s x v t) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : m ≠ 0)] using ((by fun_prop : Continuous
      (fun t : ℝ ↦ t ^ m)).continuousWithinAt.tendsto.mono_left (nhdsWithin_mono 0
      Ioi_subset_Ici_self)).mul (hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  rw [survivalMoment_apply, MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hasDerivAt_pow m t) hderiv hint_d hint_s hs0_lim htop, show
    (fun t : ℝ ↦ (m : ℝ) * t ^ (m - 1) * s x v t) = fun t ↦ (m : ℝ) * (t ^ (m - 1) * s x v t)
      from funext fun _ ↦ by ring]; simp only [neg_zero, zero_sub, neg_neg, integral_const_mul]
/-- First exit-time moment equals the MFPT: `Θ₁(x, v) = Θ(x, v)`. -/
theorem survivalMoment_one_eq_meanFirstPassageTime {s : E → V → ℝ → ℝ} {x : E} {v : V}
    (hcont : ContinuousWithinAt (s x v) (Ici 0) 0) (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s x v)
      (deriv (s x v) t) t) (hint_d : IntegrableOn (fun t ↦ t * deriv (s x v) t) (Ioi (0 : ℝ)))
    (hint_s : IntegrableOn (s x v) (Ioi (0 : ℝ))) (htop : Tendsto (fun t ↦ t * s x v t)
      atTop (𝓝 0)) : survivalMoment 1 s x v = meanFirstPassageTime s x v := by
  simpa using survivalMoment_eq_mul_integral (m := 1) le_rfl hcont hderiv (by simpa using hint_d)
    (by simpa using hint_s) (by simpa using htop)
end ProbAndSurvival
section MomentPDEs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {ν : Measure E} [SFinite ν]

private lemma backwardTransportGen_Ioi_pow (μ : ℝ) (K : E → E → E → ℝ) (k : ℕ)
    {s : E → E → ℝ → ℝ} {x v : E} {U : Set E} (hU : U ∈ 𝓝 x)
    (hpde : ∀ t ∈ Ioi (0 : ℝ), deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hs_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t : ℝ ↦ t ^ k * s y v t)
      (volume.restrict (Ioi (0 : ℝ))))
    (hs_int : IntegrableOn (fun t : ℝ ↦ t ^ k * s x v t) (Ioi (0 : ℝ)))
    (hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ k • fderiv ℝ (fun z ↦ s z v t) x)
      (volume.restrict (Ioi (0 : ℝ))))
    {bound : ℝ → ℝ} (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖t ^ k • fderiv ℝ (fun z ↦ s z v t) y‖ ≤ bound t)
    (hdiff_x : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y)
    (hker_int : Integrable (fun p : ℝ × E ↦ p.1 ^ k * (K x p.2 v * s x p.2 p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    backwardTransportGen ν μ K (fun y z ↦ ∫ t in Ioi (0 : ℝ), t ^ k * s y z t) x v =
      ∫ t in Ioi (0 : ℝ), t ^ k * deriv (s x v) t := by
  have hF'_int := hbound_int.mono' hF'_meas (hbound.mono fun _ ht ↦ ht x (mem_of_mem_nhds hU))
  have hadv : fderiv ℝ (fun y ↦ ∫ t in Ioi (0 : ℝ), t ^ k * s y v t) x v =
      ∫ t in Ioi (0 : ℝ), t ^ k * fderiv ℝ (fun z ↦ s z v t) x v := by
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun y (t : ℝ) ↦ t ^ k • fderiv ℝ (fun z ↦ s z v t) y) hU hs_meas hs_int hF'_meas
      hbound hbound_int (hdiff_x.mono fun t ht y hy ↦ by
        simpa only [fderiv_const_mul_eq] using ((ht y hy).const_mul (t ^ k)).hasFDerivAt)
    simpa using (hd.fderiv ▸ ContinuousLinearMap.integral_apply hF'_int v)
  have hker_swap : (∫ t in Ioi (0 : ℝ), t ^ k * ∫ v', K x v' v * s x v' t ∂ν) =
      ∫ v', K x v' v * (∫ t in Ioi (0 : ℝ), t ^ k * s x v' t) ∂ν := by
    rw [show (fun t : ℝ ↦ t ^ k * ∫ v', K x v' v * s x v' t ∂ν) = fun t ↦
        ∫ v', t ^ k * (K x v' v * s x v' t) ∂ν from funext fun _ ↦ (integral_const_mul _ _).symm,
      MeasureTheory.integral_integral_swap (f := fun t v' ↦ t ^ k * (K x v' v * s x v' t)) hker_int]
    exact integral_congr_ae (ae_of_all _ fun v' ↦ by dsimp only; rw [show (fun t : ℝ ↦ t ^ k *
      (K x v' v * s x v' t)) = fun t ↦ K x v' v * (t ^ k * s x v' t) from funext fun _ ↦ by ring,
      integral_const_mul])
  have hF'_v : Integrable (fun t : ℝ ↦ t ^ k * fderiv ℝ (fun z ↦ s z v t) x v)
      (volume.restrict (Ioi (0 : ℝ))) := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hF'_int
  have hker_t : Integrable (fun t : ℝ ↦ μ * (t ^ k * ∫ v', K x v' v * s x v' t ∂ν))
      (volume.restrict (Ioi (0 : ℝ))) := (hker_int.integral_prod_left.congr (ae_of_all _ fun _ ↦
    by dsimp only; rw [← integral_const_mul])).const_mul μ
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      dsimp only; rw [hpde t ht, backwardTransportGen_apply, backwardTurnOp_apply]; ring :
      (fun t : ℝ ↦ t ^ k * deriv (s x v) t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦
        t ^ k * fderiv ℝ (fun z ↦ s z v t) x v + (-μ * (t ^ k * s x v t) +
          μ * (t ^ k * ∫ v', K x v' v * s x v' t ∂ν))),
    integral_add3 hF'_v (hs_int.const_mul (-μ)) hker_t, integral_const_mul, integral_const_mul,
    hker_swap, ← hadv, backwardTransportGen_apply, backwardTurnOp_apply]
/-- **Kinetic MFPT PDE**: `A* Θ(x, v) = -1` for `Θ = meanFirstPassageTime s`. -/
theorem backwardTransportGen_meanFirstPassageTime_eq (μ : ℝ) (K : E → E → E → ℝ)
    {s : E → E → ℝ → ℝ} {x v : E} {U : Set E} (hU : U ∈ 𝓝 x)
    (hpde : ∀ t ∈ Ioi (0 : ℝ), deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hs0 : s x v 0 = 1) (hcont : ContinuousWithinAt (s x v) (Ici 0) 0)
    (hderiv_t : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s x v) (deriv (s x v) t) t)
    (htop : Tendsto (s x v) atTop (𝓝 0)) (hderiv_t_int : IntegrableOn (deriv (s x v)) (Ioi (0 : ℝ)))
    (hs_t_int : IntegrableOn (s x v) (Ioi (0 : ℝ)))
    (hs_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (s y v) (volume.restrict (Ioi (0 : ℝ))))
    (hF'_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ s z v t) x)
      (volume.restrict (Ioi (0 : ℝ)))) {bound : ℝ → ℝ}
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ))) (hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ s z v t) y‖ ≤ bound t)
    (hdiff_x : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y)
    (hker_int : Integrable (fun p : ℝ × E ↦ K x p.2 v * s x p.2 p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    backwardTransportGen ν μ K (meanFirstPassageTime s) x v = -1 := by
  have haux := backwardTransportGen_Ioi_pow (ν := ν) μ K 0 hU hpde (by simpa using hs_meas)
    (by simpa using hs_t_int) (by simpa using hF'_meas) hbound_int (by simpa using hbound)
    hdiff_x (by simpa using hker_int); simp only [pow_zero, one_mul] at haux
  rw [show meanFirstPassageTime s = fun y z ↦ ∫ t in Ioi (0 : ℝ), s y z t from
    funext fun _ ↦ funext fun _ ↦ meanFirstPassageTime_def _ _ _, haux,
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv_t hderiv_t_int htop, hs0]; ring
/-- **Higher-moment PDE**: `A* Θ_m(x, v) = -m Θ_{m-1}(x, v)` (`1 ≤ m`). -/
theorem backwardTransportGen_survivalMoment_eq (μ : ℝ) (K : E → E → E → ℝ) {m : ℕ} (hm : 1 ≤ m)
    {s : E → E → ℝ → ℝ} {x v : E} {U : Set E} (hU : U ∈ 𝓝 x)
    (hpde : ∀ t ∈ Ioi (0 : ℝ), deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hcont_all : ∀ y ∈ U, ∀ w, ContinuousWithinAt (s y w) (Ici 0) 0)
    (hderiv_all : ∀ y ∈ U, ∀ w, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s y w) (deriv (s y w) t) t)
    (hint_d_all : ∀ y ∈ U, ∀ w, IntegrableOn (fun t ↦ t ^ m * deriv (s y w) t) (Ioi (0 : ℝ)))
    (hint_s_all : ∀ y ∈ U, ∀ w,
      IntegrableOn (fun t ↦ (m : ℝ) * t ^ (m - 1) * s y w t) (Ioi (0 : ℝ)))
    (htop_all : ∀ y ∈ U, ∀ w, Tendsto (fun t ↦ t ^ m * s y w t) atTop (𝓝 0))
    (hs_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ t ^ (m - 1) * s y v t)
      (volume.restrict (Ioi (0 : ℝ))))
    (hF'_meas : AEStronglyMeasurable (fun t ↦ t ^ (m - 1) • fderiv ℝ (fun z ↦ s z v t) x)
      (volume.restrict (Ioi (0 : ℝ)))) {bound : ℝ → ℝ}
    (hbound_int : IntegrableOn bound (Ioi (0 : ℝ)))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖t ^ (m - 1) • fderiv ℝ (fun z ↦ s z v t) y‖ ≤ bound t)
    (hdiff_x : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y)
    (hker_int : Integrable (fun p : ℝ × E ↦ p.1 ^ (m - 1) * (K x p.2 v * s x p.2 p.1))
      ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    backwardTransportGen ν μ K (survivalMoment m s) x v =
      -((m : ℝ) * survivalMoment (m - 1) s x v) := by
  let w : E → E → ℝ := fun y z ↦ ∫ t in Ioi (0 : ℝ), t ^ (m - 1) * s y z t
  have hxU := mem_of_mem_nhds hU
  have hmom_eq : ∀ y ∈ U, ∀ z, survivalMoment m s y z = (m : ℝ) * w y z := fun y hy z ↦
    survivalMoment_eq_mul_integral hm (hcont_all y hy z) (hderiv_all y hy z) (hint_d_all y hy z)
      (hint_s_all y hy z) (htop_all y hy z)
  have hback_scale : backwardTransportGen ν μ K (survivalMoment m s) x v =
      (m : ℝ) * backwardTransportGen ν μ K w x v := by
    rw [backwardTransportGen_apply, backwardTransportGen_apply, backwardTurnOp_apply,
      backwardTurnOp_apply, Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU fun y hy ↦
        hmom_eq y hy v), fderiv_const_mul_eq, smul_apply, smul_eq_mul, hmom_eq x hxU v,
      show (fun v' ↦ K x v' v * survivalMoment m s x v') = fun v' ↦
        (m : ℝ) * (K x v' v * w x v') from funext fun v' ↦ by rw [hmom_eq x hxU v']; ring,
      integral_const_mul]; ring
  have hw_s_int : IntegrableOn (fun t ↦ t ^ (m - 1) * s x v t) (Ioi (0 : ℝ)) := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ((hint_s_all x hxU v).const_mul (m : ℝ)⁻¹).congr (ae_of_all _ fun t ↦ by
      dsimp only; field_simp)
  rw [hback_scale, backwardTransportGen_Ioi_pow (ν := ν) μ K (m - 1) hU hpde hs_meas hw_s_int
    hF'_meas hbound_int hbound hdiff_x hker_int, survivalMoment_apply]; ring
end MomentPDEs
end SurvivalAndMoments
/-! ### 3. Isotropic Diffusive MFPT (Eqs. (29)–(37)) -/
section DiffusiveMFPT
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)
/-- Spatial divergence `∇ · J(x) = tr (D J x)` of a vector field on `EuclideanSpace ℝ (Fin n)`. -/
def vectorDiv (J : Euc → Euc) (x : Euc) : ℝ := LinearMap.trace ℝ Euc (fderiv ℝ J x : Euc →ₗ[ℝ] Euc)
theorem vectorDiv_def (J : Euc → Euc) (x : Euc) :
    vectorDiv J x = LinearMap.trace ℝ Euc (fderiv ℝ J x : Euc →ₗ[ℝ] Euc) := by rw [vectorDiv]
@[simp, grind =] theorem vectorDiv_apply (J : Euc → Euc) (x : Euc) :
    vectorDiv J x = ∑ i : Fin n, fderiv ℝ J x (EuclideanSpace.single i 1) i := by classical
  let b := EuclideanSpace.basisFun (Fin n) ℝ; rw [vectorDiv_def, LinearMap.trace_eq_matrix_trace
    ℝ b.toBasis, Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply]
/-- Row-wise divergence `(∇ · M)(x)_i = ∑_j ∂_{x_j} M_{ij}(x)` of a matrix field. -/
@[expose] def tensorDiv (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) : Euc :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.single j 1)
theorem tensorDiv_def (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) : tensorDiv M x =
    WithLp.toLp 2 fun i ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.single j 1) :=
  rfl
@[simp, grind =] theorem tensorDiv_apply (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc)
    (i : Fin n) : tensorDiv M x i =
      ∑ j : Fin n, fderiv ℝ (fun y ↦ M y i j) x (EuclideanSpace.single j 1) := rfl
/-- Double divergence `∇ ⊗ ∇ : M(x) = ∇ · (∇ · M)(x)`. -/
def doubleDivTensor (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) : ℝ := vectorDiv (tensorDiv M) x
theorem doubleDivTensor_def (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) :
    doubleDivTensor M x = vectorDiv (tensorDiv M) x := by rw [doubleDivTensor]
@[simp, grind =] theorem doubleDivTensor_apply (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) :
    doubleDivTensor M x = ∑ i : Fin n, fderiv ℝ (tensorDiv M) x (EuclideanSpace.single i 1) i := by
  rw [doubleDivTensor_def, vectorDiv_apply]
/-- Double contraction `D : ∇ ⊗ ∇ T(x) = ∑_{i, j} D_{ij} ∂_{x_i} ∂_{x_j} T(x)`. -/
@[expose] def doubleContractionHessian (D : Matrix (Fin n) (Fin n) ℝ) (T : Euc → ℝ) (x : Euc) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    D i j * fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem doubleContractionHessian_def (D : Matrix (Fin n) (Fin n) ℝ) (T : Euc → ℝ) (x : Euc) :
    doubleContractionHessian D T x = ∑ i : Fin n, ∑ j : Fin n, D i j *
      fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
@[simp, grind =] theorem doubleContractionHessian_apply (D : Matrix (Fin n) (Fin n) ℝ)
    (T : Euc → ℝ) (x : Euc) : doubleContractionHessian D T x = ∑ i : Fin n, ∑ j : Fin n,
      D i j * fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
/-- Bridge in 2D to `PolarRadialMFPT.anisotropicMFPTOp`. -/
theorem doubleContractionHessian_eq_anisotropicMFPTOp
    (D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (T : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : doubleContractionHessian (D x) T x =
      anisotropicMFPTOp D T x := by rw [doubleContractionHessian_def, anisotropicMFPTOp_apply]

/-- Contraction of `1` with the Hessian equals the Laplacian `I : ∇ ⊗ ∇ T = Δ T`. -/
@[grind =] theorem doubleContractionHessian_one_eq_laplacian (T : Euc → ℝ) (x : Euc) :
    doubleContractionHessian (1 : Matrix (Fin n) (Fin n) ℝ) T x = Δ T x := by
  rw [doubleContractionHessian_def,
    laplacian_eq_iteratedFDeriv_orthonormalBasis T (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [Matrix.one_apply, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]

/-- Contraction of `v ⊗ v` with the Hessian equals `fderiv ℝ (fderiv ℝ T) x v v`. -/
theorem doubleContractionHessian_vecOuter (v : Euc) (T : Euc → ℝ) (x : Euc) :
    doubleContractionHessian (Matrix.of fun i j ↦ v i * v j) T x = fderiv ℝ (fderiv ℝ T) x v v := by
  set H := fderiv ℝ (fderiv ℝ T) x
  have hsum (L : Euc →L[ℝ] ℝ) : ∑ i : Fin n, v i * L (EuclideanSpace.single i 1) = L v := by
    conv_rhs => rw [euclideanSpace_eq_sum_smul_single v]; simp only [map_sum, map_smul, smul_eq_mul]
  rw [doubleContractionHessian_def]
  change ∑ i : Fin n, ∑ j : Fin n,
    (v i * v j) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = H v v
  have hrows : ∀ i : Fin n, ∑ j : Fin n,
      (v i * v j) * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        v i * H (EuclideanSpace.single i 1) v := fun i ↦ by
    rw [← hsum (H (EuclideanSpace.single i 1)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hrows]; exact hsum (H.flip v)

/-- Scalar homogeneity of `doubleContractionHessian`. -/
theorem doubleContractionHessian_smul (c : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (T : Euc → ℝ)
    (x : Euc) : doubleContractionHessian (c • D) T x = c * doubleContractionHessian D T x := by
  simp only [doubleContractionHessian_def, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]

/-- Integral of `g(v) (v ⊗ v : ∇ ⊗ ∇ T(x))` equals `doubleContractionHessian` against the
second-moment matrix `∫ v, v_i v_j g(v) dν`. -/
theorem integral_mul_hessian_eq_doubleContraction {ν : Measure Euc} {g : Euc → ℝ} (T : Euc → ℝ)
    (x : Euc) (hint : ∀ i j : Fin n, Integrable (fun v : Euc ↦ v i * v j * g v) ν) :
    ∫ v, g v * fderiv ℝ (fderiv ℝ T) x v v ∂ν =
      doubleContractionHessian (Matrix.of fun i j ↦ ∫ v, v i * v j * g v ∂ν) T x := by
  have hint_t : ∀ i j : Fin n, Integrable (fun v : Euc ↦ (v i * v j * g v) *
      fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ν :=
    fun i j ↦ (hint i j).mul_const _
  rw [show (fun v : Euc ↦ g v * fderiv ℝ (fderiv ℝ T) x v v) = fun v ↦ ∑ i : Fin n, ∑ j : Fin n,
      (v i * v j * g v) * fderiv ℝ (fderiv ℝ T) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) from funext fun v ↦ by
        rw [← doubleContractionHessian_vecOuter v T x, doubleContractionHessian_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.of_apply]; ring,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_t i j]
  simp_rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_t _ j, integral_mul_const]
  rw [doubleContractionHessian_def]; simp [Matrix.of_apply]

/-- Evenness and unit integral properties of `K*` under `IsDiffusiveTurnKernel`. -/
theorem adjointTurnKernel_of_isDiffusiveTurnKernel {X V : Type*} [MeasurableSpace V] [Neg V]
    {ν : Measure V} {K : X → V → V → ℝ} (hK : IsDiffusiveTurnKernel ν K) :
    (∀ x v v', adjointTurnKernel K x (-v) v' = adjointTurnKernel K x v v') ∧
      (∀ x v', ∫ v, adjointTurnKernel K x v v' ∂ν = 1) := by
  rw [isDiffusiveTurnKernel_iff] at hK; exact ⟨fun x v v' ↦ (hK.2.1 x v' v).symm, hK.2.2⟩

/-- Under `IsDiffusiveTurnKernel` on a symmetric measure, `∫ v, K*(x, v, v') • v dν = 0`. -/
theorem integral_adjointTurnKernel_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) {K : E → E → E → ℝ} (hK : IsDiffusiveTurnKernel ν K)
    (x v' : E) (hint : Integrable (fun v ↦ adjointTurnKernel K x v v' • v) ν) :
    ∫ v, adjointTurnKernel K x v v' • v ∂ν = 0 :=
  integral_smul_eq_zero_of_symm hν
    (fun v ↦ (adjointTurnKernel_of_isDiffusiveTurnKernel hK).1 x v v') hint

private lemma integral_backwardTurn_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    [SFinite ν] (hν_symm : Measure.map (fun v : E ↦ -v) ν = ν) {K : E → E → E → ℝ}
    (hK : IsDiffusiveTurnKernel ν K) {g : E → ℝ} (y : E)
    (hker_v_int : Integrable (fun p : E × E ↦ (K y p.2 p.1 * g p.2) • p.1) (ν.prod ν)) :
    ∫ v, (∫ v', K y v' v * g v' ∂ν) • v ∂ν = 0 := by
  rw [show (fun v ↦ (∫ v', K y v' v * g v' ∂ν) • v) = fun v ↦ ∫ v', (K y v' v * g v') • v ∂ν
      from funext fun v ↦ (integral_smul_const _ v).symm,
    MeasureTheory.integral_integral_swap (f := fun v v' ↦ (K y v' v * g v') • v) hker_v_int]
  refine integral_eq_zero_of_ae (hker_v_int.prod_left_ae.mono fun v' hv' ↦
    integral_smul_eq_zero_of_symm hν_symm (fun v ↦ ?_) hv')
  have hk := (adjointTurnKernel_of_isDiffusiveTurnKernel hK).1 y v v'
  simp only [adjointTurnKernel_apply] at hk; rw [hk]

private lemma integral_diffusive_kernel_swap {X V : Type*} [MeasurableSpace V] [Neg V]
    {ν : Measure V} [SFinite ν] {K : X → V → V → ℝ} (hK : IsDiffusiveTurnKernel ν K)
    {g : V → ℝ} (x : X) (hker : Integrable (fun p : V × V ↦ K x p.2 p.1 * g p.2) (ν.prod ν)) :
    ∫ v, ∫ v', K x v' v * g v' ∂ν ∂ν = ∫ v', g v' ∂ν := by
  rw [MeasureTheory.integral_integral_swap (f := fun v v' ↦ K x v' v * g v') hker]
  refine integral_congr_ae (ae_of_all _ fun v' ↦ ?_)
  have hk := (adjointTurnKernel_of_isDiffusiveTurnKernel hK).2 x v'
  simp only [adjointTurnKernel_apply] at hk; dsimp only; rw [integral_mul_const, hk, one_mul]

private lemma integral_euc_apply {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → Euc}
    (hf : Integrable f μ) (i : Fin n) : (∫ a, f a ∂μ) i = ∫ a, f a i ∂μ := by simpa
  [EuclideanSpace.proj] using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm

private lemma fderiv_integral_const_mul_apply {ν : Measure Euc} {c : Euc → ℝ} {F : Euc → Euc → ℝ}
    {x e : Euc} {U : Set Euc} (hU : U ∈ 𝓝 x)
    (h_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ c v * F y v) ν)
    (h_int : Integrable (fun v ↦ c v * F x v) ν)
    (hF'_meas : AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun z ↦ c v * F z v) x) ν)
    {b : Euc → ℝ} (hb_int : Integrable b ν)
    (hb : ∀ᵐ v ∂ν, ∀ y ∈ U, ‖c v • fderiv ℝ (fun z ↦ F z v) y‖ ≤ b v)
    (hdiff : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ F z v) y) :
    fderiv ℝ (fun y ↦ ∫ v, c v * F y v ∂ν) x e = ∫ v, c v * fderiv ℝ (fun z ↦ F z v) x e ∂ν := by
  rw [fderiv_integral_apply_eq hU h_meas h_int hF'_meas hb_int (hb.mono fun _ hv y hy ↦ by
      rw [fderiv_const_mul_eq]; exact hv y hy) (hdiff.mono fun _ hv y hy ↦ (hv y hy).const_mul _) e]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by simp_rw [fderiv_const_mul_eq]; rfl)

private lemma vectorDiv_integral_smul_eq {ν : Measure Euc} {G : Euc → Euc → ℝ} {U : Set Euc}
    {x : Euc} (hU : U ∈ 𝓝 x) (hG_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ G y v • v) ν)
    (hG_int : Integrable (fun v ↦ G x v • v) ν)
    (hG'_meas : AEStronglyMeasurable (fun v ↦ (fderiv ℝ (fun z ↦ G z v) x).smulRight v) ν)
    {bound : Euc → ℝ} (hbound_int : Integrable bound ν)
    (hbound : ∀ᵐ v ∂ν, ∀ y ∈ U, ‖(fderiv ℝ (fun z ↦ G z v) y).smulRight v‖ ≤ bound v)
    (hdiff : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ G z v) y) :
    vectorDiv (fun y ↦ ∫ v, G y v • v ∂ν) x = ∫ v, fderiv ℝ (fun z ↦ G z v) x v ∂ν := by
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hG_meas hG_int hG'_meas
    hbound hbound_int (hdiff.mono fun v hv y hy ↦ (hv y hy).hasFDerivAt.smul_const v)
  have hG'int := hbound_int.mono' hG'_meas (hbound.mono fun _ hv ↦ hv x (mem_of_mem_nhds hU))
  have hint_comp : ∀ i : Fin n, Integrable
      (fun v ↦ fderiv ℝ (fun z ↦ G z v) x (EuclideanSpace.single i 1) * v i) ν := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      ((ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single i 1)).integrable_comp hG'int)
  have hint_ev : ∀ i : Fin n, (∫ v, (fderiv ℝ (fun z ↦ G z v) x).smulRight v ∂ν)
      (EuclideanSpace.single i 1) i =
        ∫ v, fderiv ℝ (fun z ↦ G z v) x (EuclideanSpace.single i 1) * v i ∂ν := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hG'int (EuclideanSpace.single i 1)]
    exact integral_euc_apply
      ((ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single i 1)).integrable_comp hG'int) i
  rw [vectorDiv_apply, hd.fderiv]; simp_rw [hint_ev]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_comp i]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  calc ∑ i : Fin n, fderiv ℝ (fun z ↦ G z v) x (EuclideanSpace.single i 1) * v i
      = fderiv ℝ (fun z ↦ G z v) x (∑ i : Fin n, v i • EuclideanSpace.single i 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = fderiv ℝ (fun z ↦ G z v) x v := by rw [← euclideanSpace_eq_sum_smul_single v]

private lemma vectorDiv_const_smul {J : Euc → Euc} {x : Euc} (hd : DifferentiableAt ℝ J x)
    (c : ℝ) : vectorDiv (fun y ↦ c • J y) x = c * vectorDiv J x := by
  rw [vectorDiv_apply, vectorDiv_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    change (fderiv ℝ (c • J) x (EuclideanSpace.single i 1)) i = _
    rw [(hd.hasFDerivAt.const_smul c).fderiv]; simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]

/-- **Diffusive conservation law**: `∂_t S - ∇ · J = 0`. -/
theorem deriv_marginalSurvival_sub_vectorDiv_marginalFlux_eq_zero {ν : Measure Euc} [SFinite ν]
    (μ : ℝ) {K : Euc → Euc → Euc → ℝ} (hK : IsDiffusiveTurnKernel ν K)
    {s : Euc → Euc → ℝ → ℝ} {x : Euc} {t : ℝ} {U : Set Euc} (hU : U ∈ 𝓝 x) {V_t : Set ℝ}
    (hVt : V_t ∈ 𝓝 t)
    (hpde : ∀ v, deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hs_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun v ↦ s x v τ) ν)
    (hs_t_int : Integrable (fun v ↦ s x v t) ν)
    (hds_meas : AEStronglyMeasurable (fun v ↦ deriv (s x v) t) ν) {b_t : Euc → ℝ}
    (hb_t_int : Integrable b_t ν) (hb_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖deriv (s x v) τ‖ ≤ b_t v)
    (hderiv_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, DifferentiableAt ℝ (s x v) τ)
    (hker_int : Integrable (fun p : Euc × Euc ↦ K x p.2 p.1 * s x p.2 t) (ν.prod ν))
    (hs_x_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ s y v t • v) ν)
    (hs_x_int : Integrable (fun v ↦ s x v t • v) ν)
    (hF'_meas : AEStronglyMeasurable (fun v ↦ (fderiv ℝ (fun z ↦ s z v t) x).smulRight v) ν)
    {b_x : Euc → ℝ} (hb_x_int : Integrable b_x ν)
    (hb_x : ∀ᵐ v ∂ν, ∀ y ∈ U, ‖(fderiv ℝ (fun z ↦ s z v t) y).smulRight v‖ ≤ b_x v)
    (hdiff_x : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y) :
    deriv (marginalSurvival ν s x) t - vectorDiv (fun y ↦ marginalFlux ν s y t) x = 0 := by
  have hd_S := (deriv_integral_of_dom hVt hs_t_meas hs_t_int hds_meas hb_t_int hb_t
    (hderiv_t.mono fun v hv τ hτ ↦ (hv τ hτ).hasDerivAt)).const_mul (ν.real Set.univ)⁻¹
  have hF'v_int : Integrable (fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v) ν :=
    (((hb_t_int.mono' hds_meas (hb_t.mono fun _ hv ↦ hv t (mem_of_mem_nhds hVt))).sub
      (hs_t_int.const_mul (-μ))).sub (hker_int.integral_prod_left.const_mul μ)).congr
      (ae_of_all _ fun v ↦ by simp only [Pi.sub_apply]; rw [hpde v, backwardTransportGen_apply,
        backwardTurnOp_apply]; ring); have hS_t : deriv (marginalSurvival ν s x) t =
      velAvg ν (fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v) := by
    rw [show marginalSurvival ν s x = fun τ ↦ (ν.real Set.univ)⁻¹ * ∫ v, s x v τ ∂ν from
        funext fun τ ↦ marginalSurvival_apply _ _ _ _, hd_S.deriv, velAvg_apply, smul_eq_mul,
      show (fun v ↦ deriv (s x v) t) = fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v + (-μ * s x v t +
        μ * ∫ v', K x v' v * s x v' t ∂ν) from funext fun v ↦ by
          rw [hpde v, backwardTransportGen_apply, backwardTurnOp_apply],
      integral_add3 hF'v_int (hs_t_int.const_mul (-μ)) (hker_int.integral_prod_left.const_mul μ),
      integral_const_mul, integral_const_mul,
      integral_diffusive_kernel_swap hK (g := fun v' ↦ s x v' t) x hker_int]; ring
  have hdiff_int := (hasFDerivAt_integral_of_dominated_of_fderiv_le hU hs_x_meas hs_x_int
    hF'_meas hb_x hb_x_int
    (hdiff_x.mono fun v hv y hy ↦ (hv y hy).hasFDerivAt.smul_const v)).differentiableAt
  rw [hS_t, show (fun y ↦ marginalFlux ν s y t) = fun y ↦ (ν.real Set.univ)⁻¹ • ∫ v, s y v t • v ∂ν
      from funext fun y ↦ marginalFlux_apply _ _ _ _, vectorDiv_const_smul hdiff_int,
    vectorDiv_integral_smul_eq hU hs_x_meas hs_x_int hF'_meas hb_x_int hb_x hdiff_x,
    velAvg_apply, smul_eq_mul, sub_self]

/-- **Diffusive flux law**: `∂_t J - ∇ · (|V|⁻¹ ∫_V (v ⊗ v) s dv) = -μ J`. -/
theorem deriv_marginalFlux_sub_tensorDiv_eq {ν : Measure Euc} [SFinite ν]
    (hν_symm : Measure.map (fun v : Euc ↦ -v) ν = ν) (μ : ℝ) {K : Euc → Euc → Euc → ℝ}
    (hK : IsDiffusiveTurnKernel ν K) {s : Euc → Euc → ℝ → ℝ} {x : Euc} {t : ℝ} {U : Set Euc}
    (hU : U ∈ 𝓝 x) {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hpde : ∀ v, deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hs_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun v ↦ s x v τ • v) ν)
    (hs_t_int : Integrable (fun v ↦ s x v t • v) ν)
    (hds_meas : AEStronglyMeasurable (fun v ↦ deriv (s x v) t • v) ν) {b_t : Euc → ℝ}
    (hb_t_int : Integrable b_t ν) (hb_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖deriv (s x v) τ • v‖ ≤ b_t v)
    (hderiv_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, DifferentiableAt ℝ (s x v) τ)
    (hker_int : Integrable (fun p : Euc × Euc ↦ (K x p.2 p.1 * s x p.2 t) • p.1) (ν.prod ν))
    (hF'_ij_meas : ∀ i j : Fin n,
      AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun z ↦ (v i * v j) * s z v t) x) ν)
    (hs_ij_meas : ∀ i j : Fin n,
      ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v ↦ (v i * v j) * s y v t) ν)
    (hs_ij_int : ∀ i j : Fin n, Integrable (fun v ↦ (v i * v j) * s x v t) ν)
    {b_x : Fin n → Fin n → Euc → ℝ} (hb_x_int : ∀ i j : Fin n, Integrable (b_x i j) ν)
    (hb_x : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U,
      ‖(v i * v j) • fderiv ℝ (fun z ↦ s z v t) y‖ ≤ b_x i j v)
    (hdiff_x : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y) :
    deriv (marginalFlux ν s x) t -
        tensorDiv (fun y ↦ Matrix.of fun i j ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x =
      -μ • marginalFlux ν s x t := by
  have hd_J := (deriv_integral_of_dom hVt hs_t_meas hs_t_int hds_meas hb_t_int hb_t (hderiv_t.mono
    fun v hv τ hτ ↦ (hv τ hτ).hasDerivAt.smul_const v)).const_smul (ν.real Set.univ)⁻¹
  have hterm1 : Integrable (fun v ↦ (-μ) • (s x v t • v)) ν := hs_t_int.smul (-μ)
  have hterm2 : Integrable (fun v ↦ μ • ((∫ v', K x v' v * s x v' t ∂ν) • v)) ν :=
    (hker_int.integral_prod_left.congr (ae_of_all _ fun v ↦ integral_smul_const _ v)).smul μ
  have hF'vv_int : Integrable (fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v • v) ν :=
    (((hb_t_int.mono' hds_meas (hb_t.mono fun _ hv ↦ hv t (mem_of_mem_nhds hVt))).sub hterm1).sub
      hterm2).congr (ae_of_all _ fun v ↦ by
        simp only [Pi.sub_apply]
        rw [hpde v, backwardTransportGen_apply, backwardTurnOp_apply, add_smul, add_smul,
          smul_smul, smul_smul]; abel)
  have hJ_t : deriv (marginalFlux ν s x) t =
      velAvg ν (fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v • v) + (-μ) • marginalFlux ν s x t := by
    conv_lhs => rw [show marginalFlux ν s x = (ν.real Set.univ)⁻¹ • fun τ ↦ ∫ v, s x v τ • v ∂ν
      from funext fun τ ↦ marginalFlux_apply _ _ _ _, hd_J.deriv]
    rw [velAvg_apply, marginalFlux_apply, show (fun v ↦ deriv (s x v) t • v) = fun v ↦
        fderiv ℝ (fun z ↦ s z v t) x v • v + ((-μ) • (s x v t • v) +
          μ • ((∫ v', K x v' v * s x v' t ∂ν) • v)) from funext fun v ↦ by
        rw [hpde v, backwardTransportGen_apply, backwardTurnOp_apply, add_smul, add_smul, smul_smul,
          smul_smul], integral_add3 hF'vv_int hterm1 hterm2, integral_smul, integral_smul,
      integral_backwardTurn_smul_eq_zero hν_symm hK x hker_int, smul_zero, add_zero, smul_add,
      smul_comm (ν.real Set.univ)⁻¹ (-μ)]
  have hten : tensorDiv (fun y ↦ Matrix.of fun i j ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x =
      velAvg ν (fun v ↦ fderiv ℝ (fun z ↦ s z v t) x v • v) := by
    ext i
    have hcomp : ∀ j : Fin n, fderiv ℝ (fun y ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x
        (EuclideanSpace.single j 1) = (ν.real Set.univ)⁻¹ * ∫ v,
          (v i * v j) * fderiv ℝ (fun z ↦ s z v t) x (EuclideanSpace.single j 1) ∂ν := fun j ↦ by
      rw [show (fun y ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) = fun y ↦ (ν.real Set.univ)⁻¹ *
          ∫ v, (v i * v j) * s y v t ∂ν from funext fun y ↦ by rw [velAvg_apply, smul_eq_mul],
        fderiv_const_mul_eq, smul_apply, smul_eq_mul, fderiv_integral_const_mul_apply hU
          (hs_ij_meas i j) (hs_ij_int i j) (hF'_ij_meas i j) (hb_x_int i j) (hb_x i j) hdiff_x]
    have hint_j : ∀ j : Fin n, Integrable (fun v : Euc ↦
        (v i * v j) * fderiv ℝ (fun z ↦ s z v t) x (EuclideanSpace.single j 1)) ν := fun j ↦
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp
        (((hb_x_int i j).mono' (hF'_ij_meas i j) ((hb_x i j).mono fun _ hv ↦ by
          rw [fderiv_const_mul_eq]; exact hv x (mem_of_mem_nhds hU))).congr
          (ae_of_all _ fun v ↦ fderiv_const_mul_eq _ _ _))).congr (ae_of_all _ fun _ ↦ rfl)
    rw [tensorDiv_apply, velAvg_apply, PiLp.smul_apply, smul_eq_mul,
      integral_euc_apply hF'vv_int i]; simp_rw [Matrix.of_apply, hcomp, ← Finset.mul_sum]; congr 1
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
    simp only [PiLp.smul_apply, smul_eq_mul]
    conv_rhs => lhs; arg 2; rw [euclideanSpace_eq_sum_smul_single v]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hJ_t, hten]; simp

/-- **Integrated conservation law**: integrating `∂_t S = ∇ · J` over `(0, ∞)` yields
`∇ · ∫_0^∞ J(x, t) dt = -1`. -/
theorem vectorDiv_integral_marginalFlux_eq_neg_one {ν : Measure Euc} (s : Euc → Euc → ℝ → ℝ)
    {x : Euc} {U : Set Euc} (hU : U ∈ 𝓝 x)
    (hcons : ∀ t ∈ Ioi (0 : ℝ),
      deriv (marginalSurvival ν s x) t = vectorDiv (fun y ↦ marginalFlux ν s y t) x)
    (hS0 : marginalSurvival ν s x 0 = 1)
    (hS_cont : ContinuousWithinAt (marginalSurvival ν s x) (Ici 0) 0)
    (hS_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (marginalSurvival ν s x) (deriv (marginalSurvival ν s x) t) t)
    (hS_top : Tendsto (marginalSurvival ν s x) atTop (𝓝 0))
    (hdS_int : IntegrableOn (deriv (marginalSurvival ν s x)) (Ioi (0 : ℝ)))
    (hJ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ marginalFlux ν s y t)
      (volume.restrict (Ioi (0 : ℝ))))
    (hJ_int : IntegrableOn (fun t ↦ marginalFlux ν s x t) (Ioi (0 : ℝ)))
    (hJ'_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun y ↦ marginalFlux ν s y t) x)
      (volume.restrict (Ioi (0 : ℝ)))) {b : ℝ → ℝ} (hb_int : IntegrableOn b (Ioi (0 : ℝ)))
    (hb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖fderiv ℝ (fun z ↦ marginalFlux ν s z t) y‖ ≤ b t)
    (hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      DifferentiableAt ℝ (fun z ↦ marginalFlux ν s z t) y) :
    vectorDiv (fun y ↦ ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x = -1 := by
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hJ_meas hJ_int hJ'_meas hb hb_int
    (hdiff.mono fun t ht y hy ↦ (ht y hy).hasFDerivAt)
  have hJ'int := hb_int.mono' hJ'_meas (hb.mono fun _ ht ↦ ht x (mem_of_mem_nhds hU))
  have hint_i : ∀ i : Fin n, Integrable (fun t ↦ fderiv ℝ (fun y ↦ marginalFlux ν s y t) x
      (EuclideanSpace.single i 1) i) (volume.restrict (Ioi (0 : ℝ))) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      ((ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single i 1)).integrable_comp hJ'int)
  have hev_i : ∀ i : Fin n, (∫ t in Ioi (0 : ℝ), fderiv ℝ (fun y ↦ marginalFlux ν s y t) x)
      (EuclideanSpace.single i 1) i = ∫ t in Ioi (0 : ℝ),
        fderiv ℝ (fun y ↦ marginalFlux ν s y t) x (EuclideanSpace.single i 1) i := fun i ↦ by
    rw [ContinuousLinearMap.integral_apply hJ'int (EuclideanSpace.single i 1)]
    exact integral_euc_apply
      ((ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single i 1)).integrable_comp hJ'int) i
  rw [vectorDiv_apply, hd.fderiv]; simp_rw [hev_i]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hswap : (∫ t in Ioi (0 : ℝ), ∑ i : Fin n,
      fderiv ℝ (fun y ↦ marginalFlux ν s y t) x (EuclideanSpace.single i 1) i) =
      ∫ t in Ioi (0 : ℝ), deriv (marginalSurvival ν s x) t :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      dsimp only; rw [← vectorDiv_apply, ← hcons t ht])
  rw [hswap, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hS_cont hS_deriv hdS_int hS_top,
    hS0]; ring

/-- **Integrated flux law**: integrating the diffusive flux law over `(0, ∞)` with `J(x, 0) = 0`
and `J(x, t) → 0` yields `∇ · (|V|⁻¹ ∫_V (v ⊗ v) Θ dv) - μ ∫_0^∞ J dt = 0`. -/
theorem tensorDiv_integral_meanFirstPassageTime_sub_mul_integral_marginalFlux_eq_zero
    {ν : Measure Euc} [SFinite ν] (μ : ℝ) (s : Euc → Euc → ℝ → ℝ) {x : Euc} {U : Set Euc}
    (hU : U ∈ 𝓝 x) (hflux : ∀ t ∈ Ioi (0 : ℝ), deriv (marginalFlux ν s x) t -
      tensorDiv (fun y ↦ Matrix.of fun i j ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x =
        -μ • marginalFlux ν s x t)
    (hJ0 : marginalFlux ν s x 0 = 0) (hJ_cont : ContinuousWithinAt (marginalFlux ν s x) (Ici 0) 0)
    (hJ_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (marginalFlux ν s x) (deriv (marginalFlux ν s x) t) t)
    (hJ_top : Tendsto (marginalFlux ν s x) atTop (𝓝 0))
    (hdJ_int : IntegrableOn (deriv (marginalFlux ν s x)) (Ioi (0 : ℝ)))
    (hJ_int : IntegrableOn (marginalFlux ν s x) (Ioi (0 : ℝ)))
    (hs_prod_int : ∀ i j : Fin n, ∀ y ∈ U,
      Integrable (fun p : ℝ × Euc ↦ (p.2 i * p.2 j) * s y p.2 p.1)
        ((volume.restrict (Ioi (0 : ℝ))).prod ν))
    (hF'_meas : ∀ i j : Fin n, AEStronglyMeasurable
      (fun t ↦ fderiv ℝ (fun y ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x)
      (volume.restrict (Ioi (0 : ℝ))))
    {b : Fin n → Fin n → ℝ → ℝ} (hb_int : ∀ i j : Fin n, IntegrableOn (b i j) (Ioi (0 : ℝ)))
    (hb : ∀ i j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖fderiv ℝ (fun z ↦ velAvg ν (fun v ↦ (v i * v j) * s z v t)) y‖ ≤ b i j t)
    (hdiff : ∀ i j : Fin n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      DifferentiableAt ℝ (fun z ↦ velAvg ν (fun v ↦ (v i * v j) * s z v t)) y) :
    tensorDiv (fun y ↦ Matrix.of fun i j ↦
        velAvg ν (fun v ↦ (v i * v j) * meanFirstPassageTime s y v)) x -
      μ • ∫ t in Ioi (0 : ℝ), marginalFlux ν s x t = 0 := by
  have hxU := mem_of_mem_nhds hU
  have hfub : ∀ i j : Fin n, (fun y ↦ velAvg ν (fun v ↦ (v i * v j) * meanFirstPassageTime s y v))
      =ᶠ[𝓝 x] fun y ↦ ∫ t in Ioi (0 : ℝ), velAvg ν (fun v ↦ (v i * v j) * s y v t) :=
    fun i j ↦ eventually_of_mem hU fun y hy ↦ by
      dsimp only; simp_rw [velAvg_apply, smul_eq_mul, meanFirstPassageTime_apply]
      rw [show (fun v : Euc ↦ (v i * v j) * ∫ t in Ioi (0 : ℝ), s y v t) = fun v ↦
          ∫ t in Ioi (0 : ℝ), (v i * v j) * s y v t from funext fun _ ↦
            (integral_const_mul _ _).symm,
        ← MeasureTheory.integral_integral_swap (f := fun t v ↦ (v i * v j) * s y v t)
          (hs_prod_int i j y hy), ← integral_const_mul]
  have hten_i : ∀ i : Fin n, tensorDiv (fun y ↦ Matrix.of fun a b ↦
      velAvg ν (fun v ↦ (v a * v b) * meanFirstPassageTime s y v)) x i =
      ∫ t in Ioi (0 : ℝ), tensorDiv (fun y ↦ Matrix.of fun a b ↦
        velAvg ν (fun v ↦ (v a * v b) * s y v t)) x i := fun i ↦ by
    have hcomp : ∀ j : Fin n, fderiv ℝ (fun y ↦ velAvg ν (fun v ↦
        (v i * v j) * meanFirstPassageTime s y v)) x (EuclideanSpace.single j 1) =
        ∫ t in Ioi (0 : ℝ), fderiv ℝ (fun y ↦ velAvg ν (fun v ↦ (v i * v j) * s y v t)) x
          (EuclideanSpace.single j 1) := fun j ↦ by
      rw [(hfub i j).fderiv_eq]
      exact fderiv_integral_apply_eq hU (eventually_of_mem hU fun y hy ↦ (((hs_prod_int i j y
          hy).integral_prod_left.const_mul (ν.real Set.univ)⁻¹).congr (ae_of_all _ fun _ ↦ by
            simp [velAvg_apply, smul_eq_mul])).aestronglyMeasurable) (((hs_prod_int i j x
          hxU).integral_prod_left.const_mul (ν.real Set.univ)⁻¹).congr (ae_of_all _ fun _ ↦ by
            simp [velAvg_apply, smul_eq_mul])) (hF'_meas i j) (hb_int i j) (hb i j)
        (hdiff i j) (EuclideanSpace.single j 1)
    have hint_j : ∀ j : Fin n, Integrable (fun t ↦ fderiv ℝ (fun y ↦ velAvg ν (fun v ↦
        (v i * v j) * s y v t)) x (EuclideanSpace.single j 1)) (volume.restrict (Ioi (0 : ℝ))) :=
      fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp
        ((hb_int i j).mono' (hF'_meas i j) ((hb i j).mono fun _ ht ↦ ht x hxU))
    rw [tensorDiv_apply]; simp_rw [Matrix.of_apply, hcomp]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only; rw [tensorDiv_apply]; simp)
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; rw [hten_i i]
  have hdJi : Integrable (fun t ↦ deriv (marginalFlux ν s x) t i) (volume.restrict (Ioi (0 : ℝ))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hdJ_int
  have hJi : Integrable (fun t ↦ marginalFlux ν s x t i) (volume.restrict (Ioi (0 : ℝ))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hJ_int
  have hzero_dJ : ∫ t in Ioi (0 : ℝ), deriv (marginalFlux ν s x) t i = 0 := by
    rw [← integral_euc_apply hdJ_int i,
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hJ_cont hJ_deriv hdJ_int hJ_top, hJ0]
    simp
  have heq : (∫ t in Ioi (0 : ℝ), tensorDiv (fun y ↦ Matrix.of fun a b ↦ velAvg ν (fun v ↦
        (v a * v b) * s y v t)) x i) =
      ∫ t in Ioi (0 : ℝ), deriv (marginalFlux ν s x) t i + μ * marginalFlux ν s x t i :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have hfl := congrArg (fun w : Euc ↦ w i) (hflux t ht)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hfl; linarith)
  rw [heq, integral_add hdJi (hJi.const_mul μ), integral_const_mul, hzero_dJ, zero_add,
    ← integral_euc_apply hJ_int i, sub_self]

private lemma tensorDiv_const_smul (M : Euc → Matrix (Fin n) (Fin n) ℝ) (x : Euc) (c : ℝ) :
    tensorDiv (fun y ↦ c • M y) x = c • tensorDiv M x := by
  ext i; simp only [tensorDiv_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_const_mul_eq]; rfl

private lemma differentiableAt_tensorDiv {M : Euc → Matrix (Fin n) (Fin n) ℝ} {x : Euc}
    (hM : ∀ i j : Fin n,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun y ↦ M y i j) z (EuclideanSpace.single j 1)) x) :
    DifferentiableAt ℝ (tensorDiv M) x := by
  let eL := EuclideanSpace.equiv (Fin n) ℝ
  have hten : tensorDiv M = fun z ↦ eL.symm fun i ↦ ∑ j : Fin n,
      fderiv ℝ (fun y ↦ M y i j) z (EuclideanSpace.single j 1) := by
    ext z i; simp [tensorDiv_apply, eL]
  rw [hten]; exact (eL.symm.toContinuousLinearMap.hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hM i j).hasFDerivAt)).differentiableAt

/-- **Bridge between double-divergence and Hessian forms**:
`∇ ⊗ ∇ : (∫_V (v ⊗ v) Θ(x, v) dν) = ∫_V (v ⊗ v : ∇ ⊗ ∇) Θ(x, v) dν`. -/
theorem doubleDivTensor_outer_eq_integral_hessian {ν : Measure Euc} {Θ : Euc → Euc → ℝ}
    {x : Euc} {U : Set Euc} (hU_open : IsOpen U) (hxU : x ∈ U)
    (hΘ_ij_int : ∀ i j : Fin n, ∀ y ∈ U, Integrable (fun v : Euc ↦ v i * v j * Θ y v) ν)
    (hF'_ij_meas : ∀ i j : Fin n, ∀ y ∈ U, AEStronglyMeasurable
      (fun v : Euc ↦ fderiv ℝ (fun z ↦ (v i * v j) * Θ z v) y) ν)
    {b₁ : Fin n → Fin n → Euc → ℝ} (hb₁_int : ∀ i j : Fin n, Integrable (b₁ i j) ν)
    (hb₁ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, ‖(v i * v j) • fderiv ℝ (fun z ↦ Θ z v) y‖ ≤ b₁ i j v)
    (hdiff₁ : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ Θ z v) y)
    (hF''_ij_meas : ∀ i j : Fin n, AEStronglyMeasurable (fun v : Euc ↦
      fderiv ℝ (fun y ↦ (v i * v j) * fderiv ℝ (fun z ↦ Θ z v) y (EuclideanSpace.single j 1)) x) ν)
    {b₂ : Fin n → Fin n → Euc → ℝ} (hb₂_int : ∀ i j : Fin n, Integrable (b₂ i j) ν)
    (hb₂ : ∀ i j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ (v i * v j) *
      fderiv ℝ (fun w ↦ Θ w v) z (EuclideanSpace.single j 1)) y‖ ≤ b₂ i j v)
    (hdiff₂ : ∀ j : Fin n, ∀ᵐ v ∂ν, ∀ y ∈ U,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ Θ w v) z (EuclideanSpace.single j 1)) y)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ Θ y v) x)
    (hvvΘ''_int : ∀ i j : Fin n, Integrable (fun v : Euc ↦ (v i * v j) *
      fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)) ν) :
    doubleDivTensor (fun y ↦ Matrix.of fun i j ↦ ∫ v, v i * v j * Θ y v ∂ν) x =
      ∫ v, fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v ∂ν := by
  let eL := EuclideanSpace.equiv (Fin n) ℝ; have hUx := hU_open.mem_nhds hxU
  have h1_ev : ∀ i j : Fin n, (fun y ↦ fderiv ℝ (fun z ↦ ∫ v, v i * v j * Θ z v ∂ν) y
      (EuclideanSpace.single j 1)) =ᶠ[𝓝 x] fun y ↦
      ∫ v, (v i * v j) * fderiv ℝ (fun z ↦ Θ z v) y (EuclideanSpace.single j 1) ∂ν :=
    fun i j ↦ eventually_of_mem hUx fun y hy ↦ fderiv_integral_const_mul_apply (hU_open.mem_nhds hy)
      (eventually_of_mem (hU_open.mem_nhds hy) fun z hz ↦ (hΘ_ij_int i j z hz).aestronglyMeasurable)
      (hΘ_ij_int i j y hy) (hF'_ij_meas i j y hy) (hb₁_int i j) (hb₁ i j) hdiff₁
  have hF'_j_all : ∀ i j : Fin n, ∀ y ∈ U, Integrable (fun v : Euc ↦
      (v i * v j) * fderiv ℝ (fun z ↦ Θ z v) y (EuclideanSpace.single j 1)) ν := fun i j y hy ↦ by
    have h₁ : Integrable (fun v : Euc ↦ fderiv ℝ (fun z ↦ (v i * v j) * Θ z v) y) ν :=
      (hb₁_int i j).mono' (hF'_ij_meas i j y hy) ((hb₁ i j).mono fun _ hv ↦ by
        rw [fderiv_const_mul_eq]; exact hv y hy)
    have h₂ : Integrable (fun v : Euc ↦ (v i * v j) • fderiv ℝ (fun z ↦ Θ z v) y) ν :=
      h₁.congr (ae_of_all _ fun _ ↦ fderiv_const_mul_eq _ _ _)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).integrable_comp h₂).congr
      (ae_of_all _ fun _ ↦ rfl)
  have h2_hd : ∀ i j : Fin n, HasFDerivAt (fun y ↦ ∫ v, (v i * v j) *
      fderiv ℝ (fun z ↦ Θ z v) y (EuclideanSpace.single j 1) ∂ν) _ x := fun i j ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le hUx (eventually_of_mem hUx fun y hy ↦
      (hF'_j_all i j y hy).aestronglyMeasurable) (hF'_j_all i j x hxU) (hF''_ij_meas i j)
      (hb₂ i j) (hb₂_int i j) ((hdiff₂ j).mono fun v hv y hy ↦
        ((hv y hy).const_mul (v i * v j)).hasFDerivAt)
  have hten_fd : ∀ i : Fin n, fderiv ℝ (tensorDiv (fun y ↦ Matrix.of fun i j ↦
      ∫ v, v i * v j * Θ y v ∂ν)) x (EuclideanSpace.single i 1) i =
      ∑ j : Fin n, ∫ v, (v i * v j) * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ∂ν := fun i ↦ by
    have hp := hasFDerivAt_pi.mpr fun k ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((h1_ev k j).differentiableAt_iff.mpr (h2_hd k j).differentiableAt).hasFDerivAt
    rw [show tensorDiv (fun y ↦ Matrix.of fun i j ↦ ∫ v, v i * v j * Θ y v ∂ν) = fun z ↦
        eL.symm fun k ↦ ∑ j : Fin n, fderiv ℝ (fun y ↦ ∫ v, v k * v j * Θ y v ∂ν) z
          (EuclideanSpace.single j 1) from by ext z k; simp [tensorDiv_apply, eL]]
    change (fderiv ℝ (⇑eL.symm.toContinuousLinearMap ∘ fun z k ↦ ∑ j : Fin n, fderiv ℝ
      (fun y ↦ ∫ v, v k * v j * Θ y v ∂ν) z (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) i = _
    rw [(eL.symm.toContinuousLinearMap.hasFDerivAt.comp x hp).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi', sum_apply,
      ContinuousLinearEquiv.coe_coe]
    change (∑ j : Fin n, fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ ∫ v, v i * v j * Θ y v ∂ν) z
      (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)) = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(h1_ev i j).fderiv_eq, (h2_hd i j).fderiv, ContinuousLinearMap.integral_apply
      ((hb₂_int i j).mono' (hF''_ij_meas i j) ((hb₂ i j).mono fun _ hv ↦ hv x hxU))
      (EuclideanSpace.single i 1)]; refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hfd := congrArg (fun L : Euc →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hΘ_c2 v).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)).fderiv
    simp only [ContinuousLinearMap.flip_apply] at hfd
    dsimp only; rw [fderiv_const_mul_eq, smul_apply, smul_eq_mul, hfd]
  rw [doubleDivTensor_def, vectorDiv_apply]
  simp_rw [hten_fd, ← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hvvΘ''_int _ j]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hvvΘ''_int i j]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  rw [← doubleContractionHessian_vecOuter v (fun y ↦ Θ y v) x, doubleContractionHessian_def]
  simp [Matrix.of_apply]

/-- **General diffusive MFPT equation in double-divergence form**:
`(μ * |V|)⁻¹ (∇ ⊗ ∇ : ∫_V (v ⊗ v) Θ(x, v) dv) = -1`. -/
theorem generalMFPT_doubleDivTensor_eq_neg_one {ν : Measure Euc} (hν_pos : 0 < ν.real Set.univ)
    {μ : ℝ} (hμ : μ ≠ 0) (s : Euc → Euc → ℝ → ℝ) {x : Euc} {U : Set Euc} (hU : U ∈ 𝓝 x)
    (hNJ_a : vectorDiv (fun y ↦ ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x = -1)
    (hNJ_b : ∀ y ∈ U, tensorDiv (fun z ↦ Matrix.of fun i j ↦
      velAvg ν (fun v ↦ (v i * v j) * meanFirstPassageTime s z v)) y -
        μ • ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t = 0)
    (hJ_diff : DifferentiableAt ℝ (fun y ↦ ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x)
    (hM_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ fderiv ℝ
      (fun y ↦ ∫ v, v i * v j * meanFirstPassageTime s y v ∂ν) z
        (EuclideanSpace.single j 1)) x) :
    (μ * ν.real Set.univ)⁻¹ * doubleDivTensor (fun y ↦ Matrix.of fun i j ↦
      ∫ v, v i * v j * meanFirstPassageTime s y v ∂ν) x = -1 := by
  let M : Euc → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ Matrix.of fun i j ↦ ∫ v, v i * v j * meanFirstPassageTime s y v ∂ν
  have hev : (fun y ↦ (ν.real Set.univ)⁻¹ • tensorDiv M y) =ᶠ[𝓝 x]
      fun y ↦ μ • ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t := eventually_of_mem hU fun y hy ↦ by
    have h := sub_eq_zero.mp (hNJ_b y hy)
    rwa [show tensorDiv (fun z ↦ Matrix.of fun i j ↦ velAvg ν (fun v ↦ (v i * v j) *
      meanFirstPassageTime s z v)) = fun z ↦ (ν.real Set.univ)⁻¹ • tensorDiv M z from funext
        fun z ↦ by rw [show (fun w ↦ Matrix.of fun i j ↦ velAvg ν (fun v ↦ (v i * v j) *
          meanFirstPassageTime s w v)) = fun w ↦ (ν.real Set.univ)⁻¹ • M w from funext fun w ↦
            by ext i j; simp [M, velAvg_apply, smul_eq_mul], tensorDiv_const_smul]] at h
  have hdiv : vectorDiv (fun y ↦ (ν.real Set.univ)⁻¹ • tensorDiv M y) x =
      vectorDiv (fun y ↦ μ • ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x := by
    simp only [vectorDiv_apply, hev.fderiv_eq]
  rw [vectorDiv_const_smul (differentiableAt_tensorDiv (M := M) (fun i j ↦ by
      simpa [M] using hM_diff i j)), vectorDiv_const_smul hJ_diff, hNJ_a, ← doubleDivTensor_def]
    at hdiv
  have hmul : doubleDivTensor M x = -(μ * ν.real Set.univ) := by
    have h1 := congrArg (ν.real Set.univ * ·) hdiv
    simp only [← mul_assoc] at h1; rw [mul_inv_cancel₀ hν_pos.ne', one_mul] at h1; linarith
  rw [hmul]; field_simp

/-- **Diffusive MFPT equation in integrated survival form**:
`(μ * |V|)⁻¹ (∇ ⊗ ∇ : ∫_V ∫_0^∞ (v ⊗ v) s(x, v, t) dt dv) = -1`. -/
theorem diffusiveMFPT_doubleDivTensor_eq_neg_one {ν : Measure Euc} (hν_pos : 0 < ν.real Set.univ)
    {μ : ℝ} (hμ : μ ≠ 0) (s : Euc → Euc → ℝ → ℝ) {x : Euc} {U : Set Euc} (hU : U ∈ 𝓝 x)
    (hNJ_a : vectorDiv (fun y ↦ ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x = -1)
    (hNJ_b : ∀ y ∈ U, tensorDiv (fun z ↦ Matrix.of fun i j ↦
      velAvg ν (fun v ↦ (v i * v j) * ∫ t in Ioi (0 : ℝ), s z v t)) y -
        μ • ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t = 0)
    (hJ_diff : DifferentiableAt ℝ (fun y ↦ ∫ t in Ioi (0 : ℝ), marginalFlux ν s y t) x)
    (hM_diff : ∀ i j : Fin n, DifferentiableAt ℝ (fun z ↦ fderiv ℝ
      (fun y ↦ ∫ v, v i * v j * (∫ t in Ioi (0 : ℝ), s y v t) ∂ν) z
        (EuclideanSpace.single j 1)) x) :
    (μ * ν.real Set.univ)⁻¹ * doubleDivTensor (fun y ↦ Matrix.of fun i j ↦
      ∫ v, v i * v j * (∫ t in Ioi (0 : ℝ), s y v t) ∂ν) x = -1 := by
  simpa only [meanFirstPassageTime_apply] using
    generalMFPT_doubleDivTensor_eq_neg_one hν_pos hμ s hU hNJ_a hNJ_b hJ_diff hM_diff

/-- **General diffusive MFPT equation in Hessian form**:
`(μ * |V|)⁻¹ ∫_V (v ⊗ v : ∇ ⊗ ∇) Θ(x, v) dv = -1`. -/
theorem generalMFPT_eq_neg_one {ν : Measure Euc} [SFinite ν] (hν_pos : 0 < ν.real Set.univ)
    (hν_symm : Measure.map (fun v : Euc ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0)
    {K : Euc → Euc → Euc → ℝ} (hK : IsDiffusiveTurnKernel ν K) {Θ : Euc → Euc → ℝ} {x : Euc}
    {U : Set Euc} (hU : U ∈ 𝓝 x) (hpde : ∀ y ∈ U, ∀ v, backwardTransportGen ν μ K Θ y v = -1)
    (hid_int : Integrable (fun v : Euc ↦ v) ν) (hΘ_int : Integrable (fun v ↦ Θ x v) ν)
    (hΘv_int : ∀ y ∈ U, Integrable (fun v ↦ Θ y v • v) ν)
    (hF'_smul_meas : AEStronglyMeasurable (fun v ↦ (fderiv ℝ (fun z ↦ Θ z v) x).smulRight v) ν)
    {b₁ : Euc → ℝ} (hb₁_int : Integrable b₁ ν)
    (hb₁ : ∀ᵐ v ∂ν, ∀ y ∈ U, ‖(fderiv ℝ (fun z ↦ Θ z v) y).smulRight v‖ ≤ b₁ v)
    (hdiff₁ : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ Θ z v) y)
    (hF'v_int : Integrable (fun v ↦ fderiv ℝ (fun z ↦ Θ z v) x v) ν)
    (hF'vv_int : ∀ y ∈ U, Integrable (fun v ↦ fderiv ℝ (fun z ↦ Θ z v) y v • v) ν)
    (hF''_smul_meas : AEStronglyMeasurable
      (fun v ↦ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Θ w v) z v) x).smulRight v) ν)
    {b₂ : Euc → ℝ} (hb₂_int : Integrable b₂ ν)
    (hb₂ : ∀ᵐ v ∂ν, ∀ y ∈ U,
      ‖(fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Θ w v) z v) y).smulRight v‖ ≤ b₂ v)
    (hdiff₂ : ∀ᵐ v ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ Θ w v) z v) y)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ Θ y v) x)
    (hker_int : Integrable (fun p : Euc × Euc ↦ K x p.2 p.1 * Θ x p.2) (ν.prod ν))
    (hker_v_int : ∀ y ∈ U,
      Integrable (fun p : Euc × Euc ↦ (K y p.2 p.1 * Θ y p.2) • p.1) (ν.prod ν)) :
    (μ * ν.real Set.univ)⁻¹ * ∫ v, fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v ∂ν = -1 := by
  have hxU := mem_of_mem_nhds hU
  have hfirst : ∫ v, fderiv ℝ (fun z ↦ Θ z v) x v ∂ν = -(ν.real Set.univ) := by
    have h1 := congrArg (fun f ↦ ∫ v, f v ∂ν) (funext fun v ↦ by
      rw [← backwardTurnOp_apply, ← backwardTransportGen_apply, hpde x hxU v] : (fun v ↦
        fderiv ℝ (fun z ↦ Θ z v) x v + (-μ * Θ x v + μ * ∫ v', K x v' v * Θ x v' ∂ν)) =
        fun _ ↦ (-1 : ℝ))
    rw [integral_add3 hF'v_int (hΘ_int.const_mul (-μ)) (hker_int.integral_prod_left.const_mul μ),
      integral_const_mul, integral_const_mul, integral_diffusive_kernel_swap hK
        (g := fun v' ↦ Θ x v') x hker_int, integral_const, smul_eq_mul, mul_neg_one] at h1; linarith
  have hvec_eq : ∀ y ∈ U, ∫ v, fderiv ℝ (fun z ↦ Θ z v) y v • v ∂ν = μ • ∫ v, Θ y v • v ∂ν :=
    fun y hy ↦ by
      have hid_zero : ∫ v : Euc, v ∂ν = 0 := by
        simpa using integral_smul_eq_zero_of_symm hν_symm (g := fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
          (by simpa using hid_int)
      have ht1 : Integrable (fun v ↦ (-μ) • (Θ y v • v)) ν := (hΘv_int y hy).smul (-μ)
      have ht2 : Integrable (fun v ↦ μ • ((∫ v', K y v' v * Θ y v' ∂ν) • v)) ν :=
        ((hker_v_int y hy).integral_prod_left.congr (ae_of_all _ fun v ↦
          integral_smul_const _ v)).smul μ
      have hy_eq := congrArg (fun f ↦ ∫ v, f v ∂ν) (funext fun v ↦ by
        have hpy := hpde y hy v; rw [backwardTransportGen_apply, backwardTurnOp_apply] at hpy
        simpa [add_smul, smul_smul] using congrArg (· • v) hpy : (fun v ↦
          fderiv ℝ (fun z ↦ Θ z v) y v • v + ((-μ) • (Θ y v • v) +
            μ • ((∫ v', K y v' v * Θ y v' ∂ν) • v))) = fun v ↦ (-1 : ℝ) • v)
      dsimp only at hy_eq; rw [integral_add3 (hF'vv_int y hy) ht1 ht2, integral_smul, integral_smul,
        integral_backwardTurn_smul_eq_zero hν_symm hK y (hker_v_int y hy), smul_zero, add_zero,
        integral_smul, hid_zero, smul_zero, neg_smul, add_neg_eq_zero] at hy_eq; exact hy_eq
  have hΘv_meas := eventually_of_mem hU fun y hy ↦ (hΘv_int y hy).aestronglyMeasurable
  have hdiv_eq : vectorDiv (fun y ↦ ∫ v, fderiv ℝ (fun z ↦ Θ z v) y v • v ∂ν) x =
      μ * vectorDiv (fun y ↦ ∫ v, Θ y v • v ∂ν) x := by
    have hdiff_int := (hasFDerivAt_integral_of_dominated_of_fderiv_le hU hΘv_meas (hΘv_int x hxU)
      hF'_smul_meas hb₁ hb₁_int (hdiff₁.mono fun v hv y hy ↦
        (hv y hy).hasFDerivAt.smul_const v)).differentiableAt
    have hfd : fderiv ℝ (fun y ↦ μ • ∫ v, Θ y v • v ∂ν) x =
        μ • fderiv ℝ (fun y ↦ ∫ v, Θ y v • v ∂ν) x := (hdiff_int.hasFDerivAt.const_smul μ).fderiv
    rw [vectorDiv_apply, Filter.EventuallyEq.fderiv_eq (eventually_of_mem hU hvec_eq), hfd,
      vectorDiv_apply]; simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hL := vectorDiv_integral_smul_eq hU (eventually_of_mem hU fun y hy ↦
    (hF'vv_int y hy).aestronglyMeasurable) (hF'vv_int x hxU) hF''_smul_meas hb₂_int hb₂ hdiff₂
  have hR := vectorDiv_integral_smul_eq hU hΘv_meas (hΘv_int x hxU) hF'_smul_meas hb₁_int hb₁ hdiff₁
  have hF''_eq : (fun v ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ Θ w v) z v) x v) =
      fun v ↦ fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v := funext fun v ↦ by
    rw [((hΘ_c2 v).hasFDerivAt_fderiv_apply le_rfl v).fderiv]; rfl
  rw [← hF''_eq, ← hL, hdiv_eq, hR, hfirst]; field_simp

/-- **Constant-speed `n`-dimensional sphere MFPT equation**: for `V = σ S^{n-1}`,
`μ⁻¹ ∫_V (v ⊗ v : ∇ ⊗ ∇ T(x)) d(uniformVelocityMeasure n σ) = (σ² / (n μ)) Δ T(x)`. -/
theorem ndimdiff_eq_of_uniformVelocityMeasure (hn : 1 ≤ n) (σ μ : ℝ) (T : Euc → ℝ) (x : Euc) :
    μ⁻¹ * ∫ v, fderiv ℝ (fderiv ℝ T) x v v ∂(uniformVelocityMeasure n σ) =
      (σ ^ 2 / ((n : ℝ) * μ)) * Δ T x := by
  let P := uniformVelocityMeasure n σ
  have : IsProbabilityMeasure P := isProbabilityMeasure_uniformVelocityMeasure hn σ
  have : Nontrivial Euc := ⟨⟨(defaultUnitSphere hn).1, 0,
    ne_zero_of_mem_sphere one_ne_zero (defaultUnitSphere hn)⟩⟩
  have hmem : MemLp id 2 P := by
    dsimp only [P]; rw [uniformVelocityMeasure_def]; exact memLp_id_radialVelocityMeasure σ _ 2
  have hint := integral_mul_hessian_eq_doubleContraction (ν := P) (g := fun _ ↦ 1) T x fun i j ↦ by
    simpa [Pi.mul_def] using ((EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_memLp
      (by simp) hmem).integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) j).lipschitzWith.comp_memLp
      (by simp) hmem)
  simp only [one_mul] at hint
  have hmat : (Matrix.of fun i j ↦ ∫ v, v i * v j * 1 ∂P) =
      (σ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp only [Matrix.of_apply, mul_one]
    have h1 := congrFun (congrFun (turnCovMatrix_uniformVelocityMeasure hn σ) i) j
    rw [turnCovMatrix_apply, turnExpectation_uniformVelocityMeasure n σ] at h1
    simpa [PiLp.zero_apply, sub_zero] using h1
  rw [hint, hmat, doubleContractionHessian_smul, doubleContractionHessian_one_eq_laplacian]; ring
end DiffusiveMFPT
/-! ### 4. `[Nontrivial]` Witnesses -/
section Witnesses
local notation "Euc1" => EuclideanSpace ℝ (Fin 1)
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)
private lemma integrable_prod_dirac_right {E F : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [MeasurableSingletonClass F]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω : Set E} (hK : IsCompact Ω) (c : F)
    {f : E × F → ℝ} (hf : ContinuousOn (fun x ↦ f (x, c)) Ω) :
    Integrable f ((μ.restrict Ω).prod (Measure.dirac c)) := by
  have : IsFiniteMeasure (μ.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hK.measure_lt_top⟩
  rw [Measure.prod_dirac]
  exact (measurableEmbedding_prod_mk_right c).integrable_map_iff.mpr (hf.integrableOn_compact hK)

private lemma transportAdjoint_dirac_c2 {n : ℕ} {Ω KΩ : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact KΩ) (hsub : Ω ⊆ KΩ) (e0 : EuclideanSpace ℝ (Fin n))
    {φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ v, ContDiff ℝ 2 (fun x ↦ φ x v)) (hψ : ∀ v, ContDiff ℝ 2 (fun x ↦ ψ x v))
    (hibp : ∀ v, IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ φ y v) x v * ψ x v) Ω →
      IntegrableOn (fun x ↦ φ x v * fderiv ℝ (fun y ↦ ψ y v) x v) Ω →
      ∫ x in Ω, φ x v * fderiv ℝ (fun y ↦ ψ y v) x v =
        -∫ x in Ω, fderiv ℝ (fun y ↦ φ y v) x v * ψ x v) :
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := Measure.dirac (-e0) + Measure.dirac e0
    let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun _ _ _ ↦ (1 / 2 : ℝ)
    ∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν 1 K ψ x v ∂ν =
      ∫ v, ∫ x in Ω, backwardTransportGen ν 1 K φ x v * ψ x v ∂volume ∂ν := by
  intro ν K; have := isFiniteMeasure_restrict_of_isBounded hK.isBounded
  have hmΩ := Measure.restrict_mono (μ := (volume : Measure _)) hsub le_rfl
  have htwo : ∀ {f : _ × _ → ℝ}, (∀ v, Continuous (fun x ↦ f (x, v))) →
      Integrable f ((volume.restrict Ω).prod ν) := fun {f} hf ↦ by
    refine Integrable.mono_measure ?_ (Measure.prod_mono hmΩ (le_rfl : ν ≤ ν))
    dsimp only [ν]; rw [Measure.prod_add, integrable_add_measure]
    exact ⟨integrable_prod_dirac_right hK (-e0) (hf (-e0)).continuousOn,
      integrable_prod_dirac_right hK e0 (hf e0).continuousOn⟩
  have hc3 : ∀ v₁ v₂, ContinuousOn (fun x ↦ φ x v₁ * K x v₁ v₂ * ψ x v₂) KΩ := fun v₁ v₂ ↦
    (((hφ v₁).continuous.mul continuous_const).mul (hψ v₂).continuous).continuousOn
  have hker : Integrable (fun q : _ × _ × _ ↦ φ q.1 q.2.1 * K q.1 q.2.1 q.2.2 * ψ q.1 q.2.2)
      ((volume.restrict Ω).prod (ν.prod ν)) := by
    refine Integrable.mono_measure ?_ (Measure.prod_mono hmΩ (le_rfl : ν.prod ν ≤ ν.prod ν))
    dsimp only [ν]; simp only [Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]
    rw [integrable_add_measure, integrable_add_measure, integrable_add_measure]
    exact ⟨⟨integrable_prod_dirac_right hK (-e0, -e0) (hc3 (-e0) (-e0)),
      integrable_prod_dirac_right hK (e0, -e0) (hc3 e0 (-e0))⟩,
      ⟨integrable_prod_dirac_right hK (-e0, e0) (hc3 (-e0) e0),
        integrable_prod_dirac_right hK (e0, e0) (hc3 e0 e0)⟩⟩
  exact integral_mul_forwardTransportGen_eq_of_ibp 1 K hibp
    (htwo fun v ↦ (((hφ v).continuous_fderiv (by norm_num)).clm_apply
      continuous_const).mul (hψ v).continuous)
    (htwo fun v ↦ (hφ v).continuous.mul (((hψ v).continuous_fderiv
      (by norm_num)).clm_apply continuous_const))
    (htwo fun v ↦ (hφ v).continuous.mul (hψ v).continuous) hker

/-- Concrete 1D box witness on `[0, 1]` with `ν = δ_{-1} + δ_{1}` and `K = 1/2`. -/
theorem transportAdjoint_box_witness : let e0 : Euc1 := EuclideanSpace.single 0 1
    let ν : Measure Euc1 := Measure.dirac (-e0) + Measure.dirac e0
    let K : Euc1 → Euc1 → Euc1 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
    let φ : Euc1 → Euc1 → ℝ := fun x _ ↦ x 0 * (1 - x 0)
    let ψ : Euc1 → Euc1 → ℝ := fun x v ↦ x 0 ^ 2 * (1 - x 0) * (v 0 + 1)
    ∫ x in Set.Icc (0 : Euc1) e0, ∫ v, φ x v * forwardTransportGen ν 1 K ψ x v ∂ν =
      ∫ v, ∫ x in Set.Icc (0 : Euc1) e0, backwardTransportGen ν 1 K φ x v * ψ x v ∂volume ∂ν := by
  intro e0 ν K φ ψ; let Ω := Set.Icc (0 : Euc1) e0; let p0 : Euc1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hle : (0 : Euc1) ≤ e0 := fun i ↦ by fin_cases i; simp [e0]
  have hbdy : ∀ x ∈ frontier Ω, ∀ v, φ x v = 0 ∨ ψ x v = 0 := fun x hx _ ↦ by
    left; have hfr : x 0 = 0 ∨ x 0 = 1 := by
      have hmem := hx.1; rw [closure_Icc] at hmem; by_contra hne; push Not at hne; apply hx.2
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨min (x 0) (1 - x 0),
        lt_min (lt_of_le_of_ne (hmem.1 0) hne.1.symm) (sub_pos.mpr (lt_of_le_of_ne
          (by simpa [e0] using hmem.2 0) hne.2)), fun y hy ↦ by
        have hd := (PiLp.norm_apply_le (y - x) 0).trans_lt (dist_eq_norm y x ▸
          Metric.mem_ball.mp hy)
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_lt_iff, lt_min_iff, lt_min_iff] at hd
        exact ⟨fun i ↦ by fin_cases i; simpa using show (0 : ℝ) ≤ y 0 by linarith,
          fun i ↦ by fin_cases i; simpa [e0] using show y 0 ≤ 1 by linarith⟩⟩)
    rcases hfr with h0 | h0 <;> simp [φ, h0]
  have hφ_c2 : ContDiff ℝ 2 (fun x ↦ p0 x * (1 - p0 x)) :=
    p0.contDiff.mul (contDiff_const.sub p0.contDiff)
  have hψ_c2 : ∀ v : Euc1, ContDiff ℝ 2 (fun x ↦ p0 x ^ 2 * (1 - p0 x) * (p0 v + 1)) := fun v ↦
    ((p0.contDiff.pow 2).mul (contDiff_const.sub p0.contDiff)).mul contDiff_const
  exact transportAdjoint_dirac_c2 (isCompact_Icc_euclideanSpace 0 e0) Subset.rfl e0
    (fun _ ↦ hφ_c2) hψ_c2 fun v hv1 hv2 ↦ integral_Icc_mul_fderiv_eq_neg hle v
      hφ_c2.continuous.continuousOn (hψ_c2 v).continuous.continuousOn
      (fun x _ ↦ hφ_c2.differentiable (by norm_num) x)
      (fun x _ ↦ (hψ_c2 v).differentiable (by norm_num) x) hv1 hv2 (fun x hx ↦ hbdy x hx v)

/-- Concrete 2D open ball witness on `Metric.ball (0 : Euc2) 1` with `ν = δ_{-e0} + δ_{e0}` and
`K = 1/2`. -/
theorem transportAdjoint_ball_witness : let e0 : Euc2 := EuclideanSpace.single 0 1
    let Ω : Set Euc2 := Metric.ball 0 1
    let ν : Measure Euc2 := Measure.dirac (-e0) + Measure.dirac e0
    let K : Euc2 → Euc2 → Euc2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
    let φ : Euc2 → Euc2 → ℝ := fun x _ ↦ 1 - ‖x‖ ^ 2
    let ψ : Euc2 → Euc2 → ℝ := fun x v ↦ (1 - ‖x‖ ^ 2) * (v 0 + 1)
    ∫ x in Ω, ∫ v, φ x v * forwardTransportGen ν 1 K ψ x v ∂ν =
      ∫ v, ∫ x in Ω, backwardTransportGen ν 1 K φ x v * ψ x v ∂volume ∂ν := by
  intro e0 Ω ν K φ ψ; let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hbdy : ∀ x ∈ frontier Ω, ∀ v, φ x v = 0 ∨ ψ x v = 0 := fun x hx _ ↦ by
    left; have hcl : x ∈ Metric.closedBall (0 : Euc2) 1 :=
      (closure_minimal Metric.ball_subset_closedBall isClosed_closedBall) hx.1
    have hni : x ∉ Metric.ball (0 : Euc2) 1 := by simpa [Ω, isOpen_ball.interior_eq] using hx.2
    rw [Metric.mem_closedBall, dist_zero_right] at hcl
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hni; simp [φ, le_antisymm hcl hni]
  have hφ_c2 : ContDiff ℝ 2 (fun x : Euc2 ↦ 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hψ_c2 : ∀ v : Euc2, ContDiff ℝ 2 (fun x ↦ (1 - ‖x‖ ^ 2) * (p0 v + 1)) :=
    fun _ ↦ hφ_c2.mul contDiff_const
  exact transportAdjoint_dirac_c2 (isCompact_closedBall (0 : Euc2) 1)
    (Metric.ball_subset_closedBall (x := (0 : Euc2)) (ε := 1)) e0 (fun _ ↦ hφ_c2) hψ_c2
    fun v hv1 hv2 ↦ integral_mul_fderiv_eq_neg isOpen_ball isBounded_ball v
      hφ_c2.continuous.continuousOn (hψ_c2 v).continuous.continuousOn
      (fun x _ ↦ hφ_c2.differentiable (by norm_num) x)
      (fun x _ ↦ (hψ_c2 v).differentiable (by norm_num) x) hv1 hv2 (fun x hx ↦ hbdy x hx v)

/-- Exponential survival witness `s(x, v, t) = exp (-t)`: verifies `survivalMoment_zero_eq_one`,
`survivalMoment_one_eq_meanFirstPassageTime`, and `meanFirstPassageTime s x v = 1`. -/
theorem survivalMoment_exp_witness (x v : Euc2) :
    let s : Euc2 → Euc2 → ℝ → ℝ := fun _ _ t ↦ Real.exp (-t)
    survivalMoment 0 s x v = 1 ∧ survivalMoment 1 s x v = meanFirstPassageTime s x v ∧
      meanFirstPassageTime s x v = 1 := by
  intro s
  have hde : deriv (s x v) = fun t ↦ -Real.exp (-t) := funext fun t ↦ by
    simpa [s] using ((hasDerivAt_neg t).exp).deriv
  have he : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) := by
    simpa using integrableOn_exp_neg_Ioi (0 : ℝ)
  have hte : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ioi (0 : ℝ)) :=
    (Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)).congr (ae_of_all _ fun t ↦ by
      dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm])
  have hc : ContinuousWithinAt (s x v) (Ici 0) 0 :=
    (by fun_prop : Continuous (s x v)).continuousWithinAt
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (s x v) (deriv (s x v) t) t := fun t _ ↦
    (by fun_prop : DifferentiableAt ℝ (s x v) t).hasDerivAt
  refine ⟨survivalMoment_zero_eq_one (by simp [s]) hc hd (hde ▸ he.neg)
      Real.tendsto_exp_neg_atTop_nhds_zero,
    survivalMoment_one_eq_meanFirstPassageTime hc hd (by rw [hde]; simpa [mul_neg] using hte.neg)
      he (by simpa [s, pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1),
    by simpa [meanFirstPassageTime_apply, s] using integral_exp_neg_Ioi_zero⟩

/-- Explicit `n`-dimensional ball solution `T(x) = (R₀^2 - ‖x‖^2) * μ / (2 σ^2)` to the
isotropic diffusive MFPT equation on `uniformVelocityMeasure n σ`. -/
theorem ndimdiff_ball_witness {n : ℕ} (hn : 1 ≤ n) {σ μ : ℝ} (hσ : σ ≠ 0) (hμ : μ ≠ 0)
    (R₀ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    let T : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (R₀ ^ 2 - ‖y‖ ^ 2) * μ / (2 * σ ^ 2)
    (σ ^ 2 / ((n : ℝ) * μ)) * Δ T x = -1 ∧
      μ⁻¹ * ∫ v, fderiv ℝ (fderiv ℝ T) x v v ∂(uniformVelocityMeasure n σ) = -1 := by
  intro T; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ρ : ℝ → ℝ := fun r ↦ (R₀ ^ 2 - r) * μ / (2 * σ ^ 2)
  have hρ : ContDiff ℝ 2 ρ := ((contDiff_const.sub contDiff_id).mul contDiff_const).div_const _
  have hlap : Δ T x = -((n : ℝ) * μ / σ ^ 2) := by
    change Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y‖ ^ 2)) x = _
    rw [hρ.laplacian_comp_norm_sq, finrank_euclideanSpace_fin, show deriv ρ =
      fun _ ↦ -(μ / (2 * σ ^ 2)) from funext fun r ↦ (((((hasDerivAt_id r).const_sub
        (R₀ ^ 2)).mul_const μ).div_const (2 * σ ^ 2)).congr_deriv (by ring)).deriv,
      deriv_const]; field_simp; ring
  exact ⟨by rw [hlap]; field_simp, by
    rw [ndimdiff_eq_of_uniformVelocityMeasure hn σ μ T x, hlap]; field_simp⟩
end Witnesses
end Papers.arxiv_2404_00400
