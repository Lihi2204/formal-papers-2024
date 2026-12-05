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

public import Papers.arxiv_2410_00278.ControlVariatesGK
public import Papers.arxiv_2410_00278.HalfEinsteinVariance

/-!
# Half-Einstein Control-Variate Estimators, Asymptotic Variance, and PINN Bounds

Formalization of the half-Einstein control-variate results in Section 3 (`main.tex` lines
1311–1451, `\label{corollary:he_time}`, `\label{corollary:he_zero}`,
`\label{corollary:he_combined}`) and their Section 4.1 PINN residual loss bounds
(`\eqref{eq:loss_continuous}`) from `arXiv:2410.00278v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.memLpZero_four_add_genApply`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.memLp_chi_add`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.poissonSol_add_adjGenApply`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.memLp_four_poissonSol_add_adjGenApply`,
  `Papers.«arxiv-2410.00278».StationaryItoDiffusion.memLp_chi_poissonSol_add_adjGenApply`
* `Papers.«arxiv-2410.00278».heForwardFullEstimator`,
  `Papers.«arxiv-2410.00278».heAdjointFullEstimator`,
  `Papers.«arxiv-2410.00278».heCombinedFullEstimator`
* `Papers.«arxiv-2410.00278».tendsto_integral_heForwardFullEstimator`,
  `Papers.«arxiv-2410.00278».tendsto_integral_heAdjointFullEstimator`,
  `Papers.«arxiv-2410.00278».tendsto_integral_heCombinedFullEstimator`
* `Papers.«arxiv-2410.00278».exists_bound_variance_heForwardCorrEstimator`,
  `Papers.«arxiv-2410.00278».exists_bound_variance_heAdjointCorrEstimator`,
  `Papers.«arxiv-2410.00278».exists_bound_variance_heCombinedCorrEstimator`
* `Papers.«arxiv-2410.00278».tendsto_variance_heForwardCorrEstimator`,
  `Papers.«arxiv-2410.00278».tendsto_variance_heAdjointCorrEstimator`,
  `Papers.«arxiv-2410.00278».tendsto_variance_heCombinedCorrEstimator`
* `Papers.«arxiv-2410.00278».transportCoeff_add_adjGenApply_le_pinnAdjointLoss`,
  `Papers.«arxiv-2410.00278».tendsto_variance_heForwardCorrEstimator_le_pinnContinuousLoss`,
  `Papers.«arxiv-2410.00278».tendsto_variance_heAdjointCorrEstimator_le_pinnAdjointLoss`,
  `Papers.«arxiv-2410.00278».tendsto_variance_heCombinedCorrEstimator_le_pinnLoss`
-/

public section
noncomputable section
namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-! ### 1. $L^4_0(\mu)$ closure, carré du champ additivity, and adjoint Poisson shifts -/

namespace StationaryItoDiffusion
variable (D : StationaryItoDiffusion μ ℱ W P)

/-- Closure of $L^4_0(\mu)$ under adding $\mathcal{L}\psi_g \in L^4(\mu)$. -/
theorem memLpZero_four_add_genApply {g : 𝒳 → ℝ} (hg : MemLpZero g 4 μ)
    {ψg : ↥D.generatorDomain} (hLψg : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) :
    MemLpZero (fun x ↦ g x + D.genApply ψg x) 4 μ :=
  hg.add (by norm_num) (memLpZero_iff.mpr ⟨hLψg, D.integral_genApply_eq_zero ψg⟩)

/-- Parallelogram bound $\chi_{\Phi + \Psi} \le 2\chi_\Phi + 2\chi_\Psi$ a.e. under $\mu$,
preserving $L^p(\mu)$-membership of $\chi$ under sums. -/
theorem memLp_chi_add {Φ Ψ : ↥D.generatorDomain} {p : ℝ≥0∞}
    (hΦ : MemLp (D.chi Φ) p μ) (hΨ : MemLp (D.chi Ψ) p μ) :
    MemLp (D.chi (Φ + Ψ)) p μ := by
  refine MemLp.mono' ((hΦ.const_mul 2).add (hΨ.const_mul 2))
    (D.measurable_chi (Φ + Ψ)).aestronglyMeasurable ?_
  have hadd (k : κ) : (D.diffGrad (Φ + Ψ) k : 𝒳 → ℝ) =ᵐ[μ]
      fun x ↦ D.diffGrad Φ k x + D.diffGrad Ψ k x := by
    rw [map_add, Pi.add_apply]; exact Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr hadd] with x hx
  rw [Real.norm_of_nonneg (D.chi_nonneg (Φ + Ψ) x), chi_apply, Pi.add_apply]
  have hpt : ∑ k : κ, (D.diffGrad (Φ + Ψ) k x) ^ 2 ≤
      2 * (∑ k : κ, (D.diffGrad Φ k x) ^ 2) + 2 * (∑ k : κ, (D.diffGrad Ψ k x) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hx k]; nlinarith [sq_nonneg (D.diffGrad Φ k x - D.diffGrad Ψ k x)]
  simpa [chi_apply] using hpt

section AdjointPoissonShift
variable {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)

/-- Adjoint Poisson shift $-\mathcal{L}^{-1}(f + \mathcal{L}^*\psi_f^*) =
-\mathcal{L}^{-1} f + (-\mathcal{L}^{-1} \mathcal{L}^*\psi_f^*)$ in $\mathcal{D}(\mathcal{L})$. -/
theorem poissonSol_add_adjGenApply {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (ψf : ↥D.adjointDomain) :
    D.poissonSol hdec (D.memLpZero_add_adjGenApply_self hf ψf) =
      D.poissonSol hdec hf + D.poissonSol hdec (D.memLpZero_adjGenApply ψf) := by
  let hf' := D.memLpZero_add_adjGenApply_self hf ψf
  have hsum : hf'.toMeanZeroLp = hf.toMeanZeroLp + (D.memLpZero_adjGenApply ψf).toMeanZeroLp := by
    apply Subtype.ext
    rw [Submodule.coe_add, MemLpZero.coe_toMeanZeroLp, MemLpZero.coe_toMeanZeroLp,
      MemLpZero.coe_toMeanZeroLp, D.toLp_add_adjGenApply hf.memLp ψf hf'.memLp, Lp.toLp_coeFn]
  apply Subtype.ext
  rw [Submodule.coe_add, D.coe_poissonSol, D.coe_poissonSol, D.coe_poissonSol, hsum, map_add,
    Submodule.coe_add]

/-- $L^4(\mu)$-stability of the forward Poisson solution under the adjoint control-variate shift
$f \mapsto f + \mathcal{L}^*\psi_f^*$. -/
theorem memLp_four_poissonSol_add_adjGenApply {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) {ψf : ↥D.adjointDomain}
    (hL_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ) :
    MemLp ((D.poissonSol hdec (D.memLpZero_add_adjGenApply_self hf ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ)
      4 μ := by
  rw [D.poissonSol_add_adjGenApply hdec hf ψf, Submodule.coe_add]
  exact (hF_L4.add hL_L4).ae_eq (Lp.coeFn_add _ _).symm

/-- $L^p(\mu)$-stability of $\chi$ of the forward Poisson solution under the adjoint shift
$f \mapsto f + \mathcal{L}^*\psi_f^*$. -/
theorem memLp_chi_poissonSol_add_adjGenApply {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) {p : ℝ≥0∞}
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf)) p μ) {ψf : ↥D.adjointDomain}
    (hchiL : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) p μ) :
    MemLp (D.chi (D.poissonSol hdec (D.memLpZero_add_adjGenApply_self hf ψf))) p μ :=
  (D.poissonSol_add_adjGenApply hdec hf ψf).symm ▸ D.memLp_chi_add hchiF hchiL

end AdjointPoissonShift
end StationaryItoDiffusion

/-! ### 2. Full half-Einstein control-variate estimators, integrability, and bias -/

section FullHalfEinsteinEstimators
variable {K : ℕ} {Ω_rep : Type*} (D : StationaryItoDiffusion μ ℱ W P)
  (X : Fin K → ℝ≥0 → Ω_rep → 𝒳) (w : ℝ → ℝ) (f g : 𝒳 → ℝ)

private lemma heForwardCorrEstimator_eq (ψg : ↥D.generatorDomain) :
    heForwardCorrEstimator D X w f g ψg = heEstimator X w f (fun x ↦ g x + D.genApply ψg x) :=
  funext fun _ ↦ funext fun _ ↦ heForwardCorrEstimator_apply ..

private lemma heAdjointCorrEstimator_eq (ψf : ↥D.adjointDomain) :
    heAdjointCorrEstimator D X w f g ψf = heEstimator X w (fun x ↦ f x + D.adjGenApply ψf x) g :=
  funext fun _ ↦ funext fun _ ↦ heAdjointCorrEstimator_apply ..

private lemma heCombinedCorrEstimator_eq (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    heCombinedCorrEstimator D X w f g ψf ψg =
      heForwardCorrEstimator D X w (fun x ↦ f x + D.adjGenApply ψf x) g ψg :=
  funext fun _ ↦ funext fun _ ↦
    (heCombinedCorrEstimator_apply ..).trans (heForwardCorrEstimator_apply ..).symm

/-- Full forward control-variate half-Einstein estimator. -/
def heForwardFullEstimator (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω_rep) : ℝ :=
  staticEstimator X f (ψg : Lp ℝ 2 μ) T ω + heForwardCorrEstimator D X w f g ψg T ω

lemma heForwardFullEstimator_def (ψg : ↥D.generatorDomain) (T : ℝ) :
    heForwardFullEstimator D X w f g ψg T = fun ω ↦
      staticEstimator X f (ψg : Lp ℝ 2 μ) T ω + heForwardCorrEstimator D X w f g ψg T ω := by rfl

@[simp, grind =]
lemma heForwardFullEstimator_apply (ψg : ↥D.generatorDomain) (T : ℝ) (ω : Ω_rep) :
    heForwardFullEstimator D X w f g ψg T ω =
      staticEstimator X f (ψg : Lp ℝ 2 μ) T ω + heForwardCorrEstimator D X w f g ψg T ω := by rfl

/-- Full adjoint control-variate half-Einstein estimator. -/
def heAdjointFullEstimator (ψf : ↥D.adjointDomain) (T : ℝ) (ω : Ω_rep) : ℝ :=
  staticEstimator X g (ψf : Lp ℝ 2 μ) T ω + heAdjointCorrEstimator D X w f g ψf T ω

lemma heAdjointFullEstimator_def (ψf : ↥D.adjointDomain) (T : ℝ) :
    heAdjointFullEstimator D X w f g ψf T = fun ω ↦
      staticEstimator X g (ψf : Lp ℝ 2 μ) T ω + heAdjointCorrEstimator D X w f g ψf T ω := by rfl

@[simp, grind =]
lemma heAdjointFullEstimator_apply (ψf : ↥D.adjointDomain) (T : ℝ) (ω : Ω_rep) :
    heAdjointFullEstimator D X w f g ψf T ω =
      staticEstimator X g (ψf : Lp ℝ 2 μ) T ω + heAdjointCorrEstimator D X w f g ψf T ω := by rfl

/-- Full combined control-variate half-Einstein estimator. -/
def heCombinedFullEstimator (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain)
    (T : ℝ) (ω : Ω_rep) : ℝ :=
  staticEstimator X (ψf : Lp ℝ 2 μ) g T ω + staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
    staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω +
    heCombinedCorrEstimator D X w f g ψf ψg T ω

lemma heCombinedFullEstimator_def (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) (T : ℝ) :
    heCombinedFullEstimator D X w f g ψf ψg T = fun ω ↦
      staticEstimator X (ψf : Lp ℝ 2 μ) g T ω + staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
        staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω +
        heCombinedCorrEstimator D X w f g ψf ψg T ω := by rfl

@[simp, grind =]
lemma heCombinedFullEstimator_apply (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain)
    (T : ℝ) (ω : Ω_rep) :
    heCombinedFullEstimator D X w f g ψf ψg T ω =
      staticEstimator X (ψf : Lp ℝ 2 μ) g T ω + staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
        staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω +
        heCombinedCorrEstimator D X w f g ψf ψg T ω := by rfl

end FullHalfEinsteinEstimators

private lemma tendsto_integral_static_add_of_pos {K : ℕ} [NeZero K]
    {D : StationaryItoDiffusion μ ℱ W P} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {h ψ : 𝒳 → ℝ} (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) {rest : ℝ → Ω_rep → ℝ} {a : ℝ}
    (hrest_int : ∀ {T : ℝ}, 0 < T → Integrable (rest T) P_rep)
    (hrest_lim : Tendsto (fun T : ℝ ↦ ∫ ω, rest T ω ∂P_rep) atTop (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ∫ ω, (staticEstimator X h ψ T ω + rest T ω) ∂P_rep) atTop
      (𝓝 (⟪hh.toLp h, hψ.toLp ψ⟫_ℝ + a)) :=
  (tendsto_const_nhds.add hrest_lim).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ by
    dsimp only
    rw [integral_add (integrable_staticEstimator hrep hh hψ hT.le) (hrest_int hT),
      integral_staticEstimator_eq hrep hh hψ hT])

section HalfEinsteinBiasTheorems
variable {K : ℕ} {D : StationaryItoDiffusion μ ℱ W P} {Ω_rep : Type*} [MeasurableSpace Ω_rep]
  {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
  (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} {f g : 𝒳 → ℝ}
  (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ)
include hrep hf hg

/-- Integrability of the forward half-Einstein correction estimator for $T > 0$. -/
theorem integrable_heForwardCorrEstimator (hw : ContinuousOn w (Icc 0 1))
    (ψg : ↥D.generatorDomain) {T : ℝ} (hT : 0 < T) :
    Integrable (heForwardCorrEstimator D X w f g ψg T) P_rep :=
  (heForwardCorrEstimator_eq D X w f g ψg).symm ▸
    integrable_heEstimator hrep hw hf (D.memLpZero_add_genApply hg ψg) hT

/-- Integrability of the adjoint half-Einstein correction estimator for $T > 0$. -/
theorem integrable_heAdjointCorrEstimator (hw : ContinuousOn w (Icc 0 1))
    (ψf : ↥D.adjointDomain) {T : ℝ} (hT : 0 < T) :
    Integrable (heAdjointCorrEstimator D X w f g ψf T) P_rep :=
  (heAdjointCorrEstimator_eq D X w f g ψf).symm ▸
    integrable_heEstimator hrep hw (D.memLpZero_add_adjGenApply_self hf ψf) hg hT

/-- Integrability of the combined half-Einstein correction estimator for $T > 0$. -/
theorem integrable_heCombinedCorrEstimator (hw : ContinuousOn w (Icc 0 1))
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) {T : ℝ} (hT : 0 < T) :
    Integrable (heCombinedCorrEstimator D X w f g ψf ψg T) P_rep :=
  (heCombinedCorrEstimator_eq D X w f g ψf ψg).symm ▸
    integrable_heForwardCorrEstimator hrep (D.memLpZero_add_adjGenApply_self hf ψf) hg hw ψg hT

section AsymptoticUnbiasedness
variable [NeZero K] {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)

/-- Asymptotic unbiasedness of the full forward control-variate half-Einstein estimator. -/
theorem tendsto_integral_heForwardFullEstimator (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψg : ↥D.generatorDomain) :
    Tendsto (fun T : ℝ ↦ ∫ ω, heForwardFullEstimator D X w f g ψg T ω ∂P_rep)
      atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  rw [D.transportCoeff_eq_forward_cv hdec hf hg ψg, ← Lp.toLp_coeFn (ψg : Lp ℝ 2 μ)]
  simpa only [heForwardFullEstimator_apply] using
    tendsto_integral_static_add_of_pos hrep hf.memLp (Lp.memLp _)
      (integrable_heForwardCorrEstimator hrep hf hg hw ψg)
      (tendsto_expect_heForwardCorrEstimator hrep hf hg hdec hw hw0 ψg)

/-- Asymptotic unbiasedness of the full adjoint control-variate half-Einstein estimator. -/
theorem tendsto_integral_heAdjointFullEstimator (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψf : ↥D.adjointDomain) :
    Tendsto (fun T : ℝ ↦ ∫ ω, heAdjointFullEstimator D X w f g ψf T ω ∂P_rep)
      atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  rw [D.transportCoeff_eq_adjoint_cv hdec hf hg ψf,
    real_inner_comm (hg.memLp.toLp g) (ψf : Lp ℝ 2 μ), ← Lp.toLp_coeFn (ψf : Lp ℝ 2 μ)]
  simpa only [heAdjointFullEstimator_apply] using
    tendsto_integral_static_add_of_pos hrep hg.memLp (Lp.memLp _)
      (integrable_heAdjointCorrEstimator hrep hf hg hw ψf)
      (tendsto_expect_heAdjointCorrEstimator hrep hf hg hdec hw hw0 ψf)

/-- Asymptotic unbiasedness of the full combined control-variate half-Einstein estimator. -/
theorem tendsto_integral_heCombinedFullEstimator (hw : ContinuousOn w (Icc 0 1))
    (hw0 : w 0 = 1) (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    Tendsto (fun T : ℝ ↦ ∫ ω, heCombinedFullEstimator D X w f g ψf ψg T ω ∂P_rep)
      atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  have hi {h ψ : 𝒳 → ℝ} (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) {T : ℝ} (hT : 0 < T) :=
    integrable_staticEstimator hrep hh hψ hT.le
  have h3 {T : ℝ} (hT : 0 < T) := integrable_heCombinedCorrEstimator hrep hf hg hw ψf ψg hT
  rw [D.transportCoeff_eq_combined_cv hdec hf hg ψf ψg, add_assoc, add_assoc]
  simpa only [heCombinedFullEstimator_apply, Pi.add_apply, add_assoc, Lp.toLp_coeFn] using
    tendsto_integral_static_add_of_pos hrep (Lp.memLp (ψf : Lp ℝ 2 μ)) hg.memLp
      (fun hT ↦ (hi hf.memLp (Lp.memLp _) hT).add ((hi (Lp.memLp _) (Lp.memLp _) hT).add (h3 hT)))
      (tendsto_integral_static_add_of_pos hrep hf.memLp (Lp.memLp (ψg : Lp ℝ 2 μ))
        (fun hT ↦ (hi (Lp.memLp _) (Lp.memLp _) hT).add (h3 hT))
        (tendsto_integral_static_add_of_pos hrep (Lp.memLp (ψf : Lp ℝ 2 μ))
          (Lp.memLp (D.genApply ψg)) h3
          (tendsto_expect_heCombinedCorrEstimator hrep hf hg hdec hw hw0 ψf ψg)))

/-- Asymptotic $O(T^{-1})$ bias rate for the full forward control-variate half-Einstein estimator.
-/
theorem isBigO_expect_heForwardFullEstimator_sub_transportCoeff
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hw0 : w 0 = 1) (ψg : ↥D.generatorDomain) :
    (fun T : ℝ ↦ (∫ ω, heForwardFullEstimator D X w f g ψg T ω ∂P_rep) -
      D.transportCoeff hdec hf hg) =O[atTop] (fun T : ℝ ↦ T⁻¹) := by
  have hcorr := isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn hdec hrep hw hw0 hf
    (D.memLpZero_add_genApply hg ψg)
  refine hcorr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [heForwardFullEstimator_def, integral_add (integrable_staticEstimator hrep hf.memLp
    (Lp.memLp _) hT.le) (integrable_heForwardCorrEstimator hrep hf hg hw.continuousOn ψg hT),
    integral_staticEstimator_eq hrep hf.memLp (Lp.memLp _) hT, Lp.toLp_coeFn,
    D.transportCoeff_eq_forward_cv hdec hf hg ψg, heForwardCorrEstimator_eq]; ring

/-- Asymptotic $O(T^{-1})$ bias rate for the full adjoint control-variate half-Einstein estimator.
-/
theorem isBigO_expect_heAdjointFullEstimator_sub_transportCoeff
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hw0 : w 0 = 1) (ψf : ↥D.adjointDomain) :
    (fun T : ℝ ↦ (∫ ω, heAdjointFullEstimator D X w f g ψf T ω ∂P_rep) -
      D.transportCoeff hdec hf hg) =O[atTop] (fun T : ℝ ↦ T⁻¹) := by
  have hcorr := isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn hdec hrep hw hw0
    (D.memLpZero_add_adjGenApply_self hf ψf) hg
  refine hcorr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [heAdjointFullEstimator_def, integral_add (integrable_staticEstimator hrep hg.memLp
    (Lp.memLp _) hT.le) (integrable_heAdjointCorrEstimator hrep hf hg hw.continuousOn ψf hT),
    integral_staticEstimator_eq hrep hg.memLp (Lp.memLp _) hT, Lp.toLp_coeFn,
    real_inner_comm (ψf : Lp ℝ 2 μ) (hg.memLp.toLp g),
    D.transportCoeff_eq_adjoint_cv hdec hf hg ψf, heAdjointCorrEstimator_eq]; ring

/-- Asymptotic $O(T^{-1})$ bias rate for the full combined control-variate half-Einstein estimator.
-/
theorem isBigO_expect_heCombinedFullEstimator_sub_transportCoeff
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hw0 : w 0 = 1)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    (fun T : ℝ ↦ (∫ ω, heCombinedFullEstimator D X w f g ψf ψg T ω ∂P_rep) -
      D.transportCoeff hdec hf hg) =O[atTop] (fun T : ℝ ↦ T⁻¹) := by
  have hcorr := isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn hdec hrep hw hw0
    (D.memLpZero_add_adjGenApply_self hf ψf) (D.memLpZero_add_genApply hg ψg)
  refine hcorr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hi {h ψ : 𝒳 → ℝ} (hh : MemLp h 2 μ) (hψ : MemLp ψ 2 μ) :=
    integrable_staticEstimator hrep hh hψ hT.le
  have h1 := hi (Lp.memLp (ψf : Lp ℝ 2 μ)) hg.memLp
  have h2 := hi hf.memLp (Lp.memLp (ψg : Lp ℝ 2 μ))
  have h3 := hi (Lp.memLp (ψf : Lp ℝ 2 μ)) (Lp.memLp (D.genApply ψg))
  have h4 := integrable_heCombinedCorrEstimator hrep hf hg hw.continuousOn ψf ψg hT
  have h12 : Integrable (fun ω ↦ staticEstimator X (ψf : Lp ℝ 2 μ) g T ω +
      staticEstimator X f (ψg : Lp ℝ 2 μ) T ω) P_rep := h1.add h2
  have h123 : Integrable (fun ω ↦ staticEstimator X (ψf : Lp ℝ 2 μ) g T ω +
      staticEstimator X f (ψg : Lp ℝ 2 μ) T ω +
      staticEstimator X (ψf : Lp ℝ 2 μ) (D.genApply ψg) T ω) P_rep := h12.add h3
  simp only [heCombinedFullEstimator_apply]
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
    integral_staticEstimator_eq hrep (Lp.memLp (ψf : Lp ℝ 2 μ)) hg.memLp hT,
    integral_staticEstimator_eq hrep hf.memLp (Lp.memLp (ψg : Lp ℝ 2 μ)) hT,
    integral_staticEstimator_eq hrep (Lp.memLp (ψf : Lp ℝ 2 μ)) (Lp.memLp (D.genApply ψg)) hT,
    Lp.toLp_coeFn, Lp.toLp_coeFn, Lp.toLp_coeFn,
    D.transportCoeff_eq_combined_cv hdec hf hg ψf ψg, heCombinedCorrEstimator_eq,
    heForwardCorrEstimator_eq]; ring

end AsymptoticUnbiasedness
end HalfEinsteinBiasTheorems

/-! ### 3. Half-Einstein control-variate variance corollaries -/

section ControlVariateHEVariance
variable {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
  (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
  [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
  (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1))
  {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
  (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
  (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
  (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 4 μ)
  (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
include hrep hw hF_L4 hG_L4 hchiF hchiG

/-- Uniform variance bound for $T \ge 1$ of the forward control-variate half-Einstein estimator.
-/
theorem exists_bound_variance_heForwardCorrEstimator (ψg : ↥D.generatorDomain)
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    ∃ V ≥ 0, ∀ T ≥ (1 : ℝ), variance (heForwardCorrEstimator D X w f g ψg T) P_rep ≤ V :=
  (heForwardCorrEstimator_eq D X w f g ψg).symm ▸
    exists_bound_variance_heEstimator hdec hrep hw hf
      (D.memLpZero_four_add_genApply hg hLψg_L4) hF_L4
      (D.memLp_four_poissonSol_add_genApply hdec hg.to_two hG_L4 hψg_L4)
      hchiF (D.memLp_chi_poissonSol_add_genApply hdec hg.to_two hchiG hchiψg)

/-- Exact asymptotic variance of the forward control-variate half-Einstein estimator. -/
theorem tendsto_variance_heForwardCorrEstimator (ψg : ↥D.generatorDomain)
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    Tendsto (fun T : ℝ ↦ variance (heForwardCorrEstimator D X w f g ψg T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        D.transportCoeff hdec (D.memLpZero_add_genApply hg.to_two ψg)
          (D.memLpZero_add_genApply hg.to_two ψg))) :=
  (heForwardCorrEstimator_eq D X w f g ψg).symm ▸
    tendsto_variance_heEstimator hdec hrep hw hf
      (D.memLpZero_four_add_genApply hg hLψg_L4) hF_L4
      (D.memLp_four_poissonSol_add_genApply hdec hg.to_two hG_L4 hψg_L4)
      hchiF (D.memLp_chi_poissonSol_add_genApply hdec hg.to_two hchiG hchiψg)

/-- Uniform variance bound for $T \ge 1$ of the adjoint control-variate half-Einstein estimator.
-/
theorem exists_bound_variance_heAdjointCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ) :
    ∃ V ≥ 0, ∀ T ≥ (1 : ℝ), variance (heAdjointCorrEstimator D X w f g ψf T) P_rep ≤ V :=
  (heAdjointCorrEstimator_eq D X w f g ψf).symm ▸
    exists_bound_variance_heEstimator hdec hrep hw
      (D.memLpZero_four_add_adjGenApply hf hLψf_L4) hg
      (D.memLp_four_poissonSol_add_adjGenApply hdec hf.to_two hF_L4 hLinv_L4) hG_L4
      (D.memLp_chi_poissonSol_add_adjGenApply hdec hf.to_two hchiF hchiLinv) hchiG

/-- Exact asymptotic variance of the adjoint control-variate half-Einstein estimator. -/
theorem tendsto_variance_heAdjointCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ) :
    Tendsto (fun T : ℝ ↦ variance (heAdjointCorrEstimator D X w f g ψf T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) *
        D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf.to_two ψf)
          (D.memLpZero_add_adjGenApply_self hf.to_two ψf) *
        D.transportCoeff hdec hg.to_two hg.to_two)) :=
  (heAdjointCorrEstimator_eq D X w f g ψf).symm ▸
    tendsto_variance_heEstimator hdec hrep hw
      (D.memLpZero_four_add_adjGenApply hf hLψf_L4) hg
      (D.memLp_four_poissonSol_add_adjGenApply hdec hf.to_two hF_L4 hLinv_L4) hG_L4
      (D.memLp_chi_poissonSol_add_adjGenApply hdec hf.to_two hchiF hchiLinv) hchiG

/-- Uniform variance bound for $T \ge 1$ of the combined control-variate half-Einstein estimator.
-/
theorem exists_bound_variance_heCombinedCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ)
    (ψg : ↥D.generatorDomain) (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    ∃ V ≥ 0, ∀ T ≥ (1 : ℝ), variance (heCombinedCorrEstimator D X w f g ψf ψg T) P_rep ≤ V :=
  (heCombinedCorrEstimator_eq D X w f g ψf ψg).symm ▸
    exists_bound_variance_heForwardCorrEstimator hdec hrep hw
      (D.memLpZero_four_add_adjGenApply hf hLψf_L4) hg
      (D.memLp_four_poissonSol_add_adjGenApply hdec hf.to_two hF_L4 hLinv_L4) hG_L4
      (D.memLp_chi_poissonSol_add_adjGenApply hdec hf.to_two hchiF hchiLinv) hchiG
      ψg hψg_L4 hLψg_L4 hchiψg

/-- Exact asymptotic variance of the combined control-variate half-Einstein estimator. -/
theorem tendsto_variance_heCombinedCorrEstimator (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ)
    (ψg : ↥D.generatorDomain) (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    Tendsto (fun T : ℝ ↦ variance (heCombinedCorrEstimator D X w f g ψf ψg T) P_rep) atTop
      (𝓝 (4 * heWeightFactor w / (K : ℝ) *
        D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf.to_two ψf)
          (D.memLpZero_add_adjGenApply_self hf.to_two ψf) *
        D.transportCoeff hdec (D.memLpZero_add_genApply hg.to_two ψg)
          (D.memLpZero_add_genApply hg.to_two ψg))) :=
  (heCombinedCorrEstimator_eq D X w f g ψf ψg).symm ▸
    tendsto_variance_heForwardCorrEstimator hdec hrep hw
      (D.memLpZero_four_add_adjGenApply hf hLψf_L4) hg
      (D.memLp_four_poissonSol_add_adjGenApply hdec hf.to_two hF_L4 hLinv_L4) hG_L4
      (D.memLp_chi_poissonSol_add_adjGenApply hdec hf.to_two hchiF hchiLinv) hchiG
      ψg hψg_L4 hLψg_L4 hchiψg

end ControlVariateHEVariance

/-! ### 4. Half-Einstein PINN residual loss bounds on asymptotic variances -/

section HEPinnBounds

/-- Nonnegativity of the half-Einstein variance weight factor $\zeta_w \ge 0$. -/
theorem heWeightFactor_nonneg (w : ℝ → ℝ) : 0 ≤ heWeightFactor w := by
  rw [heWeightFactor_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ hv ↦
    mul_nonneg (sub_nonneg.mpr hv.2) (sq_nonneg _)

/-- Upper bound on the adjoint residual transport coefficient by the continuous adjoint PINN loss.
-/
theorem transportCoeff_add_adjGenApply_le_pinnAdjointLoss (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    (ψf : ↥D.adjointDomain) :
    D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf)
      (D.memLpZero_add_adjGenApply_self hf ψf) ≤ (L / lam) * pinnAdjointLoss D f ψf := by
  refine (D.transportCoeff_self_le hdec (D.memLpZero_add_adjGenApply_self hf ψf)).trans_eq ?_
  rw [norm_sq_add_adjGenApply_eq_pinnAdjointLoss D hf ψf]

/-- Bound on the forward half-Einstein asymptotic variance limit by the forward PINN loss. -/
theorem heForwardVarLimit_le_pinnContinuousLoss (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) (w : ℝ → ℝ) (K : ℕ)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) (ψg : ↥D.generatorDomain) :
    4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf hf *
      D.transportCoeff hdec (D.memLpZero_add_genApply hg ψg) (D.memLpZero_add_genApply hg ψg) ≤
    4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf hf *
      ((L / lam) * pinnContinuousLoss D g ψg) :=
  mul_le_mul_of_nonneg_left (transportCoeff_add_genApply_le_pinnContinuousLoss D hdec hg ψg)
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w))
      (Nat.cast_nonneg K)) (D.transportCoeff_self_nonneg hdec hf))

/-- Bound on the adjoint half-Einstein asymptotic variance limit by the adjoint PINN loss. -/
theorem heAdjointVarLimit_le_pinnAdjointLoss (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) (w : ℝ → ℝ) (K : ℕ)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) (ψf : ↥D.adjointDomain) :
    4 * heWeightFactor w / (K : ℝ) *
      D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf)
        (D.memLpZero_add_adjGenApply_self hf ψf) * D.transportCoeff hdec hg hg ≤
    4 * heWeightFactor w / (K : ℝ) * ((L / lam) * pinnAdjointLoss D f ψf) *
      D.transportCoeff hdec hg hg :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (transportCoeff_add_adjGenApply_le_pinnAdjointLoss D hdec hf ψf)
      (div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w)) (Nat.cast_nonneg K)))
    (D.transportCoeff_self_nonneg hdec hg)

/-- Bound on the combined half-Einstein asymptotic variance limit by the product of the adjoint
and forward PINN losses. -/
theorem heCombinedVarLimit_le_pinnLoss (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) (w : ℝ → ℝ) (K : ℕ)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ)
    (ψf : ↥D.adjointDomain) (ψg : ↥D.generatorDomain) :
    4 * heWeightFactor w / (K : ℝ) *
      D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf)
        (D.memLpZero_add_adjGenApply_self hf ψf) *
      D.transportCoeff hdec (D.memLpZero_add_genApply hg ψg) (D.memLpZero_add_genApply hg ψg) ≤
    4 * heWeightFactor w / (K : ℝ) *
      ((L / lam) ^ 2 * pinnAdjointLoss D f ψf * pinnContinuousLoss D g ψg) := by
  have hpref : 0 ≤ 4 * heWeightFactor w / (K : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w)) (Nat.cast_nonneg K)
  have hprod : D.transportCoeff hdec (D.memLpZero_add_adjGenApply_self hf ψf)
        (D.memLpZero_add_adjGenApply_self hf ψf) *
      D.transportCoeff hdec (D.memLpZero_add_genApply hg ψg) (D.memLpZero_add_genApply hg ψg) ≤
      ((L / lam) * pinnAdjointLoss D f ψf) * ((L / lam) * pinnContinuousLoss D g ψg) :=
    mul_le_mul (transportCoeff_add_adjGenApply_le_pinnAdjointLoss D hdec hf ψf)
      (transportCoeff_add_genApply_le_pinnContinuousLoss D hdec hg ψg)
      (D.transportCoeff_self_nonneg hdec _)
      (mul_nonneg (div_nonneg hdec.L_nonneg hdec.lam_pos.le) (pinnAdjointLoss_nonneg D f ψf))
  rw [mul_assoc (4 * heWeightFactor w / (K : ℝ))]
  exact (mul_le_mul_of_nonneg_left hprod hpref).trans_eq (by ring)

section AsymptoticPinnBounds
variable {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ}
  (hdec : SemigroupDecayL2 μ D.semigroup L lam) {K : ℕ} [NeZero K] {Ω_rep : Type*}
  [MeasurableSpace Ω_rep] {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep}
  (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Icc 0 1))
  {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
  (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
  (hG_L4 : MemLp ((D.poissonSol hdec hg.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
  (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 4 μ)
  (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 4 μ)
include hrep hw hF_L4 hG_L4 hchiF hchiG

/-- Asymptotic variance limit of the forward half-Einstein estimator bounded above by the forward
continuous PINN loss. -/
theorem tendsto_variance_heForwardCorrEstimator_le_pinnContinuousLoss (ψg : ↥D.generatorDomain)
    (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    ∃ V ≥ 0, Tendsto (fun T : ℝ ↦ variance (heForwardCorrEstimator D X w f g ψg T) P_rep)
        atTop (𝓝 V) ∧
      V ≤ 4 * heWeightFactor w / (K : ℝ) * D.transportCoeff hdec hf.to_two hf.to_two *
        ((L / lam) * pinnContinuousLoss D g ψg) :=
  ⟨_, mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w))
      (Nat.cast_nonneg K)) (D.transportCoeff_self_nonneg hdec hf.to_two))
      (D.transportCoeff_self_nonneg hdec _),
    tendsto_variance_heForwardCorrEstimator hdec hrep hw hf hg hF_L4 hG_L4 hchiF hchiG
      ψg hψg_L4 hLψg_L4 hchiψg,
    heForwardVarLimit_le_pinnContinuousLoss D hdec w K hf.to_two hg.to_two ψg⟩

/-- Asymptotic variance limit of the adjoint half-Einstein estimator bounded above by the adjoint
continuous PINN loss. -/
theorem tendsto_variance_heAdjointCorrEstimator_le_pinnAdjointLoss (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ) :
    ∃ V ≥ 0, Tendsto (fun T : ℝ ↦ variance (heAdjointCorrEstimator D X w f g ψf T) P_rep)
        atTop (𝓝 V) ∧
      V ≤ 4 * heWeightFactor w / (K : ℝ) * ((L / lam) * pinnAdjointLoss D f ψf) *
        D.transportCoeff hdec hg.to_two hg.to_two :=
  ⟨_, mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w))
      (Nat.cast_nonneg K)) (D.transportCoeff_self_nonneg hdec _))
      (D.transportCoeff_self_nonneg hdec hg.to_two),
    tendsto_variance_heAdjointCorrEstimator hdec hrep hw hf hg hF_L4 hG_L4 hchiF hchiG
      ψf hLψf_L4 hLinv_L4 hchiLinv,
    heAdjointVarLimit_le_pinnAdjointLoss D hdec w K hf.to_two hg.to_two ψf⟩

/-- Asymptotic variance limit of the combined half-Einstein estimator bounded above by the product
of the adjoint and forward continuous PINN losses. -/
theorem tendsto_variance_heCombinedCorrEstimator_le_pinnLoss (ψf : ↥D.adjointDomain)
    (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ)
    (ψg : ↥D.generatorDomain) (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ) :
    ∃ V ≥ 0, Tendsto (fun T : ℝ ↦ variance (heCombinedCorrEstimator D X w f g ψf ψg T) P_rep)
        atTop (𝓝 V) ∧
      V ≤ 4 * heWeightFactor w / (K : ℝ) *
        ((L / lam) ^ 2 * pinnAdjointLoss D f ψf * pinnContinuousLoss D g ψg) :=
  ⟨_, mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (heWeightFactor_nonneg w))
      (Nat.cast_nonneg K)) (D.transportCoeff_self_nonneg hdec _))
      (D.transportCoeff_self_nonneg hdec _),
    tendsto_variance_heCombinedCorrEstimator hdec hrep hw hf hg hF_L4 hG_L4 hchiF hchiG
      ψf hLψf_L4 hLinv_L4 hchiLinv ψg hψg_L4 hLψg_L4 hchiψg,
    heCombinedVarLimit_le_pinnLoss D hdec w K hf.to_two hg.to_two ψf ψg⟩

/-- Exact forward PINN zero-loss vanishing of the forward half-Einstein asymptotic variance. -/
theorem tendsto_variance_heForwardCorrEstimator_zero_of_pinnContinuousLoss_eq_zero
    (ψg : ↥D.generatorDomain) (hψg_L4 : MemLp ((ψg : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hLψg_L4 : MemLp (D.genApply ψg : 𝒳 → ℝ) 4 μ) (hchiψg : MemLp (D.chi ψg) 4 μ)
    (hloss : pinnContinuousLoss D g ψg = 0) :
    Tendsto (fun T : ℝ ↦ variance (heForwardCorrEstimator D X w f g ψg T) P_rep)
      atTop (𝓝 0) := by
  obtain ⟨V, hV0, hlim, hle⟩ :=
    tendsto_variance_heForwardCorrEstimator_le_pinnContinuousLoss hdec hrep hw hf hg hF_L4
      hG_L4 hchiF hchiG ψg hψg_L4 hLψg_L4 hchiψg
  rw [hloss, mul_zero, mul_zero] at hle; rwa [le_antisymm hle hV0] at hlim

/-- Exact adjoint PINN zero-loss vanishing of the adjoint half-Einstein asymptotic variance. -/
theorem tendsto_variance_heAdjointCorrEstimator_zero_of_pinnAdjointLoss_eq_zero
    (ψf : ↥D.adjointDomain) (hLψf_L4 : MemLp (D.adjGenApply ψf : 𝒳 → ℝ) 4 μ)
    (hLinv_L4 : MemLp ((D.poissonSol hdec (D.memLpZero_adjGenApply ψf) : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiLinv : MemLp (D.chi (D.poissonSol hdec (D.memLpZero_adjGenApply ψf))) 4 μ)
    (hloss : pinnAdjointLoss D f ψf = 0) :
    Tendsto (fun T : ℝ ↦ variance (heAdjointCorrEstimator D X w f g ψf T) P_rep)
      atTop (𝓝 0) := by
  obtain ⟨V, hV0, hlim, hle⟩ :=
    tendsto_variance_heAdjointCorrEstimator_le_pinnAdjointLoss hdec hrep hw hf hg hF_L4
      hG_L4 hchiF hchiG ψf hLψf_L4 hLinv_L4 hchiLinv
  rw [hloss, mul_zero, mul_zero, zero_mul] at hle; rwa [le_antisymm hle hV0] at hlim

end AsymptoticPinnBounds
end HEPinnBounds

end Papers.arxiv_2410_00278
end
end
