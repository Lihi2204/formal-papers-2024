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

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2410_00278.GreenKubo

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PINN Poisson Residuals and 2D Underdamped Langevin Dynamics

Formalization of Sections 4.1–4.2 and Appendix D of `arXiv:2410.00278v1` under standard Lean
axioms: continuous/adjoint/discrete PINN Poisson losses (`pinnContinuousLoss`, `pinnAdjointLoss`,
`pinnDiscreteLoss`), phase space $\mathbb{T}^2 \times \mathbb{R}^2$, potential
`langevinPotential`, Gibbs measure `langevinGibbsMeasure`, generator `langevinGenerator`,
mobility observable `langevinMobilityObs`, and 7-node featurization `langevinFeaturization`.

## Main declarations

* `pinnAdjointLoss`, `pinnDiscreteLoss`, `pinnContinuousLoss_eq_norm_sq`,
  `pinnContinuousLoss_eq_zero_iff_eq_poissonSol_add_const`
* `LangevinTorus`, `LangevinPhaseSpace`, `langevinPotential`, `langevinHamiltonian`,
  `langevinGibbsMeasure`, `isProbabilityMeasure_langevinGibbsMeasure`
* `langevinGenerator`, `langevinGenerator_eq`, `bilinearCarreDuChamp_langevinGenerator`,
  `langevinMobilityObs`, `memLpZero_langevinMobilityObs`, `langevinFeaturization`,
  `contDiff_langevinFeaturizationLift`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Sections 4.1–4.2 and Appendix D.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 1. PINN Poisson residual losses -/

section PINNLosses

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ] {κ : Type*}
  [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ₀}
  {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}

/-- Adjoint continuous-level PINN residual loss
$\mathscr{L}^*(\phi^*) = \int_{\mathcal{X}} (\mathcal{L}^* \phi^*(x) + f(x))^2\,\mu(\mathrm{d}x)$.
-/
def pinnAdjointLoss (D : StationaryItoDiffusion μ ℱ W P) (f : 𝒳 → ℝ) (ϕ : ↥D.adjointDomain) :
    ℝ := ∫ x, (D.adjGenApply ϕ x + f x) ^ 2 ∂μ
@[simp, grind =] lemma pinnAdjointLoss_apply (D : StationaryItoDiffusion μ ℱ W P) (f : 𝒳 → ℝ)
    (ϕ : ↥D.adjointDomain) :
    pinnAdjointLoss D f ϕ = ∫ x, (D.adjGenApply ϕ x + f x) ^ 2 ∂μ := by rfl

/-- Nonnegativity of the adjoint continuous-level PINN residual loss. -/
theorem pinnAdjointLoss_nonneg (D : StationaryItoDiffusion μ ℱ W P) (f : 𝒳 → ℝ)
    (ϕ : ↥D.adjointDomain) : 0 ≤ pinnAdjointLoss D f ϕ := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of the forward continuous-level PINN residual loss. -/
theorem pinnContinuousLoss_nonneg (D : StationaryItoDiffusion μ ℱ W P) (f : 𝒳 → ℝ)
    (ψ : ↥D.generatorDomain) : 0 ≤ pinnContinuousLoss D f ψ :=
  pinnContinuousLoss_apply D f ψ ▸ integral_nonneg fun _ ↦ sq_nonneg _

omit [IsProbabilityMeasure μ] in
private lemma integral_add_sq_eq_norm_sq (u : Lp ℝ 2 μ) {g : 𝒳 → ℝ} (hg : MemLp g 2 μ) :
    ∫ x, (u x + g x) ^ 2 ∂μ = ‖u + hg.toLp g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u (hg.toLp g), hg.coeFn_toLp] with x hx1 hx2
  rw [hx1, Pi.add_apply, hx2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- $L^2(\mu)$-norm-squared identity $\mathscr{L}(\psi) = \lVert \mathcal{L}\psi + g \rVert^2$. -/
theorem pinnContinuousLoss_eq_norm_sq (D : StationaryItoDiffusion μ ℱ W P) {g : 𝒳 → ℝ}
    (hg : MemLp g 2 μ) (ψ : ↥D.generatorDomain) :
    pinnContinuousLoss D g ψ = ‖D.genApply ψ + hg.toLp g‖ ^ 2 :=
  pinnContinuousLoss_apply D g ψ ▸ integral_add_sq_eq_norm_sq (D.genApply ψ) hg

/-- $L^2(\mu)$-norm identity $\mathscr{L}^*(\phi) = \lVert \mathcal{L}^*\phi + f \rVert^2$. -/
theorem pinnAdjointLoss_eq_norm_sq (D : StationaryItoDiffusion μ ℱ W P) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 μ) (ϕ : ↥D.adjointDomain) :
    pinnAdjointLoss D f ϕ = ‖D.adjGenApply ϕ + hf.toLp f‖ ^ 2 :=
  pinnAdjointLoss_apply D f ϕ ▸ integral_add_sq_eq_norm_sq (D.adjGenApply ϕ) hf

/-- Zero-loss characterization $\mathscr{L}(\psi) = 0 \iff \mathcal{L}\psi = -g$ in $L^2(\mu)$. -/
theorem pinnContinuousLoss_eq_zero_iff (D : StationaryItoDiffusion μ ℱ W P) {g : 𝒳 → ℝ}
    (hg : MemLp g 2 μ) (ψ : ↥D.generatorDomain) :
    pinnContinuousLoss D g ψ = 0 ↔ D.genApply ψ = -hg.toLp g := by
  rw [pinnContinuousLoss_eq_norm_sq D hg ψ, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg]

/-- Under exponential decay on $L^2_0(\mu)$, $\mathscr{L}(\psi) = 0$ for $g \in L^2_0(\mu)$ iff
$\psi$ equals $-\mathcal{L}^{-1} g$ up to an additive constant in $L^2(\mu)$. -/
theorem pinnContinuousLoss_eq_zero_iff_eq_poissonSol_add_const
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ)
    (ψ : ↥D.generatorDomain) :
    pinnContinuousLoss D g ψ = 0 ↔
      ∃ c : ℝ, (ψ : Lp ℝ 2 μ) = (D.poissonSol hdec hg : Lp ℝ 2 μ) + constLpTwo μ c := by
  rw [pinnContinuousLoss_eq_zero_iff D hg.memLp ψ]
  let oneDom : ↥D.generatorDomain := ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩
  constructor
  · intro hgen
    let c : ℝ := ∫ x, (ψ : Lp ℝ 2 μ) x ∂μ
    let ψ₀ : ↥D.generatorDomain := ψ - c • oneDom
    have hψ₀_zero : (ψ₀ : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ :=
      (show (ψ₀ : Lp ℝ 2 μ) = (meanZeroProjLp μ (ψ : Lp ℝ 2 μ) : Lp ℝ 2 μ) by
        rw [coe_meanZeroProjLp_eq_sub, constLpTwo_smul]; rfl) ▸ (meanZeroProjLp μ _).2
    have hψ₀_eq : -D.genApply ψ₀ = hg.memLp.toLp g := by
      dsimp only [ψ₀]; rw [D.genApply_sub, D.genApply_smul, D.genApply_constLpTwo_one,
        smul_zero, sub_zero, hgen, neg_neg]
    have hcoe : (ψ : Lp ℝ 2 μ) - c • constLpTwo μ 1 = (D.poissonSol hdec hg : Lp ℝ 2 μ) :=
      congrArg Subtype.val (D.eq_poissonSol_of_neg_genApply_eq hdec hg hψ₀_zero hψ₀_eq)
    rw [← constLpTwo_smul] at hcoe; exact ⟨c, eq_add_of_sub_eq hcoe⟩
  · rintro ⟨c, hc⟩
    have hdom : ψ = D.poissonSol hdec hg + c • oneDom := Subtype.ext (by
      change (ψ : Lp ℝ 2 μ) = (D.poissonSol hdec hg : Lp ℝ 2 μ) + c • constLpTwo μ 1
      rwa [← constLpTwo_smul])
    rw [hdom, D.genApply_add, D.genApply_smul, D.genApply_constLpTwo_one, smul_zero, add_zero]
    exact neg_eq_iff_eq_neg.mp (D.neg_genApply_poissonSol hdec hg)

/-- Uniqueness of zero-loss solutions in $L^2_0(\mu)$. -/
theorem pinnContinuousLoss_eq_zero_iff_eq_poissonSol (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) {g : 𝒳 → ℝ} (hg : MemLpZero g 2 μ)
    {ψ : ↥D.generatorDomain} (hψ : (ψ : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ) :
    pinnContinuousLoss D g ψ = 0 ↔ ψ = D.poissonSol hdec hg := by
  rw [pinnContinuousLoss_eq_zero_iff D hg.memLp ψ]
  exact ⟨fun h ↦ D.eq_poissonSol_of_neg_genApply_eq hdec hg hψ (by rw [h, neg_neg]),
    fun h ↦ h ▸ neg_eq_iff_eq_neg.mp (D.neg_genApply_poissonSol hdec hg)⟩

/-- Zero-loss characterization
$\mathscr{L}^*(\phi) = 0 \iff \mathcal{L}^*\phi = -f$ in $L^2(\mu)$. -/
theorem pinnAdjointLoss_eq_zero_iff (D : StationaryItoDiffusion μ ℱ W P) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 μ) (ϕ : ↥D.adjointDomain) :
    pinnAdjointLoss D f ϕ = 0 ↔ D.adjGenApply ϕ = -hf.toLp f := by
  rw [pinnAdjointLoss_eq_norm_sq D hf ϕ, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg]

/-- Uniqueness of zero-loss adjoint solutions in $L^2_0(\mu)$. -/
theorem pinnAdjointLoss_eq_zero_iff_eq_adjPoissonSol (D : StationaryItoDiffusion μ ℱ W P)
    {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam) {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ)
    {ϕ : ↥D.adjointDomain} (hϕ : (ϕ : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ) :
    pinnAdjointLoss D f ϕ = 0 ↔ ϕ = D.adjPoissonSol hdec hf := by
  rw [pinnAdjointLoss_eq_zero_iff D hf.memLp ϕ]
  exact ⟨fun h ↦ D.eq_adjPoissonSol_of_neg_adjGenApply_eq hdec hf hϕ (by rw [h, neg_neg]),
    fun h ↦ h ▸ neg_eq_iff_eq_neg.mp (D.neg_adjGenApply_adjPoissonSol hdec hf)⟩

/-- Empirical collocation PINN loss
$\frac{1}{N}\sum_{n=1}^N (\mathcal{L}^\Delta \phi(x^n) + f(x^n))^2$. -/
def pinnDiscreteLoss {𝒳₀ : Type*} {N : ℕ} (L_delta_phi f : 𝒳₀ → ℝ) (pts : Fin N → 𝒳₀) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, (L_delta_phi (pts n) + f (pts n)) ^ 2
@[simp, grind =] lemma pinnDiscreteLoss_apply {𝒳₀ : Type*} {N : ℕ} (L_delta_phi f : 𝒳₀ → ℝ)
    (pts : Fin N → 𝒳₀) :
    pinnDiscreteLoss L_delta_phi f pts =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (L_delta_phi (pts n) + f (pts n)) ^ 2 := by rfl

/-- Nonnegativity of the empirical collocation PINN loss. -/
theorem pinnDiscreteLoss_nonneg {𝒳₀ : Type*} {N : ℕ} (L_delta_phi f : 𝒳₀ → ℝ)
    (pts : Fin N → 𝒳₀) : 0 ≤ pinnDiscreteLoss L_delta_phi f pts :=
  pinnDiscreteLoss_apply L_delta_phi f pts ▸
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The empirical collocation PINN loss vanishes iff the pointwise residual vanishes at every
collocation point. -/
theorem pinnDiscreteLoss_eq_zero_iff {𝒳₀ : Type*} {N : ℕ} [NeZero N] (L_delta_phi f : 𝒳₀ → ℝ)
    (pts : Fin N → 𝒳₀) :
    pinnDiscreteLoss L_delta_phi f pts = 0 ↔
      ∀ n : Fin N, L_delta_phi (pts n) + f (pts n) = 0 := by
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [pinnDiscreteLoss_apply, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

end PINNLosses

/-! ### 2. 2D underdamped Langevin phase space, potential, and Boltzmann–Gibbs measure -/

section LangevinPhaseSpaceAndGibbs

/-- Two-dimensional flat torus $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$. -/
abbrev LangevinTorus : Type := Fin 2 → AddCircle (2 * Real.pi)
/-- Phase space $\mathcal{X} = \mathbb{T}^2 \times \mathbb{R}^2$. -/
abbrev LangevinPhaseSpace : Type := LangevinTorus × (Fin 2 → ℝ)

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- $2\pi$-periodic lift of $\cos$ to `AddCircle (2 * Real.pi)`. -/
def cosPeriodicLift : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift
/-- $2\pi$-periodic lift of $\sin$ to `AddCircle (2 * Real.pi)`. -/
def sinPeriodicLift : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift
private lemma cos_two_mul_periodic :
    Function.Periodic (fun x : ℝ ↦ Real.cos (2 * x)) (2 * Real.pi) := fun x ↦ by
  dsimp; rw [mul_add, two_mul (2 * Real.pi), ← add_assoc]
  simp only [Real.cos_add_two_pi]
/-- $2\pi$-periodic lift of $x \mapsto \cos(2x)$ to `AddCircle (2 * Real.pi)`. -/
def cosTwoPeriodicLift : AddCircle (2 * Real.pi) → ℝ := cos_two_mul_periodic.lift

@[simp] lemma cosPeriodicLift_coe (x : ℝ) :
    cosPeriodicLift (x : AddCircle (2 * Real.pi)) = Real.cos x := Real.cos_periodic.lift_coe x
@[simp] lemma sinPeriodicLift_coe (x : ℝ) :
    sinPeriodicLift (x : AddCircle (2 * Real.pi)) = Real.sin x := Real.sin_periodic.lift_coe x
@[simp] lemma cosTwoPeriodicLift_coe (x : ℝ) :
    cosTwoPeriodicLift (x : AddCircle (2 * Real.pi)) = Real.cos (2 * x) :=
  cos_two_mul_periodic.lift_coe x

/-- Continuity of the $2\pi$-periodic lift of $\cos$. -/
theorem continuous_cosPeriodicLift : Continuous cosPeriodicLift :=
  Real.continuous_cos.quotient_liftOn' _

/-- Continuity of the $2\pi$-periodic lift of $\sin$. -/
theorem continuous_sinPeriodicLift : Continuous sinPeriodicLift :=
  Real.continuous_sin.quotient_liftOn' _

/-- Continuity of the $2\pi$-periodic lift of $x \mapsto \cos(2x)$. -/
theorem continuous_cosTwoPeriodicLift : Continuous cosTwoPeriodicLift :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).quotient_liftOn' _

/-- Nonseparable periodic potential energy
$V(q_1, q_2) = -\frac{\cos(2q_1) + \cos(q_2)}{2} - \delta \cos(q_1) \cos(q_2)$. -/
def langevinPotential (δ : ℝ) (q : LangevinTorus) : ℝ :=
  -(cosTwoPeriodicLift (q 0) + cosPeriodicLift (q 1)) / 2 -
    δ * cosPeriodicLift (q 0) * cosPeriodicLift (q 1)
lemma langevinPotential_def (δ : ℝ) : langevinPotential δ = fun q ↦
    -(cosTwoPeriodicLift (q 0) + cosPeriodicLift (q 1)) / 2 -
      δ * cosPeriodicLift (q 0) * cosPeriodicLift (q 1) := by rfl
@[simp, grind =] lemma langevinPotential_apply (δ : ℝ) (q : LangevinTorus) :
    langevinPotential δ q = -(cosTwoPeriodicLift (q 0) + cosPeriodicLift (q 1)) / 2 -
      δ * cosPeriodicLift (q 0) * cosPeriodicLift (q 1) := by rfl

/-- Continuity of the periodic potential $V$ on $\mathbb{T}^2$. -/
theorem continuous_langevinPotential (δ : ℝ) : Continuous (langevinPotential δ) := by
  rw [langevinPotential_def]
  have := continuous_cosPeriodicLift; have := continuous_cosTwoPeriodicLift; fun_prop

/-- Evaluation of the periodic potential $V$ on lifted coordinates $q \in \mathbb{R}^2$. -/
theorem langevinPotential_coe (δ : ℝ) (q : Fin 2 → ℝ) :
    langevinPotential δ (fun i ↦ (q i : AddCircle (2 * Real.pi))) =
      -(Real.cos (2 * q 0) + Real.cos (q 1)) / 2 - δ * Real.cos (q 0) * Real.cos (q 1) := by
  simp [langevinPotential_apply]

/-- Langevin Hamiltonian $H(q, p) = V(q) + \frac{1}{2} p^\top M^{-1} p$. -/
def langevinHamiltonian (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (z : LangevinPhaseSpace) : ℝ := V z.1 + (1 / 2 : ℝ) * dotProduct z.2 (M⁻¹ *ᵥ z.2)
lemma langevinHamiltonian_def (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    langevinHamiltonian V M =
      fun z ↦ V z.1 + (1 / 2 : ℝ) * dotProduct z.2 (M⁻¹ *ᵥ z.2) := by rfl
@[simp, grind =] lemma langevinHamiltonian_apply (V : LangevinTorus → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (z : LangevinPhaseSpace) :
    langevinHamiltonian V M z = V z.1 + (1 / 2 : ℝ) * dotProduct z.2 (M⁻¹ *ᵥ z.2) := by rfl
private lemma continuous_quadForm (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun p : Fin 2 → ℝ ↦ dotProduct p (A *ᵥ p) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop

/-- Continuity of the Langevin Hamiltonian $H(q, p)$ on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem continuous_langevinHamiltonian {V : LangevinTorus → ℝ} (hV : Continuous V)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (langevinHamiltonian V M) :=
  (hV.comp continuous_fst).add
    (continuous_const.mul ((continuous_quadForm M⁻¹).comp continuous_snd))
lemma langevinHamiltonian_neg_momentum (V : LangevinTorus → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (q : LangevinTorus) (p : Fin 2 → ℝ) :
    langevinHamiltonian V M (q, -p) = langevinHamiltonian V M (q, p) := by
  simp [langevinHamiltonian_apply, Matrix.mulVec_neg]

/-- Product reference measure $\mathrm{d}q\,\mathrm{d}p$ on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
def langevinBaseMeasure : Measure LangevinPhaseSpace :=
  (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (2 * Real.pi)))).prod
    (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
lemma langevinBaseMeasure_def : langevinBaseMeasure =
    (Measure.pi fun _ : Fin 2 ↦ (volume : Measure (AddCircle (2 * Real.pi)))).prod
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by rfl

/-- Unnormalized Gibbs measure $e^{-\beta H}\,\mathrm{d}q\,\mathrm{d}p$. -/
def langevinGibbsUnnorm (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    Measure LangevinPhaseSpace :=
  langevinBaseMeasure.withDensity
    fun z ↦ ENNReal.ofReal (Real.exp (-β * langevinHamiltonian V M z))
lemma langevinGibbsUnnorm_def (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    langevinGibbsUnnorm V M β = langevinBaseMeasure.withDensity
      fun z ↦ ENNReal.ofReal (Real.exp (-β * langevinHamiltonian V M z)) := by rfl

/-- Partition function $Z = \int e^{-\beta H}\,\mathrm{d}q\,\mathrm{d}p$. -/
def langevinGibbsZ (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) : ℝ :=
  ∫ z, Real.exp (-β * langevinHamiltonian V M z) ∂langevinBaseMeasure
lemma langevinGibbsZ_def (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    langevinGibbsZ V M β =
      ∫ z, Real.exp (-β * langevinHamiltonian V M z) ∂langevinBaseMeasure := by rfl

/-- Normalized Gibbs measure $\mu = Z^{-1} e^{-\beta H}\,\mathrm{d}q\,\mathrm{d}p$. -/
def langevinGibbsMeasure (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    Measure LangevinPhaseSpace :=
  (ENNReal.ofReal (langevinGibbsZ V M β))⁻¹ • langevinGibbsUnnorm V M β
lemma langevinGibbsMeasure_def (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) :
    langevinGibbsMeasure V M β =
      (ENNReal.ofReal (langevinGibbsZ V M β))⁻¹ • langevinGibbsUnnorm V M β := by rfl

private lemma exists_pos_quadratic_lower_bound {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ p : Fin 2 → ℝ, c * ((p 0) ^ 2 + (p 1) ^ 2) ≤ dotProduct p (M⁻¹ *ᵥ p) := by
  let Q : (Fin 2 → ℝ) → ℝ := fun v ↦ dotProduct v (M⁻¹ *ᵥ v)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : Fin 2 → ℝ) 1).exists_isMinOn
    ⟨fun _ ↦ 1, by simp⟩ (continuous_quadForm M⁻¹).continuousOn
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_mem
  have hc₀ : 0 < Q v₀ := by simpa [Q, star_trivial] using hM.inv.dotProduct_mulVec_pos hv₀_ne
  refine ⟨Q v₀ / 2, by positivity, fun p ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; simp
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hu : (‖p‖⁻¹ • p) ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
    have hQu : Q (‖p‖⁻¹ • p) = (‖p‖⁻¹) ^ 2 * Q p := by
      dsimp only [Q]; simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    have hbound : Q v₀ * ‖p‖ ^ 2 ≤ Q p :=
      (mul_le_mul_of_nonneg_right ((hv₀_min hu).trans_eq hQu) (sq_nonneg ‖p‖)).trans_eq
        (by field_simp [hp_pos.ne'])
    have hpi (i : Fin 2) : (p i) ^ 2 ≤ ‖p‖ ^ 2 :=
      sq_le_sq.mpr (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p i)
    nlinarith [hpi 0, hpi 1, hbound]

private lemma exists_torus_lower_bound {V : LangevinTorus → ℝ} (hV : Continuous V) :
    ∃ vMin : ℝ, ∀ q : LangevinTorus, vMin ≤ V q :=
  let ⟨q₀, _, hq₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hV.continuousOn
  ⟨V q₀, fun q ↦ hq₀ (Set.mem_univ q)⟩

private lemma exp_neg_hamiltonian_le {V : LangevinTorus → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    {β vMin c : ℝ} (hβ : 0 < β) (hvMin : ∀ q, vMin ≤ V q)
    (hquad : ∀ p : Fin 2 → ℝ, c * ((p 0) ^ 2 + (p 1) ^ 2) ≤ dotProduct p (M⁻¹ *ᵥ p))
    (z : LangevinPhaseSpace) : Real.exp (-β * langevinHamiltonian V M z) ≤ Real.exp (-β * vMin) *
      (Real.exp (-(β * c / 2) * (z.2 0) ^ 2) * Real.exp (-(β * c / 2) * (z.2 1) ^ 2)) := by
  rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hH : vMin + (c / 2) * ((z.2 0) ^ 2 + (z.2 1) ^ 2) ≤ langevinHamiltonian V M z := by
    rw [langevinHamiltonian_apply]; linarith [hvMin z.1, hquad z.2]
  linarith [mul_le_mul_of_nonneg_left hH hβ.le]

private lemma integrable_base_of_momentum_bound {g : LangevinPhaseSpace → ℝ}
    (hg_meas : AEStronglyMeasurable g langevinBaseMeasure) {C b : ℝ} (hb : 0 < b)
    (hg_bound : ∀ z : LangevinPhaseSpace,
      ‖g z‖ ≤ C * (Real.exp (-b * (z.2 0) ^ 2) * Real.exp (-b * (z.2 1) ^ 2))) :
    Integrable g langevinBaseMeasure := by
  have h1 := integrable_exp_neg_mul_sq hb
  have hp : Integrable (fun p : Fin 2 → ℝ ↦ Real.exp (-b * (p 0) ^ 2) * Real.exp (-b * (p 1) ^ 2))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) :=
    ((measurePreserving_piFinTwo fun _ : Fin 2 ↦ (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.piFinTwo fun _ ↦ ℝ).measurableEmbedding).mpr (h1.mul_prod h1)
  exact (by rw [langevinBaseMeasure_def]; exact (integrable_const C).mul_prod hp :
    Integrable (fun z : LangevinPhaseSpace ↦
      C * (Real.exp (-b * (z.2 0) ^ 2) * Real.exp (-b * (z.2 1) ^ 2))) langevinBaseMeasure).mono'
    hg_meas (.of_forall hg_bound)

/-- Integrability of $e^{-\beta H(q,p)}$ with respect to $\mathrm{d}q\,\mathrm{d}p$. -/
theorem integrable_exp_neg_langevinHamiltonian {V : LangevinTorus → ℝ} (hV : Continuous V)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun z ↦ Real.exp (-β * langevinHamiltonian V M z)) langevinBaseMeasure := by
  obtain ⟨vMin, hvMin⟩ := exists_torus_lower_bound hV
  obtain ⟨c, hc, hquad⟩ := exists_pos_quadratic_lower_bound hM
  refine integrable_base_of_momentum_bound (Real.continuous_exp.comp
    (continuous_const.mul (continuous_langevinHamiltonian hV M))).aestronglyMeasurable
    (C := Real.exp (-β * vMin)) (b := β * c / 2) (by positivity) fun z ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact exp_neg_hamiltonian_le hβ hvMin hquad z

/-- Strict positivity $0 < Z$ of the Boltzmann–Gibbs partition function. -/
theorem langevinGibbsZ_pos {V : LangevinTorus → ℝ} (hV : Continuous V)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β) :
    0 < langevinGibbsZ V M β := by
  rw [langevinGibbsZ_def, integral_pos_iff_support_of_nonneg
    (fun z ↦ (Real.exp_pos _).le) (integrable_exp_neg_langevinHamiltonian hV hM hβ)]
  have hvol : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) Set.univ = ⊤ := by
    rw [Measure.pi_univ, Fin.prod_univ_two, Real.volume_univ, ENNReal.top_mul_top]
  rw [show Function.support (fun z ↦ Real.exp (-β * langevinHamiltonian V M z)) = Set.univ from
      Set.ext fun z ↦ by simp [(Real.exp_pos _).ne'], langevinBaseMeasure_def,
    ← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Fin.prod_univ_two,
    AddCircle.measure_univ, hvol]
  simp [Real.pi_pos]

/-- Normalized Boltzmann–Gibbs measure $\mu = Z^{-1} e^{-\beta H}\,\mathrm{d}q\,\mathrm{d}p$ is a
probability measure whenever $V$ is continuous, $\beta > 0$, and $M \succ 0$. -/
theorem isProbabilityMeasure_langevinGibbsMeasure {V : LangevinTorus → ℝ} (hV : Continuous V)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (langevinGibbsMeasure V M β) := by
  refine ⟨?_⟩
  rw [langevinGibbsMeasure_def, smul_apply, smul_eq_mul, langevinGibbsUnnorm_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_langevinHamiltonian hV hM hβ)
      (.of_forall fun z ↦ (Real.exp_pos _).le), ← langevinGibbsZ_def]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (langevinGibbsZ_pos hV hM hβ)).ne' ENNReal.ofReal_ne_top

end LangevinPhaseSpaceAndGibbs

/-! ### 3. Langevin generator, mobility observable, and featurization layer -/

section LangevinGeneratorMobilityAndFeatures

/-- Split lifted coordinates $z \in \mathrm{Fin}\,4 \to \mathbb{R}$ into $(q, p)$. -/
def splitPhase (z : Fin 4 → ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![z 0, z 1], ![z 2, z 3])
lemma splitPhase_def : splitPhase = fun z : Fin 4 → ℝ ↦ (![z 0, z 1], ![z 2, z 3]) := by rfl
@[simp, grind =] lemma splitPhase_apply (z : Fin 4 → ℝ) :
    splitPhase z = (![z 0, z 1], ![z 2, z 3]) := by rfl

/-- Combine $(q, p)$ into $z \in \mathrm{Fin}\,4 \to \mathbb{R}$. -/
def joinPhase (q p : Fin 2 → ℝ) : Fin 4 → ℝ := ![q 0, q 1, p 0, p 1]
lemma joinPhase_def : joinPhase = fun q p : Fin 2 → ℝ ↦ ![q 0, q 1, p 0, p 1] := by rfl
@[simp, grind =] lemma joinPhase_apply (q p : Fin 2 → ℝ) :
    joinPhase q p = ![q 0, q 1, p 0, p 1] := by rfl
lemma splitPhase_joinPhase (q p : Fin 2 → ℝ) : splitPhase (joinPhase q p) = (q, p) := by
  ext i <;> fin_cases i <;> rfl
lemma joinPhase_splitPhase (z : Fin 4 → ℝ) :
    joinPhase (splitPhase z).1 (splitPhase z).2 = z := by ext i; fin_cases i <;> rfl

/-- Drift field of the 2D underdamped Langevin SDE. -/
def langevinDrift (V_lift : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ)
    (z : Fin 4 → ℝ) : Fin 4 → ℝ := joinPhase (M⁻¹ *ᵥ (splitPhase z).2)
  fun j ↦ -coordPartial j V_lift (splitPhase z).1 - γ * (M⁻¹ *ᵥ (splitPhase z).2) j
lemma langevinDrift_def (V_lift : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) :
    langevinDrift V_lift M γ = fun z ↦ joinPhase (M⁻¹ *ᵥ (splitPhase z).2)
      fun j ↦ -coordPartial j V_lift (splitPhase z).1 -
        γ * (M⁻¹ *ᵥ (splitPhase z).2) j := by rfl
@[simp, grind =] lemma langevinDrift_apply (V_lift : (Fin 2 → ℝ) → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (z : Fin 4 → ℝ) : langevinDrift V_lift M γ z =
    joinPhase (M⁻¹ *ᵥ (splitPhase z).2) fun j ↦
      -coordPartial j V_lift (splitPhase z).1 - γ * (M⁻¹ *ᵥ (splitPhase z).2) j := by rfl

/-- Diffusion matrix $\sigma(q, p) = \binom{0}{\sqrt{2\gamma/\beta}\,I_2}$ of the 2D underdamped
Langevin SDE. -/
def langevinDiffMatrix (γ β : ℝ) (_ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 2 then Real.sqrt (2 * γ / β) else 0
lemma langevinDiffMatrix_def (γ β : ℝ) : langevinDiffMatrix γ β = fun _ ↦
    Matrix.of fun i j ↦ if i.val = j.val + 2 then Real.sqrt (2 * γ / β) else 0 := by rfl
@[simp, grind =] lemma langevinDiffMatrix_apply (γ β : ℝ) (z : Fin 4 → ℝ) :
    langevinDiffMatrix γ β z =
      Matrix.of fun i j ↦ if i.val = j.val + 2 then Real.sqrt (2 * γ / β) else 0 := by rfl

/-- Second-order generator of the 2D underdamped Langevin SDE. -/
def langevinGenerator (V_lift : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (γ β : ℝ) :
    ((Fin 4 → ℝ) → ℝ) → (Fin 4 → ℝ) → ℝ :=
  multivariateDiffusionGenerator (langevinDrift V_lift M γ)
    fun y ↦ langevinDiffMatrix γ β y * (langevinDiffMatrix γ β y).transpose
lemma langevinGenerator_def (V_lift : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (γ β : ℝ) :
    langevinGenerator V_lift M γ β = multivariateDiffusionGenerator (langevinDrift V_lift M γ)
      fun y ↦ langevinDiffMatrix γ β y * (langevinDiffMatrix γ β y).transpose := by rfl
@[simp, grind =] lemma langevinGenerator_apply (V_lift : (Fin 2 → ℝ) → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (γ β : ℝ) (f : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) :
    langevinGenerator V_lift M γ β f z = multivariateDiffusionGenerator (langevinDrift V_lift M γ)
      (fun y ↦ langevinDiffMatrix γ β y * (langevinDiffMatrix γ β y).transpose) f z := by rfl

/-- Exact coordinate formula for the 2D underdamped Langevin generator for $\gamma, \beta \ge 0$. -/
theorem langevinGenerator_eq (V_lift : (Fin 2 → ℝ) → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (f : (Fin 4 → ℝ) → ℝ) (z : Fin 4 → ℝ) :
    langevinGenerator V_lift M γ β f z =
      (∑ i : Fin 2, (M⁻¹ *ᵥ (splitPhase z).2) i * coordPartial (Fin.castAdd 2 i) f z) -
        (∑ j : Fin 2, coordPartial j V_lift (splitPhase z).1 *
          coordPartial (Fin.natAdd 2 j) f z) +
        γ * (-(∑ j : Fin 2, (M⁻¹ *ᵥ (splitPhase z).2) j * coordPartial (Fin.natAdd 2 j) f z) +
          β⁻¹ * ∑ j : Fin 2,
            coordPartial (Fin.natAdd 2 j) (coordPartial (Fin.natAdd 2 j) f) z) := by
  have hsq : Real.sqrt (2 * γ / β) * Real.sqrt (2 * γ / β) = 2 * γ * β⁻¹ := by
    rw [← sq, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hγ) hβ), div_eq_mul_inv]
  have h0 : Fin.castAdd 2 (0 : Fin 2) = 0 := rfl; have h1 : Fin.castAdd 2 (1 : Fin 2) = 1 := rfl
  rw [langevinGenerator_apply, multivariateDiffusionGenerator_apply]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, h0, h1, Matrix.mul_apply, hsq]; ring

/-- Algebraic carré du champ $\Gamma_{\mathcal{L}}(f, g) = \frac{\gamma}{\beta}\nabla_p f \cdot
\nabla_p g$ for $f, g \in C^2(\mathbb{R}^4)$ and $\gamma, \beta \ge 0$. -/
theorem bilinearCarreDuChamp_langevinGenerator (V_lift : (Fin 2 → ℝ) → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {f g : (Fin 4 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z : Fin 4 → ℝ) :
    bilinearCarreDuChamp (langevinGenerator V_lift M γ β) f g z =
      (γ / β) * ∑ j : Fin 2,
        coordPartial (Fin.natAdd 2 j) f z * coordPartial (Fin.natAdd 2 j) g z := by
  rw [langevinGenerator_def, bilinearCarreDuChamp_sdeGenerator_eq _ _ hf hg z]
  have hsq : Real.sqrt (2 * γ / β) ^ 2 = 2 * γ / β :=
    Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hγ) hβ)
  have hmul (a b : ℝ) : a * Real.sqrt (2 * γ / β) * (b * Real.sqrt (2 * γ / β)) =
      a * b * Real.sqrt (2 * γ / β) ^ 2 := by ring
  simp only [one_div, langevinDiffMatrix_apply, Matrix.of_apply, Fin.sum_univ_two,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; rw [hmul, hmul, hsq]; ring

/-- Mobility observable $f_e(q, p) = e^\top M^{-1} p$ in direction $e \in \mathbb{R}^2$. -/
def langevinMobilityObs (M : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ)
    (z : LangevinPhaseSpace) : ℝ := dotProduct e (M⁻¹ *ᵥ z.2)
lemma langevinMobilityObs_def (M : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ) :
    langevinMobilityObs M e = fun z ↦ dotProduct e (M⁻¹ *ᵥ z.2) := by rfl
@[simp, grind =] lemma langevinMobilityObs_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ)
    (z : LangevinPhaseSpace) : langevinMobilityObs M e z = dotProduct e (M⁻¹ *ᵥ z.2) := by rfl

/-- Continuity of the Langevin mobility observable $f_e(q, p) = e^\top M^{-1} p$. -/
theorem continuous_langevinMobilityObs (M : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ) :
    Continuous (langevinMobilityObs M e) := by
  rw [langevinMobilityObs_def]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; fun_prop

private def negMomentumEquiv : LangevinPhaseSpace ≃ᵐ LangevinPhaseSpace :=
  (MeasurableEquiv.refl LangevinTorus).prodCongr (MeasurableEquiv.neg (Fin 2 → ℝ))
private lemma negMomentumEquiv_apply (z : LangevinPhaseSpace) :
    negMomentumEquiv z = (z.1, -z.2) := rfl

private theorem measurePreserving_negMomentum_langevinGibbsMeasure
    (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) : MeasurePreserving
      negMomentumEquiv (langevinGibbsMeasure V M β) (langevinGibbsMeasure V M β) := by
  have hflip_base :
      MeasurePreserving negMomentumEquiv langevinBaseMeasure langevinBaseMeasure := by
    rw [langevinBaseMeasure_def]
    exact (MeasurePreserving.id _).prod (measurePreserving_pi (fun _ ↦ volume) (fun _ ↦ volume)
      (fun _ ↦ Measure.measurePreserving_neg volume))
  have hflip_unnorm : MeasurePreserving negMomentumEquiv
      (langevinGibbsUnnorm V M β) (langevinGibbsUnnorm V M β) := by
    refine ⟨negMomentumEquiv.measurable, ?_⟩; ext s hs
    rw [Measure.map_apply negMomentumEquiv.measurable hs, langevinGibbsUnnorm_def,
      withDensity_apply _ (negMomentumEquiv.measurable hs), withDensity_apply _ hs,
      ← lintegral_indicator (negMomentumEquiv.measurable hs), ← lintegral_indicator hs]
    have hH (z : LangevinPhaseSpace) :
        langevinHamiltonian V M (negMomentumEquiv z) = langevinHamiltonian V M z :=
      langevinHamiltonian_neg_momentum V M z.1 z.2
    rw [show (negMomentumEquiv ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal (Real.exp (-β * langevinHamiltonian V M z))) = fun z ↦
          s.indicator (fun w ↦ ENNReal.ofReal (Real.exp (-β * langevinHamiltonian V M w)))
            (negMomentumEquiv z) from funext fun z ↦ by
        by_cases hz : negMomentumEquiv z ∈ s <;> simp only [Set.indicator_of_mem,
          Set.indicator_of_notMem, Set.mem_preimage, hz, not_false_eq_true, hH]]
    exact hflip_base.lintegral_comp_emb negMomentumEquiv.measurableEmbedding _
  rw [langevinGibbsMeasure_def]; exact hflip_unnorm.smul_measure _

/-- Zero mean $\int f_e\,\mathrm{d}\mu = 0$ by momentum-reversal symmetry $p \mapsto -p$. -/
theorem integral_langevinMobilityObs_eq_zero
    (V : LangevinTorus → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (β : ℝ) (e : Fin 2 → ℝ) :
    ∫ z, langevinMobilityObs M e z ∂(langevinGibbsMeasure V M β) = 0 := by
  have hcomp := (measurePreserving_negMomentum_langevinGibbsMeasure V M β).integral_comp'
    (langevinMobilityObs M e)
  have hneg : (fun z : LangevinPhaseSpace ↦ langevinMobilityObs M e (negMomentumEquiv z)) =
      fun z ↦ -langevinMobilityObs M e z := by
    ext ⟨q, p⟩; simp [negMomentumEquiv_apply, langevinMobilityObs_apply, Matrix.mulVec_neg]
  rw [hneg, integral_neg] at hcomp; linarith

private lemma sum_sq_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    (x ^ 2 + y ^ 2) * (Real.exp (-b * x ^ 2) * Real.exp (-b * y ^ 2)) ≤
      (4 / b) * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * y ^ 2)) := by
  have h1 (t : ℝ) : t ^ 2 * Real.exp (-b * t ^ 2) ≤ (2 / b) * Real.exp (-(b / 2) * t ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show (b / 2) * t ^ 2 ≤ Real.exp ((b / 2) * t ^ 2) by
        linarith [Real.add_one_le_exp ((b / 2) * t ^ 2)])
      (Real.exp_nonneg (-b * t ^ 2))) (by positivity : 0 ≤ 2 / b)
    rw [← Real.exp_add, show (b / 2) * t ^ 2 + -b * t ^ 2 = -(b / 2) * t ^ 2 by ring] at hm
    linarith [show 2 / b * ((b / 2) * t ^ 2 * Real.exp (-b * t ^ 2)) =
      t ^ 2 * Real.exp (-b * t ^ 2) by field_simp [hb.ne']]
  have h2 (t : ℝ) : Real.exp (-b * t ^ 2) ≤ Real.exp (-(b / 2) * t ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
  have hsum := add_le_add (mul_le_mul (h1 x) (h2 y) (Real.exp_nonneg _) (by positivity))
    (mul_le_mul (h2 x) (h1 y) (by positivity) (Real.exp_nonneg _))
  linarith [show (x ^ 2 + y ^ 2) * (Real.exp (-b * x ^ 2) * Real.exp (-b * y ^ 2)) =
    x ^ 2 * Real.exp (-b * x ^ 2) * Real.exp (-b * y ^ 2) +
      Real.exp (-b * x ^ 2) * (y ^ 2 * Real.exp (-b * y ^ 2)) by ring,
    show (4 / b) * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * y ^ 2)) =
      2 / b * Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * y ^ 2) +
        Real.exp (-(b / 2) * x ^ 2) * (2 / b * Real.exp (-(b / 2) * y ^ 2)) by ring]

/-- Membership $f_e \in L^2_0(\mu)$ whenever $V$ is continuous, $\beta > 0$, and $M \succ 0$. -/
theorem memLpZero_langevinMobilityObs {V : LangevinTorus → ℝ} (hV : Continuous V)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) {β : ℝ} (hβ : 0 < β) (e : Fin 2 → ℝ) :
    MemLpZero (langevinMobilityObs M e) 2 (langevinGibbsMeasure V M β) := by
  rw [memLpZero_iff]; refine ⟨?_, integral_langevinMobilityObs_eq_zero V M β e⟩
  have hcont := continuous_langevinMobilityObs M e
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable,
    langevinGibbsMeasure_def, langevinGibbsUnnorm_def]
  refine Integrable.smul_measure ?_
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (langevinGibbsZ_pos hV hM hβ)).ne')
  have hexp : Continuous fun z ↦ Real.exp (-β * langevinHamiltonian V M z) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_langevinHamiltonian hV M))
  have hmeas : Measurable fun z ↦ ENNReal.ofReal (Real.exp (-β * langevinHamiltonian V M z)) :=
    (ENNReal.continuous_ofReal.comp hexp).measurable
  rw [integrable_withDensity_iff_integrable_smul' hmeas
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  obtain ⟨vMin, hvMin⟩ := exists_torus_lower_bound hV
  obtain ⟨c, hc, hquad⟩ := exists_pos_quadratic_lower_bound hM
  let a : Fin 2 → ℝ := (M⁻¹).transpose *ᵥ e; let C₁ : ℝ := (a 0) ^ 2 + (a 1) ^ 2
  let b : ℝ := β * c / 2; have hb : 0 < b := by positivity
  refine integrable_base_of_momentum_bound (hexp.smul (hcont.pow 2)).aestronglyMeasurable
    (C := Real.exp (-β * vMin) * (C₁ * (4 / b))) (b := b / 2) (by positivity) fun z ↦ ?_
  have hmob : (langevinMobilityObs M e z) ^ 2 ≤ C₁ * ((z.2 0) ^ 2 + (z.2 1) ^ 2) := by
    have hdot : langevinMobilityObs M e z = a 0 * z.2 0 + a 1 * z.2 1 := by
      simp only [langevinMobilityObs_apply, a, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
        Fin.sum_univ_two]; ring
    rw [hdot]; dsimp only [C₁]; nlinarith [sq_nonneg (a 0 * z.2 1 - a 1 * z.2 0)]
  rw [Real.norm_of_nonneg
    (by rw [smul_eq_mul]; exact mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)), smul_eq_mul]
  have h1 := mul_le_mul (exp_neg_hamiltonian_le hβ hvMin hquad z) hmob (sq_nonneg _)
    (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_sq_mul_exp_neg_le hb (z.2 0) (z.2 1)) (by positivity : 0 ≤ C₁))
    (Real.exp_nonneg (-β * vMin))
  exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))

/-- Non-vacuity witness on benchmark parameters $\delta = 1/2$, $\beta = 1$, $M = I_2$. -/
theorem isProbabilityMeasure_and_memLpZero_benchmark (e : Fin 2 → ℝ) :
    IsProbabilityMeasure (langevinGibbsMeasure (langevinPotential (1 / 2)) 1 1) ∧
      MemLpZero (langevinMobilityObs 1 e) 2
        (langevinGibbsMeasure (langevinPotential (1 / 2)) 1 1) :=
  ⟨isProbabilityMeasure_langevinGibbsMeasure (continuous_langevinPotential (1 / 2))
      Matrix.PosDef.one one_pos,
    memLpZero_langevinMobilityObs (continuous_langevinPotential (1 / 2))
      Matrix.PosDef.one one_pos e⟩

/-- Periodic 7-node neural-network featurization layer on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
def langevinFeaturization (z : LangevinPhaseSpace) : Fin 7 → ℝ :=
  ![sinPeriodicLift (z.1 0), cosPeriodicLift (z.1 0), sinPeriodicLift (z.1 1),
    cosPeriodicLift (z.1 1), z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2]
lemma langevinFeaturization_def : langevinFeaturization = fun z : LangevinPhaseSpace ↦
    ![sinPeriodicLift (z.1 0), cosPeriodicLift (z.1 0), sinPeriodicLift (z.1 1),
      cosPeriodicLift (z.1 1), z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2] := by rfl
@[simp, grind =] lemma langevinFeaturization_apply (z : LangevinPhaseSpace) :
    langevinFeaturization z = ![sinPeriodicLift (z.1 0), cosPeriodicLift (z.1 0),
      sinPeriodicLift (z.1 1), cosPeriodicLift (z.1 1),
      z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2] := by rfl

/-- Lifted Euclidean 7-node featurization layer on $\mathbb{R}^2 \times \mathbb{R}^2$. -/
def langevinFeaturizationLift (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 7 → ℝ :=
  ![Real.sin (z.1 0), Real.cos (z.1 0), Real.sin (z.1 1), Real.cos (z.1 1),
    z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2]
lemma langevinFeaturizationLift_def :
    langevinFeaturizationLift = fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      ![Real.sin (z.1 0), Real.cos (z.1 0), Real.sin (z.1 1), Real.cos (z.1 1),
        z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2] := by rfl
@[simp, grind =] lemma langevinFeaturizationLift_apply (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    langevinFeaturizationLift z = ![Real.sin (z.1 0), Real.cos (z.1 0), Real.sin (z.1 1),
      Real.cos (z.1 1), z.2 0, z.2 1, ((z.2 0) ^ 2 + (z.2 1) ^ 2) / 2] := by rfl

/-- Compatibility between the periodic and Euclidean 7-node featurization layers on lifted
coordinates. -/
theorem langevinFeaturization_coe (q p : Fin 2 → ℝ) :
    langevinFeaturization (fun i ↦ (q i : AddCircle (2 * Real.pi)), p) =
      langevinFeaturizationLift (q, p) := by
  ext i; fin_cases i <;> simp [langevinFeaturization_apply, langevinFeaturizationLift_apply]

/-- Continuity of the periodic 7-node featurization layer. -/
theorem continuous_langevinFeaturization : Continuous langevinFeaturization := by
  rw [langevinFeaturization_def]; refine continuous_pi fun i ↦ ?_
  fin_cases i <;> have := continuous_sinPeriodicLift <;>
    have := continuous_cosPeriodicLift <;> fun_prop

/-- Smoothness ($C^\infty$) of the lifted Euclidean 7-node featurization layer. -/
theorem contDiff_langevinFeaturizationLift : ContDiff ℝ ⊤ langevinFeaturizationLift := by
  rw [langevinFeaturizationLift_def]; refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> dsimp <;> fun_prop

end LangevinGeneratorMobilityAndFeatures

end Papers.arxiv_2410_00278
end
end
