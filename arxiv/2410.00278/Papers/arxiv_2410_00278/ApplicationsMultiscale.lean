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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_00278.GreenKubo

import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multiscale SDE Homogenization, Joint Multiscale PINN Loss, and 5D SDE Example

Formalizes Section 4.3 of `arXiv:2410.00278v1` (Pavliotis–Spacek–Stoltz–Vaes) under standard
Lean axioms: generic homogenized coefficients, Dirichlet polarization, resolvent-gradient
commutativity, `multiscalePinnLoss`, and the 5D multiscale SDE example (Gaussian invariance,
$\mathcal{L}^*_\alpha = \mathcal{L}_{-\alpha}$, Poisson solutions, and
$A^0+(A^0)^{\mathsf{T}} = \Sigma\Sigma^{\mathsf{T}}$). **Statement discrepancy (`main.tex`
line 1797)**: printed $\mathrm{d}\overline{X}_3$ drift $\frac{1}{1+\alpha^2}$ omits $\alpha$ in
$\frac{\alpha}{1+\alpha^2}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

/-! ### 1. Generic homogenized coefficients and joint multiscale PINN loss -/

section GenericMultiscale

/-- Fast-scale generator
$\mathcal{L} = g\cdot\nabla_y + \frac{1}{2}\alpha\alpha^{\mathsf{T}}:\nabla_y^2$. -/
def multiscaleFastGenerator {dy dw : ℕ} (g : (Fin dy → ℝ) → Fin dy → ℝ)
    (α : (Fin dy → ℝ) → Matrix (Fin dy) (Fin dw) ℝ) :
    ((Fin dy → ℝ) → ℝ) → (Fin dy → ℝ) → ℝ :=
  multivariateDiffusionGenerator g (fun y ↦ α y * (α y).transpose)

lemma multiscaleFastGenerator_def {dy dw : ℕ} (g : (Fin dy → ℝ) → Fin dy → ℝ)
    (α : (Fin dy → ℝ) → Matrix (Fin dy) (Fin dw) ℝ) : multiscaleFastGenerator g α =
      multivariateDiffusionGenerator g (fun y ↦ α y * (α y).transpose) := by rfl

@[simp, grind =] lemma multiscaleFastGenerator_apply {dy dw : ℕ}
    (g : (Fin dy → ℝ) → Fin dy → ℝ) (α : (Fin dy → ℝ) → Matrix (Fin dy) (Fin dw) ℝ)
    (φ : (Fin dy → ℝ) → ℝ) (y : Fin dy → ℝ) :
    multiscaleFastGenerator g α φ y =
      multivariateDiffusionGenerator g (fun y ↦ α y * (α y).transpose) φ y := by rfl

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {dx : ℕ} (D : StationaryItoDiffusion μ ℱ W P)

section WithDecay

variable {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)

/-- Effective drift $F_i(x) = \sum_j \langle f_j, -\mathcal{L}^{-1}\mathfrak{h}_{ij}\rangle$. -/
def homogenizedDriftCoeff (f_x : Fin dx → 𝒳 → ℝ) (df_x : Fin dx → Fin dx → 𝒳 → ℝ)
    (hf : ∀ j, MemLpZero (f_x j) 2 μ) (h_df : ∀ i j, MemLpZero (df_x i j) 2 μ)
    (i : Fin dx) : ℝ := ∑ j : Fin dx, D.transportCoeff hdec (hf j) (h_df i j)

@[simp, grind =] lemma homogenizedDriftCoeff_apply (f_x : Fin dx → 𝒳 → ℝ)
    (df_x : Fin dx → Fin dx → 𝒳 → ℝ) (hf : ∀ j, MemLpZero (f_x j) 2 μ)
    (h_df : ∀ i j, MemLpZero (df_x i j) 2 μ) (i : Fin dx) :
    homogenizedDriftCoeff D hdec f_x df_x hf h_df i =
      ∑ j : Fin dx, D.transportCoeff hdec (hf j) (h_df i j) := by rfl

/-- Effective covariance factor $A^0_{ij}(x) = \langle f_i, -\mathcal{L}^{-1}f_j\rangle$. -/
def homogenizedDiffZeroCoeff (f_x : Fin dx → 𝒳 → ℝ) (hf : ∀ j, MemLpZero (f_x j) 2 μ)
    (i j : Fin dx) : ℝ := D.transportCoeff hdec (hf i) (hf j)

@[simp, grind =] lemma homogenizedDiffZeroCoeff_apply (f_x : Fin dx → 𝒳 → ℝ)
    (hf : ∀ j, MemLpZero (f_x j) 2 μ) (i j : Fin dx) :
    homogenizedDiffZeroCoeff D hdec f_x hf i j = D.transportCoeff hdec (hf i) (hf j) := by rfl

/-- Effective homogenized diffusion matrix $A^0(x) + A^0(x)^{\mathsf{T}}$. -/
def homogenizedDiffMatrix (f_x : Fin dx → 𝒳 → ℝ) (hf : ∀ j, MemLpZero (f_x j) 2 μ) :
    Matrix (Fin dx) (Fin dx) ℝ :=
  Matrix.of fun i j ↦
    homogenizedDiffZeroCoeff D hdec f_x hf i j + homogenizedDiffZeroCoeff D hdec f_x hf j i

@[simp, grind =] lemma homogenizedDiffMatrix_apply (f_x : Fin dx → 𝒳 → ℝ)
    (hf : ∀ j, MemLpZero (f_x j) 2 μ) (i j : Fin dx) :
    homogenizedDiffMatrix D hdec f_x hf i j = homogenizedDiffZeroCoeff D hdec f_x hf i j +
      homogenizedDiffZeroCoeff D hdec f_x hf j i := by rfl

/-- Symmetry of `homogenizedDiffMatrix`. -/
theorem homogenizedDiffMatrix_isSymm (f_x : Fin dx → 𝒳 → ℝ) (hf : ∀ j, MemLpZero (f_x j) 2 μ) :
    (homogenizedDiffMatrix D hdec f_x hf).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, homogenizedDiffMatrix_apply]; ring

/-- Polarization $A^0 + (A^0)^{\mathsf{T}} = 2 \mathcal{E}(\Phi_i, \Phi_j)$ for
$\Phi_i = -\mathcal{L}^{-1} f_i$. -/
theorem homogenizedDiffMatrix_eq_two_mul_dirichletEnergy (f_x : Fin dx → 𝒳 → ℝ)
    (hf : ∀ j, MemLpZero (f_x j) 2 μ) (i j : Fin dx) :
    homogenizedDiffMatrix D hdec f_x hf i j =
      2 * D.dirichletEnergy (D.poissonSol hdec (hf i)) (D.poissonSol hdec (hf j)) := by
  rw [homogenizedDiffMatrix_apply, homogenizedDiffZeroCoeff_apply, homogenizedDiffZeroCoeff_apply,
    D.transportCoeff_def, D.transportCoeff_def, (hf i).coe_toMeanZeroLp, (hf j).coe_toMeanZeroLp,
    D.dirichletEnergy_eq_half_inner_add (D.poissonSol hdec (hf i)) (D.poissonSol hdec (hf j)),
    D.coe_poissonSol, D.coe_poissonSol,
    D.neg_genApply_poissonSol hdec (hf j), D.neg_genApply_poissonSol hdec (hf i),
    real_inner_comm ((hf j).memLp.toLp (f_x j)) _,
    real_inner_comm ((hf i).memLp.toLp (f_x i)) _]; ring

/-- Diagonal nonnegativity of `homogenizedDiffMatrix`. -/
theorem homogenizedDiffMatrix_diag_nonneg (f_x : Fin dx → 𝒳 → ℝ)
    (hf : ∀ j, MemLpZero (f_x j) 2 μ) (i : Fin dx) :
    0 ≤ homogenizedDiffMatrix D hdec f_x hf i i := by
  rw [homogenizedDiffMatrix_apply, ← two_mul]
  exact mul_nonneg zero_le_two (D.transportCoeff_self_nonneg hdec (hf i))

/-- Identification $F_i = \sum_j \langle f_j, \mathrm{dx}\Phi_j \rangle_{L^2(\mu)}$ when
$-\mathcal{L}(\mathrm{dx}\Phi_j) = \partial_{x_j} f_i$. -/
theorem homogenizedDriftCoeff_eq_inner_deriv (f_x : Fin dx → 𝒳 → ℝ)
    (df_x : Fin dx → Fin dx → 𝒳 → ℝ) (hf : ∀ j, MemLpZero (f_x j) 2 μ)
    (h_df : ∀ i j, MemLpZero (df_x i j) 2 μ) {i : Fin dx} (dxΦ : Fin dx → ↥D.generatorDomain)
    (hdx_zero : ∀ j, (dxΦ j : Lp ℝ 2 μ) ∈ meanZeroLp ℝ μ)
    (hdx_eq : ∀ j, -D.genApply (dxΦ j) = (h_df i j).memLp.toLp (df_x i j)) :
    homogenizedDriftCoeff D hdec f_x df_x hf h_df i =
      ∑ j : Fin dx, ⟪(hf j).memLp.toLp (f_x j), (dxΦ j : Lp ℝ 2 μ)⟫_ℝ := by
  rw [homogenizedDriftCoeff_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [D.eq_poissonSol_of_neg_genApply_eq hdec (h_df i j) (hdx_zero j) (hdx_eq j),
    D.transportCoeff_def, (hf j).coe_toMeanZeroLp, D.coe_poissonSol]

/-- Commutativity $\partial_{x_j}(-\mathcal{L})^{-1} = (-\mathcal{L})^{-1}\partial_{x_j}$
in $L^2(\mu)$. -/
theorem hasDerivAt_poissonSol_coord (f : (Fin dx → ℝ) → Fin dx → 𝒳 → ℝ)
    (hf : ∀ x i, MemLpZero (f x i) 2 μ) {df : 𝒳 → ℝ} (hdf : MemLpZero df 2 μ)
    {x : Fin dx → ℝ} {i j : Fin dx} (hderiv : HasDerivAt
      (fun t : ℝ ↦ (hf (Function.update x j t) i).toMeanZeroLp) hdf.toMeanZeroLp (x j)) :
    HasDerivAt (fun t : ℝ ↦ (D.poissonSol hdec (hf (Function.update x j t) i) : Lp ℝ 2 μ))
      (D.poissonSol hdec hdf : Lp ℝ 2 μ) (x j) := by
  simp_rw [D.coe_poissonSol]
  exact ((meanZeroLp ℝ μ).subtypeL.hasFDerivAt.comp_hasDerivAt (x j)
    ((D.negInvGenerator hdec).hasFDerivAt.comp_hasDerivAt (x j) hderiv))

/-- Homogenized drift via $L^2(\mu)$-coordinate derivatives of
$\Phi_i(x) = -\mathcal{L}^{-1}f_i(x, \cdot)$. -/
theorem homogenizedDriftCoeff_eq_inner_deriv_poissonSol (f : (Fin dx → ℝ) → Fin dx → 𝒳 → ℝ)
    (df : (Fin dx → ℝ) → Fin dx → Fin dx → 𝒳 → ℝ) (hf : ∀ x j, MemLpZero (f x j) 2 μ)
    (hdf : ∀ x i j, MemLpZero (df x i j) 2 μ) {x : Fin dx → ℝ} {i : Fin dx}
    (hderiv : ∀ j, HasDerivAt (fun t : ℝ ↦ (hf (Function.update x j t) i).toMeanZeroLp)
      (hdf x i j).toMeanZeroLp (x j)) :
    homogenizedDriftCoeff D hdec (f x) (df x) (hf x) (hdf x) i =
      ∑ j : Fin dx, ⟪(hf x j).memLp.toLp (f x j),
        deriv (fun t : ℝ ↦ (D.poissonSol hdec (hf (Function.update x j t) i) : Lp ℝ 2 μ))
          (x j)⟫_ℝ := by
  rw [homogenizedDriftCoeff_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasDerivAt_poissonSol_coord D hdec f hf (hdf x i j) (hderiv j)).deriv,
    D.transportCoeff_def, (hf x j).coe_toMeanZeroLp, D.coe_poissonSol]

end WithDecay

/-- Joint multiscale PINN loss $\int \sum_i |f_i(x,y) + \mathcal{L}F_i(x)(y)|^2$. -/
def multiscalePinnLoss (ν : Measure (Fin dx → ℝ)) (f : (Fin dx → ℝ) → 𝒳 → Fin dx → ℝ)
    (F : (Fin dx → ℝ) → Fin dx → ↥D.generatorDomain) : ℝ :=
  ∫ p : (Fin dx → ℝ) × 𝒳,
    (∑ i : Fin dx, (f p.1 p.2 i + D.genApply (F p.1 i) p.2) ^ 2) ∂(ν.prod μ)

@[simp, grind =] lemma multiscalePinnLoss_apply (ν : Measure (Fin dx → ℝ))
    (f : (Fin dx → ℝ) → 𝒳 → Fin dx → ℝ) (F : (Fin dx → ℝ) → Fin dx → ↥D.generatorDomain) :
    multiscalePinnLoss D ν f F = ∫ p : (Fin dx → ℝ) × 𝒳,
      (∑ i : Fin dx, (f p.1 p.2 i + D.genApply (F p.1 i) p.2) ^ 2) ∂(ν.prod μ) := by rfl

/-- Nonnegativity of `multiscalePinnLoss`. -/
theorem multiscalePinnLoss_nonneg (ν : Measure (Fin dx → ℝ)) (f : (Fin dx → ℝ) → 𝒳 → Fin dx → ℝ)
    (F : (Fin dx → ℝ) → Fin dx → ↥D.generatorDomain) : 0 ≤ multiscalePinnLoss D ν f F := by
  rw [multiscalePinnLoss_apply]
  exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of `multiscalePinnLoss` at $F_i(x) = -\mathcal{L}^{-1} f_i(x, \cdot)$. -/
theorem multiscalePinnLoss_eq_zero_of_poissonSol {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam) (ν : Measure (Fin dx → ℝ))
    (f : (Fin dx → ℝ) → 𝒳 → Fin dx → ℝ) (hf : ∀ x i, MemLpZero (fun y ↦ f x y i) 2 μ)
    (haesm : AEStronglyMeasurable (fun p : (Fin dx → ℝ) × 𝒳 ↦
      ∑ i : Fin dx, (f p.1 p.2 i + D.genApply (D.poissonSol hdec (hf p.1 i)) p.2) ^ 2)
      (ν.prod μ)) :
    multiscalePinnLoss D ν f (fun x i ↦ D.poissonSol hdec (hf x i)) = 0 := by
  have hslice (x : Fin dx → ℝ) : ∀ᵐ y ∂μ,
      ∑ i : Fin dx, (f x y i + D.genApply (D.poissonSol hdec (hf x i)) y) ^ 2 = 0 := by
    have hc (i : Fin dx) : ∀ᵐ y ∂μ, f x y i + D.genApply (D.poissonSol hdec (hf x i)) y = 0 := by
      have hcoe : (↑(-D.genApply (D.poissonSol hdec (hf x i))) : 𝒳 → ℝ) =ᵐ[μ]
          ↑((hf x i).memLp.toLp (fun y ↦ f x y i)) := by rw [D.neg_genApply_poissonSol]
      filter_upwards [Lp.coeFn_neg (D.genApply (D.poissonSol hdec (hf x i))),
        (hf x i).memLp.coeFn_toLp, hcoe] with y hy1 hy2 hy3
      have hneg : -D.genApply (D.poissonSol hdec (hf x i)) y = f x y i :=
        hy1.symm.trans (hy3.trans hy2); linarith
    filter_upwards [ae_all_iff.mpr hc] with y hy
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hy i, sq, mul_zero]
  rw [multiscalePinnLoss_apply, integral_congr_ae (haesm.ae_eq_mk.trans ?_), integral_zero]
  refine (Measure.ae_prod_iff_ae_ae
    (haesm.stronglyMeasurable_mk.measurable (measurableSet_singleton 0))).mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod haesm.ae_eq_mk] with x hx
  filter_upwards [hx, hslice x] with y hy1 hy2 using hy1.symm.trans hy2

end GenericMultiscale

/-! ### 2. Concrete 5D multiscale SDE example -/

section ConcreteFiveDimExample

/-- Slow drift $f(x, y) = (y_1, y_2, x_1 y_2 - x_2 y_1)^{\mathsf{T}}$ of the 5D SDE. -/
def multiscaleExSlowDrift (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![y 0, y 1, x 0 * y 1 - x 1 * y 0]

@[simp, grind =] lemma multiscaleExSlowDrift_apply (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    multiscaleExSlowDrift x y = ![y 0, y 1, x 0 * y 1 - x 1 * y 0] := by rfl

/-- Fast drift $g_\alpha(y) = (-y_1 - \alpha y_2, -y_2 + \alpha y_1)^{\mathsf{T}}$
of the 5D SDE. -/
def multiscaleExFastDrift (α : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-y 0 - α * y 1, -y 1 + α * y 0]

@[simp, grind =] lemma multiscaleExFastDrift_apply (α : ℝ) (y : Fin 2 → ℝ) :
    multiscaleExFastDrift α y = ![-y 0 - α * y 1, -y 1 + α * y 0] := by rfl

/-- Constant identity fast diffusion coefficient $I_2$ of the 5D SDE. -/
def multiscaleExFastDiff : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1

@[simp, grind =] lemma multiscaleExFastDiff_apply (y : Fin 2 → ℝ) :
    multiscaleExFastDiff y = 1 := by rfl

/-- Infinitesimal generator $\mathcal{L}_\alpha$ of the 2D fast Ornstein–Uhlenbeck process. -/
def multiscaleExFastGen (α : ℝ) : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ :=
  multiscaleFastGenerator (multiscaleExFastDrift α) multiscaleExFastDiff

lemma multiscaleExFastGen_def (α : ℝ) : multiscaleExFastGen α =
    multiscaleFastGenerator (multiscaleExFastDrift α) multiscaleExFastDiff := by rfl

@[simp, grind =] lemma multiscaleExFastGen_apply (α : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) :
    multiscaleExFastGen α φ y =
      multiscaleFastGenerator (multiscaleExFastDrift α) multiscaleExFastDiff φ y := by rfl

/-- Explicit coordinate partial expansion of `multiscaleExFastGen`. -/
theorem multiscaleExFastGen_eq (α : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (y : Fin 2 → ℝ) :
    multiscaleExFastGen α φ y = (-y 0 - α * y 1) * coordPartial 0 φ y +
      (-y 1 + α * y 0) * coordPartial 1 φ y +
      (1 / 2 : ℝ) * (coordPartial 0 (coordPartial 0 φ) y +
        coordPartial 1 (coordPartial 1 φ) y) := by
  rw [multiscaleExFastGen_apply, multiscaleFastGenerator_apply,
    multivariateDiffusionGenerator_apply]
  have h1 : (multiscaleExFastDiff y * (multiscaleExFastDiff y).transpose :
      Matrix (Fin 2) (Fin 2) ℝ) = 1 := by simp [multiscaleExFastDiff_apply]
  simp_rw [h1, Fin.sum_univ_two, Matrix.one_apply]
  simp only [Fin.isValue, multiscaleExFastDrift_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, one_mul, Fin.reduceEq, zero_mul, add_zero, zero_add]

/-- Decomposition of `multiscaleExFastGen` into coordinate Ornstein–Uhlenbeck + rotation. -/
theorem multiscaleExFastGen_eq_coordOrnsteinUhlenbeck (α : ℝ) (φ : (Fin 2 → ℝ) → ℝ)
    (y : Fin 2 → ℝ) : multiscaleExFastGen α φ y = coordOrnsteinUhlenbeck 0 (1 / 2 : ℝ) φ y +
      coordOrnsteinUhlenbeck 1 (1 / 2 : ℝ) φ y +
      α * (y 0 * coordPartial 1 φ y - y 1 * coordPartial 0 φ y) := by
  rw [multiscaleExFastGen_eq, coordOrnsteinUhlenbeck_apply, coordOrnsteinUhlenbeck_apply]; ring

/-- Invariant probability measure $\mu = \mathcal{N}(0, \frac{1}{2} I_2)$ of the fast process. -/
def multiscaleExFastMeasure : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2 : ℝ≥0)

lemma multiscaleExFastMeasure_def :
    multiscaleExFastMeasure = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2 : ℝ≥0) := by rfl

/-- The fast-variable Gaussian reference measure `multiscaleExFastMeasure` is a probability
measure. -/
instance instIsProbabilityMeasureMultiscaleExFastMeasure :
    IsProbabilityMeasure multiscaleExFastMeasure := by
  rw [multiscaleExFastMeasure_def]; infer_instance

private lemma multiscaleExFastMeasure_eq_gaussianRefMeasure :
    multiscaleExFastMeasure = gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0) := by rfl

private lemma integrable_g {F : (Fin 2 → ℝ) → ℝ} (hc : Continuous F)
    (hp : HasPolynomialGrowth F) : Integrable F (gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)) :=
  integrable_gaussianRefMeasure_of_hasPolynomialGrowth (1 / 2 : ℝ≥0) hc hp

/-- Centered first moment $\int y_i\,\mathrm{d}\mu = 0$ under `multiscaleExFastMeasure`. -/
@[simp] theorem integral_coord_multiscaleExFastMeasure (i : Fin 2) :
    ∫ y, y i ∂multiscaleExFastMeasure = 0 := by
  rw [multiscaleExFastMeasure_eq_gaussianRefMeasure]; exact integral_eval_gaussianRefMeasure _ i

/-- Second moment $\int y_i^2\,\mathrm{d}\mu = \frac{1}{2}$ under `multiscaleExFastMeasure`. -/
@[simp] theorem integral_coord_sq_multiscaleExFastMeasure (i : Fin 2) :
    ∫ y, y i ^ 2 ∂multiscaleExFastMeasure = 1 / 2 := by
  rw [multiscaleExFastMeasure_eq_gaussianRefMeasure, integral_eval_sq_gaussianRefMeasure]
  push_cast; norm_num

/-- Cross moment $\int y_1 y_2\,\mathrm{d}\mu = 0$ under `multiscaleExFastMeasure`. -/
@[simp] theorem integral_coord_zero_mul_one_multiscaleExFastMeasure :
    ∫ y, y 0 * y 1 ∂multiscaleExFastMeasure = 0 := by
  rw [multiscaleExFastMeasure_def, show (fun y : Fin 2 → ℝ ↦ y 0 * y 1) = fun y ↦
    ∏ i : Fin 2, (fun t : ℝ ↦ t) (y i) from by ext y; simp [Fin.prod_univ_two]]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ↦ gaussianReal 0 (1 / 2 : ℝ≥0))
    (f := fun _ : Fin 2 ↦ fun t : ℝ ↦ t)]; simp

private lemma integrable_coord_mul_coord (i j : Fin 2) :
    Integrable (fun y : Fin 2 → ℝ ↦ y i * y j) multiscaleExFastMeasure :=
  integrable_g ((continuous_apply i).mul (continuous_apply j))
    (isAdmissibleObservable_eval_mul_eval i j).hasPolynomialGrowth

/-- Bilinear expectation of two linear forms in $y$ under `multiscaleExFastMeasure`. -/
theorem integral_linear_mul_linear_multiscaleExFastMeasure (a b c d : ℝ) :
    ∫ y : Fin 2 → ℝ, (a * y 0 + b * y 1) * (c * y 0 + d * y 1) ∂multiscaleExFastMeasure =
      (1 / 2 : ℝ) * (a * c + b * d) := by
  have hsq (k : Fin 2) (r : ℝ) :
      Integrable (fun y : Fin 2 → ℝ ↦ r * y k ^ 2) multiscaleExFastMeasure := by
    simpa only [sq] using (integrable_coord_mul_coord k k).const_mul r
  rw [show (fun y : Fin 2 → ℝ ↦ (a * y 0 + b * y 1) * (c * y 0 + d * y 1)) = fun y ↦
      a * c * y 0 ^ 2 + b * d * y 1 ^ 2 + (a * d + b * c) * (y 0 * y 1) from
      funext fun _ ↦ by ring,
    integral_add (by simpa only [Pi.add_def] using (hsq 0 _).add (hsq 1 _))
      ((integrable_coord_mul_coord 0 1).const_mul _),
    integral_add (hsq 0 _) (hsq 1 _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_coord_sq_multiscaleExFastMeasure 0,
    integral_coord_sq_multiscaleExFastMeasure 1,
    integral_coord_zero_mul_one_multiscaleExFastMeasure]; ring

/-- Centering condition $\int f(x, y)\,\mu(\mathrm{d}y) = 0$ for the slow drift. -/
theorem integral_multiscaleExSlowDrift_eq_zero (x : Fin 3 → ℝ) (i : Fin 3) :
    ∫ y, multiscaleExSlowDrift x y i ∂multiscaleExFastMeasure = 0 := by
  have hic (k : Fin 2) : Integrable (fun y : Fin 2 → ℝ ↦ y k) multiscaleExFastMeasure :=
    integrable_g (continuous_apply k) (isAdmissibleObservable_eval k).hasPolynomialGrowth
  fin_cases i
  · simp [multiscaleExSlowDrift_apply]
  · simp [multiscaleExSlowDrift_apply]
  · change ∫ y : Fin 2 → ℝ, (x 0 * y 1 - x 1 * y 0) ∂multiscaleExFastMeasure = 0
    rw [integral_sub ((hic 1).const_mul _) ((hic 0).const_mul _), integral_const_mul,
      integral_const_mul, integral_coord_multiscaleExFastMeasure,
      integral_coord_multiscaleExFastMeasure]; ring

/-- One-dimensional Gaussian integration by parts at variance $1/2$. -/
theorem integral_deriv_gaussianReal_half (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hyg : Integrable (fun y : ℝ ↦ y * g y) (gaussianReal 0 (1 / 2 : ℝ≥0)))
    (hdg : Integrable (deriv g) (gaussianReal 0 (1 / 2 : ℝ≥0))) :
    ∫ y, deriv g y ∂gaussianReal 0 (1 / 2 : ℝ≥0) =
      2 * ∫ y, y * g y ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
  have hibp := integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 (1 / 2 : ℝ≥0) g hg
    (by simpa only [sub_zero] using hyg) hdg
  simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hibp; linarith

private lemma contDiff_coordPartial_of_succ {n : ℕ} (i : Fin 2) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) φ) : ContDiff ℝ (n : ℕ∞ω) (coordPartial i φ) := by
  have hcp : coordPartial i φ = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1))
      (fderiv ℝ φ y) := funext fun y ↦ by
    rw [coordPartial_apply, (hφ.differentiable (by positivity) y).lineDeriv_eq_fderiv]; rfl
  rw [hcp]; exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp
    (hφ.fderiv_right (m := (n : ℕ∞ω)) (le_of_eq (by push_cast; rfl)))

private lemma coordPartial_mul_of_differentiableAt (i : Fin 2) {F G : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  simp only [coordPartial_eq_deriv_update]
  have hup {H : (Fin 2 → ℝ) → ℝ} (hH : DifferentiableAt ℝ H x) :
      DifferentiableAt ℝ (fun t ↦ H (Function.update x i t)) (x i) :=
    (by simpa only [Function.update_eq_self] using hH :
      DifferentiableAt ℝ H (Function.update x i (x i))).comp (x i)
      (differentiable_update_coord x i).differentiableAt
  simpa only [Function.update_eq_self] using deriv_fun_mul (hup hF) (hup hG)

private lemma integral_rot_eq_zero {F : (Fin 2 → ℝ) → ℝ} (hdF : Differentiable ℝ F)
    (hFp : HasPolynomialGrowth F) (hF1p : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i F))
    (hF1c : ∀ i : Fin 2, Continuous (coordPartial i F)) :
    ∫ y, (y 0 * coordPartial 1 F y - y 1 * coordPartial 0 F y)
        ∂(gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)) = 0 := by
  let μg := gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)
  have hm (i j : Fin 2) : Integrable (fun y : Fin 2 → ℝ ↦ y j * coordPartial i F y) μg :=
    integrable_g ((continuous_apply j).mul (hF1c i)) ((hF1p i).eval_mul j)
  have hibp {i j : Fin 2} (hij : i ≠ j) : ∫ y, y i * (y j * F y) ∂μg =
      (1 / 2 : ℝ) * ∫ y, y j * coordPartial i F y ∂μg := by
    have hcp : coordPartial i (fun y : Fin 2 → ℝ ↦ y j * F y) =
        fun y ↦ y j * coordPartial i F y := coordPartial_mul_of_left_zero i
      (fun _ ↦ by simp [hij.symm]) (fun y ↦ hdF.comp (differentiable_update_coord y i))
      (fun _ ↦ by simp [hij.symm])
    have hp : Integrable (fun y : Fin 2 → ℝ ↦ y i * (y j * F y)) μg := integrable_g
      ((continuous_apply i).mul ((continuous_apply j).mul hdF.continuous))
      ((hFp.eval_mul j).eval_mul i)
    have h := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i (1 / 2 : ℝ≥0)
      (fun y ↦ ((differentiable_apply j).fun_mul hdF).comp (differentiable_update_coord y i))
      (by rw [hcp]; exact hm i j) hp
    rw [hcp] at h; simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
  have h10 := hibp (by decide : (1 : Fin 2) ≠ 0); have h01 := hibp (by decide : (0 : Fin 2) ≠ 1)
  have hswap : ∫ y, y 1 * (y 0 * F y) ∂μg = ∫ y, y 0 * (y 1 * F y) ∂μg :=
    integral_congr_ae (.of_forall fun y ↦ mul_left_comm (y 1) (y 0) (F y))
  rw [integral_sub (hm 1 0) (hm 0 1)]; linarith

private lemma integral_coordOU_mul_eq (i : Fin 2) {φ ψ : (Fin 2 → ℝ) → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hdψ : Differentiable ℝ ψ) (hψ_poly : HasPolynomialGrowth ψ)
    (hφ1_poly : HasPolynomialGrowth (coordPartial i φ))
    (hφ2_poly : HasPolynomialGrowth (coordPartial i (coordPartial i φ)))
    (hdψ_poly : HasPolynomialGrowth (coordPartial i ψ))
    (hdψ_cont : Continuous (coordPartial i ψ)) :
    Integrable (fun y ↦ coordOrnsteinUhlenbeck i (1 / 2 : ℝ) φ y * ψ y)
        (gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)) ∧
      ∫ y, coordOrnsteinUhlenbeck i (1 / 2 : ℝ) φ y * ψ y
          ∂(gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)) =
        -(1 / 2 : ℝ) * ∫ y, coordPartial i φ y * coordPartial i ψ y
          ∂(gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)) := by
  let μg := gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)
  have h1 := contDiff_coordPartial_of_succ (n := 1) i hφ_c2
  have h1d := h1.differentiable one_ne_zero
  have h2c := (contDiff_coordPartial_of_succ (n := 0) i h1).continuous
  have hF1 : Integrable (fun y : Fin 2 → ℝ ↦ coordPartial i (coordPartial i φ) y * ψ y) μg :=
    integrable_g (h2c.mul hdψ.continuous) (hφ2_poly.mul hψ_poly)
  have hF2 : Integrable (fun y : Fin 2 → ℝ ↦ y i * (coordPartial i φ y * ψ y)) μg :=
    integrable_g ((continuous_apply i).mul (h1.continuous.mul hdψ.continuous))
      ((hφ1_poly.mul hψ_poly).eval_mul i)
  have hgrad : Integrable (fun y : Fin 2 → ℝ ↦ coordPartial i φ y * coordPartial i ψ y) μg :=
    integrable_g (h1.continuous.mul hdψ_cont) (hφ1_poly.mul hdψ_poly)
  have hcp : coordPartial i (fun y : Fin 2 → ℝ ↦ coordPartial i φ y * ψ y) = fun y ↦
      coordPartial i (coordPartial i φ) y * ψ y + coordPartial i φ y * coordPartial i ψ y :=
    funext fun y ↦ coordPartial_mul_of_differentiableAt i (h1d y) (hdψ y)
  have hs : (fun y : Fin 2 → ℝ ↦ coordOrnsteinUhlenbeck i (1 / 2 : ℝ) φ y * ψ y) = fun y ↦
      (1 / 2 : ℝ) * (coordPartial i (coordPartial i φ) y * ψ y) -
        y i * (coordPartial i φ y * ψ y) := by ext y; rw [coordOrnsteinUhlenbeck_apply]; ring
  refine ⟨by rw [hs]; exact (hF1.const_mul _).sub hF2, ?_⟩
  have hibp := integral_eval_mul_eq_mul_integral_coordPartial_gaussianRefMeasure i (1 / 2 : ℝ≥0)
    (fun y ↦ (h1d.fun_mul hdψ).comp (differentiable_update_coord y i))
    (by rw [hcp]; exact hF1.add hgrad) hF2
  rw [hcp, integral_add hF1 hgrad] at hibp
  rw [hs, integral_sub (hF1.const_mul _) hF2, integral_const_mul]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hibp; linarith

/-- Exact $L^2(\mu)$-adjointness $\int (\mathcal{L}_\alpha\varphi)\psi\,\mathrm{d}\mu =
\int \varphi(\mathcal{L}_{-\alpha}\psi)\,\mathrm{d}\mu$ under `multiscaleExFastMeasure`. -/
theorem integrable_and_integral_multiscaleExFastGen_mul_eq (α : ℝ) {φ ψ : (Fin 2 → ℝ) → ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hψ_c2 : ContDiff ℝ 2 ψ) (hφ_poly : HasPolynomialGrowth φ)
    (hψ_poly : HasPolynomialGrowth ψ) (hφ1 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i φ))
    (hψ1 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i ψ))
    (hφ2 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i (coordPartial i φ)))
    (hψ2 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i (coordPartial i ψ))) :
    Integrable (fun y ↦ multiscaleExFastGen α φ y * ψ y) multiscaleExFastMeasure ∧
      ∫ y, multiscaleExFastGen α φ y * ψ y ∂multiscaleExFastMeasure =
        ∫ y, φ y * multiscaleExFastGen (-α) ψ y ∂multiscaleExFastMeasure := by
  rw [multiscaleExFastMeasure_eq_gaussianRefMeasure]
  let μg := gaussianRefMeasure (Fin 2) (1 / 2 : ℝ≥0)
  let ou (i : Fin 2) (F : (Fin 2 → ℝ) → ℝ) := coordOrnsteinUhlenbeck i (1 / 2 : ℝ) F
  let rot (F : (Fin 2 → ℝ) → ℝ) y := y 0 * coordPartial 1 F y - y 1 * coordPartial 0 F y
  have hdφ := hφ_c2.differentiable two_ne_zero; have hdψ := hψ_c2.differentiable two_ne_zero
  have hcφ1 (i : Fin 2) := (contDiff_coordPartial_of_succ (n := 1) i hφ_c2).continuous
  have hcψ1 (i : Fin 2) := (contDiff_coordPartial_of_succ (n := 1) i hψ_c2).continuous
  have hL (i : Fin 2) :=
    integral_coordOU_mul_eq i hφ_c2 hdψ hψ_poly (hφ1 i) (hφ2 i) (hψ1 i) (hcψ1 i)
  have hR (i : Fin 2) :=
    integral_coordOU_mul_eq i hψ_c2 hdφ hφ_poly (hψ1 i) (hψ2 i) (hφ1 i) (hcφ1 i)
  have hou_sym (i : Fin 2) : ∫ y, ou i φ y * ψ y ∂μg = ∫ y, φ y * ou i ψ y ∂μg := by
    rw [(hL i).2, ← integral_congr_ae (.of_forall fun y ↦ mul_comm (ou i ψ y) (φ y)), (hR i).2,
      integral_congr_ae (.of_forall fun y ↦ mul_comm (coordPartial i φ y) (coordPartial i ψ y))]
  have hrot_l : Integrable (fun y ↦ rot φ y * ψ y) μg := integrable_g
    ((((continuous_apply 0).mul (hcφ1 1)).sub ((continuous_apply 1).mul (hcφ1 0))).mul
      hdψ.continuous) ((((hφ1 1).eval_mul 0).sub ((hφ1 0).eval_mul 1)).mul hψ_poly)
  have hrot_r : Integrable (fun y ↦ φ y * rot ψ y) μg := integrable_g (hdφ.continuous.mul
    (((continuous_apply 0).mul (hcψ1 1)).sub ((continuous_apply 1).mul (hcψ1 0))))
    (hφ_poly.mul (((hψ1 1).eval_mul 0).sub ((hψ1 0).eval_mul 1)))
  have hcp (j : Fin 2) : coordPartial j (fun z ↦ φ z * ψ z) =
      fun y ↦ coordPartial j φ y * ψ y + φ y * coordPartial j ψ y :=
    funext fun y ↦ coordPartial_mul_of_differentiableAt j (hdφ y) (hdψ y)
  have hrot_skew : ∫ y, rot φ y * ψ y ∂μg = -∫ y, φ y * rot ψ y ∂μg := by
    have hprod := integral_rot_eq_zero (hdφ.fun_mul hdψ) (hφ_poly.mul hψ_poly)
      (fun j ↦ hcp j ▸ ((hφ1 j).mul hψ_poly).add (hφ_poly.mul (hψ1 j)))
      (fun j ↦ hcp j ▸ ((hcφ1 j).mul hdψ.continuous).add (hdφ.continuous.mul (hcψ1 j)))
    have hadd : ∫ y, (y 0 * coordPartial 1 (fun z ↦ φ z * ψ z) y -
        y 1 * coordPartial 0 (fun z ↦ φ z * ψ z) y) ∂μg =
        ∫ y, rot φ y * ψ y ∂μg + ∫ y, φ y * rot ψ y ∂μg := by
      rw [← integral_add hrot_l hrot_r]
      exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [rot]; rw [hcp 1, hcp 0]; ring)
    linarith
  have hRi (i : Fin 2) : Integrable (fun y ↦ φ y * ou i ψ y) μg := by
    simpa only [mul_comm] using (hR i).1
  have hL_eq : (fun y ↦ multiscaleExFastGen α φ y * ψ y) = fun y ↦
      (ou 0 φ y * ψ y + ou 1 φ y * ψ y) + α * (rot φ y * ψ y) :=
    funext fun y ↦ by rw [multiscaleExFastGen_eq_coordOrnsteinUhlenbeck]; dsimp [ou, rot]; ring
  have hR_eq : (fun y ↦ φ y * multiscaleExFastGen (-α) ψ y) = fun y ↦
      (φ y * ou 0 ψ y + φ y * ou 1 ψ y) + (-α) * (φ y * rot ψ y) :=
    funext fun y ↦ by rw [multiscaleExFastGen_eq_coordOrnsteinUhlenbeck]; dsimp [ou, rot]; ring
  refine ⟨hL_eq ▸ ((hL 0).1.add (hL 1).1).add (hrot_l.const_mul α), ?_⟩
  rw [hL_eq, hR_eq, integral_add (by simpa only [Pi.add_def] using (hL 0).1.add (hL 1).1)
    (hrot_l.const_mul α), integral_add (hL 0).1 (hL 1).1, integral_const_mul,
    integral_add (by simpa only [Pi.add_def] using (hRi 0).add (hRi 1)) (hrot_r.const_mul (-α)),
    integral_add (hRi 0) (hRi 1), integral_const_mul, hou_sym 0, hou_sym 1, hrot_skew]; ring

/-- Infinitesimal invariance $\int (\mathcal{L}_\alpha \varphi)\,\mathrm{d}\mu = 0$ for $C^2$
observables with polynomial-growth derivatives. -/
theorem integrable_and_integral_multiscaleExFastGen_eq_zero_of_polyGrowth (α : ℝ)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ_c2 : ContDiff ℝ 2 φ) (hφ_poly : HasPolynomialGrowth φ)
    (hd1 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i φ))
    (hd2 : ∀ i : Fin 2, HasPolynomialGrowth (coordPartial i (coordPartial i φ))) :
    Integrable (multiscaleExFastGen α φ) multiscaleExFastMeasure ∧
      ∫ y, multiscaleExFastGen α φ y ∂multiscaleExFastMeasure = 0 := by
  have hcp (c : ℝ) (i : Fin 2) : coordPartial i (fun _ : Fin 2 → ℝ ↦ c) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ coordPartial_const i c y
  have haux := integrable_and_integral_multiscaleExFastGen_mul_eq α hφ_c2 contDiff_const hφ_poly
    (hasPolynomialGrowth_const 1) hd1 (fun i ↦ hcp 1 i ▸ hasPolynomialGrowth_const 0) hd2
    (fun i ↦ by rw [hcp 1 i, hcp 0 i]; exact hasPolynomialGrowth_const 0)
  have hgen0 : multiscaleExFastGen (-α) (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) = 0 := by
    ext y; rw [multiscaleExFastGen_apply, multiscaleFastGenerator_apply,
      multivariateDiffusionGenerator_const]
  exact ⟨by simpa only [mul_one] using haux.1,
    by simpa only [mul_one, hgen0, Pi.zero_apply, mul_zero, integral_zero] using haux.2⟩

/-- Infinitesimal invariance $\int (\mathcal{L}_\alpha \varphi)\,\mathrm{d}\mu = 0$ for
admissible observables $\varphi \in \mathcal{P}^\infty(\mathbb{R}^2)$. -/
theorem integral_multiscaleExFastGen_eq_zero_of_isAdmissibleObservable (α : ℝ)
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) :
    Integrable (multiscaleExFastGen α φ) multiscaleExFastMeasure ∧
      ∫ y, multiscaleExFastGen α φ y ∂multiscaleExFastMeasure = 0 :=
  integrable_and_integral_multiscaleExFastGen_eq_zero_of_polyGrowth α
    (hφ.contDiff.of_le (by simp)) hφ.hasPolynomialGrowth
    (fun i ↦ (hφ.coordPartial_contDiff_and_poly i).2.1)
    (fun i ↦ (hφ.coordPartial_contDiff_and_poly i).2.2.2)

/-- Concrete quadratic invariance witness $\int \mathcal{L}_\alpha(y_i^2)\,\mathrm{d}\mu = 0$. -/
theorem integral_multiscaleExFastGen_sq_eq_zero (α : ℝ) (i : Fin 2) :
    ∫ y, multiscaleExFastGen α (fun y' : Fin 2 → ℝ ↦ y' i ^ 2) y ∂multiscaleExFastMeasure = 0 :=
  (integral_multiscaleExFastGen_eq_zero_of_isAdmissibleObservable α
    (isAdmissibleObservable_eval_sq i)).2

/-- Admissible-observable specialization of skew-adjointness for `multiscaleExFastGen`. -/
theorem integral_multiscaleExFastGen_mul_eq_of_isAdmissibleObservable (α : ℝ)
    {φ ψ : (Fin 2 → ℝ) → ℝ} (hφ : IsAdmissibleObservable φ) (hψ : IsAdmissibleObservable ψ) :
    ∫ y, multiscaleExFastGen α φ y * ψ y ∂multiscaleExFastMeasure =
      ∫ y, φ y * multiscaleExFastGen (-α) ψ y ∂multiscaleExFastMeasure :=
  (integrable_and_integral_multiscaleExFastGen_mul_eq α (hφ.contDiff.of_le (by simp))
    (hψ.contDiff.of_le (by simp)) hφ.hasPolynomialGrowth hψ.hasPolynomialGrowth
    (fun i ↦ (hφ.coordPartial_contDiff_and_poly i).2.1)
    (fun i ↦ (hψ.coordPartial_contDiff_and_poly i).2.1)
    (fun i ↦ (hφ.coordPartial_contDiff_and_poly i).2.2.2)
    (fun i ↦ (hψ.coordPartial_contDiff_and_poly i).2.2.2)).2

/-- Closed-form forward Poisson solution $\mathscr{F}_\alpha(x, y)$ for the 5D multiscale SDE. -/
def multiscaleExPoissonSol (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(y 0 - α * y 1) / (1 + α ^ 2), (α * y 0 + y 1) / (1 + α ^ 2),
    ((α * x 0 - x 1) * y 0 + (x 0 + α * x 1) * y 1) / (1 + α ^ 2)]

@[simp, grind =] lemma multiscaleExPoissonSol_apply (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    multiscaleExPoissonSol α x y =
      ![(y 0 - α * y 1) / (1 + α ^ 2), (α * y 0 + y 1) / (1 + α ^ 2),
        ((α * x 0 - x 1) * y 0 + (x 0 + α * x 1) * y 1) / (1 + α ^ 2)] := by rfl

private lemma neg_multiscaleExFastGen_linear_fin2 (α a b : ℝ) (y : Fin 2 → ℝ) :
    -multiscaleExFastGen α (fun y' : Fin 2 → ℝ ↦ a * y' 0 + b * y' 1) y =
      (a - α * b) * y 0 + (α * a + b) * y 1 := by
  have h0 : coordPartial (0 : Fin 2) (fun y' : Fin 2 → ℝ ↦ a * y' 0 + b * y' 1) = fun _ ↦ a :=
    funext fun z ↦ by rw [coordPartial_eq_deriv_update]; simp [Function.update_of_ne]
  have h1 : coordPartial (1 : Fin 2) (fun y' : Fin 2 → ℝ ↦ a * y' 0 + b * y' 1) = fun _ ↦ b :=
    funext fun z ↦ by rw [coordPartial_eq_deriv_update]; simp [Function.update_of_ne]
  rw [multiscaleExFastGen_eq, h0, h1, coordPartial_const, coordPartial_const]; ring

/-- Pointwise PDE identity $-\mathcal{L}_\alpha\mathscr{F}_\alpha(x, \cdot)_i = f_i(x, \cdot)$. -/
theorem neg_multiscaleExFastGen_poissonSol (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (i : Fin 3) : -multiscaleExFastGen α (fun y' ↦ multiscaleExPoissonSol α x y' i) y =
      multiscaleExSlowDrift x y i := by
  have hpos : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  let c : Fin 3 → Fin 2 → ℝ := ![![1, -α], ![α, 1], ![α * x 0 - x 1, x 0 + α * x 1]]
  have hfn : (fun y' : Fin 2 → ℝ ↦ multiscaleExPoissonSol α x y' i) =
      fun y' ↦ (c i 0 / (1 + α ^ 2)) * y' 0 + (c i 1 / (1 + α ^ 2)) * y' 1 := by
    ext y'; fin_cases i <;> simp [c, multiscaleExPoissonSol_apply] <;> ring
  rw [hfn, neg_multiscaleExFastGen_linear_fin2]
  fin_cases i <;> simp [c, multiscaleExSlowDrift_apply] <;> field_simp [hpos] <;> ring

/-- Adjoint Poisson solution $\mathscr{F}^*_\alpha(x, y) = \mathscr{F}_{-\alpha}(x, y)$. -/
def multiscaleExAdjPoissonSol (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  multiscaleExPoissonSol (-α) x y

@[simp, grind =] lemma multiscaleExAdjPoissonSol_apply (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    multiscaleExAdjPoissonSol α x y = multiscaleExPoissonSol (-α) x y := by rfl

/-- Pointwise adjoint PDE identity
$-\mathcal{L}_{-\alpha}\mathscr{F}^*_\alpha(x, \cdot)_i = f_i(x, \cdot)$. -/
theorem neg_multiscaleExFastGen_adjPoissonSol (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (i : Fin 3) : -multiscaleExFastGen (-α) (fun y' ↦ multiscaleExAdjPoissonSol α x y' i) y =
      multiscaleExSlowDrift x y i :=
  neg_multiscaleExFastGen_poissonSol (-α) x y i

/-- Homogenized drift integral
$F_i(x) = \int \sum_j f_j(x,y)\partial_{x_j}\mathscr{F}_{\alpha,i}(x,y)\,\mathrm{d}\mu$. -/
def multiscaleExHomogDriftIntegral (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∫ y, ∑ j : Fin 3, multiscaleExSlowDrift x y j *
    coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y i) x ∂multiscaleExFastMeasure

@[simp, grind =] lemma multiscaleExHomogDriftIntegral_apply (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    multiscaleExHomogDriftIntegral α x i = ∫ y, ∑ j : Fin 3, multiscaleExSlowDrift x y j *
      coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y i) x ∂multiscaleExFastMeasure := by
  rfl

private lemma coordPartial_multiscaleExPoissonSol_two (α : ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (j : Fin 3) : coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y 2) x =
      if j = 0 then (α * y 0 + y 1) / (1 + α ^ 2)
      else if j = 1 then (-y 0 + α * y 1) / (1 + α ^ 2) else 0 := by
  rw [coordPartial_eq_deriv_update]; fin_cases j
  · change deriv (fun t ↦ multiscaleExPoissonSol α (Function.update x 0 t) y 2) (x 0) = _
    rw [show (fun t : ℝ ↦ multiscaleExPoissonSol α (Function.update x 0 t) y 2) = fun t ↦
      (α * y 0 + y 1) / (1 + α ^ 2) * t + (α * x 1 * y 1 - x 1 * y 0) / (1 + α ^ 2) from
      funext fun t ↦ by simp [multiscaleExPoissonSol_apply, Function.update_of_ne]; ring]; simp
  · change deriv (fun t ↦ multiscaleExPoissonSol α (Function.update x 1 t) y 2) (x 1) = _
    rw [show (fun t : ℝ ↦ multiscaleExPoissonSol α (Function.update x 1 t) y 2) = fun t ↦
      (-y 0 + α * y 1) / (1 + α ^ 2) * t + (α * x 0 * y 0 + x 0 * y 1) / (1 + α ^ 2) from
      funext fun t ↦ by simp [multiscaleExPoissonSol_apply, Function.update_of_ne]; ring]; simp
  · change deriv (fun t ↦ multiscaleExPoissonSol α (Function.update x 2 t) y 2) (x 2) = _
    rw [show (fun t : ℝ ↦ multiscaleExPoissonSol α (Function.update x 2 t) y 2) = fun _ ↦
      ((α * x 0 - x 1) * y 0 + (x 0 + α * x 1) * y 1) / (1 + α ^ 2) from
      funext fun t ↦ by simp [multiscaleExPoissonSol_apply, Function.update_of_ne]]; simp

/-- Exact evaluation of `multiscaleExHomogDriftIntegral`: $(0, 0, \alpha / (1 + \alpha^2))$. -/
theorem multiscaleExHomogDriftIntegral_eq (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    multiscaleExHomogDriftIntegral α x i = if i = 2 then α / (1 + α ^ 2) else 0 := by
  rw [multiscaleExHomogDriftIntegral_apply]; fin_cases i
  · change ∫ y, ∑ j : Fin 3, multiscaleExSlowDrift x y j *
      coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y 0) x ∂multiscaleExFastMeasure = _
    simp
  · change ∫ y, ∑ j : Fin 3, multiscaleExSlowDrift x y j *
      coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y 1) x ∂multiscaleExFastMeasure = _
    simp
  · change ∫ y, ∑ j : Fin 3, multiscaleExSlowDrift x y j *
      coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y 2) x ∂multiscaleExFastMeasure = _
    have hsum (y : Fin 2 → ℝ) : ∑ j : Fin 3, multiscaleExSlowDrift x y j *
          coordPartial j (fun x' ↦ multiscaleExPoissonSol α x' y 2) x =
        (α / (1 + α ^ 2)) * y 0 ^ 2 + (α / (1 + α ^ 2)) * y 1 ^ 2 := by
      rw [Fin.sum_univ_three]; simp only [Fin.isValue, multiscaleExSlowDrift_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        coordPartial_multiscaleExPoissonSol_two, ↓reduceIte, Fin.reduceEq, mul_zero,
        add_zero]; ring
    have hsq (k : Fin 2) : Integrable (fun y : Fin 2 → ℝ ↦ (α / (1 + α ^ 2)) * y k ^ 2)
        multiscaleExFastMeasure :=
      ((integrable_coord_mul_coord k k).const_mul (α / (1 + α ^ 2))).congr
        (.of_forall fun y ↦ by dsimp only; ring)
    simp_rw [hsum]; rw [integral_add (hsq 0) (hsq 1), integral_const_mul, integral_const_mul,
      integral_coord_sq_multiscaleExFastMeasure 0, integral_coord_sq_multiscaleExFastMeasure 1]
    simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; ring

/-- Vanishing of the first component $F_1(x) = 0$ of `multiscaleExHomogDriftIntegral`. -/
theorem multiscaleExHomogDriftIntegral_zero (α : ℝ) (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral α x 0 = 0 := by rw [multiscaleExHomogDriftIntegral_eq]; simp

/-- Vanishing of the second component $F_2(x) = 0$ of `multiscaleExHomogDriftIntegral`. -/
theorem multiscaleExHomogDriftIntegral_one (α : ℝ) (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral α x 1 = 0 := by rw [multiscaleExHomogDriftIntegral_eq]; simp

/-- Exact third component $F_3(x) = \alpha / (1 + \alpha^2)$ of
`multiscaleExHomogDriftIntegral`. -/
theorem multiscaleExHomogDriftIntegral_two (α : ℝ) (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral α x 2 = α / (1 + α ^ 2) := by
  rw [multiscaleExHomogDriftIntegral_eq]; simp

/-- Counterexample showing that the true homogenized third-component drift
$\frac{\alpha}{1+\alpha^2}$ differs from $\frac{1}{1+\alpha^2}$ for all $\alpha \neq 1$. -/
theorem multiscaleExHomogDriftIntegral_two_ne_printed {α : ℝ} (hα : α ≠ 1) (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral α x 2 ≠ 1 / (1 + α ^ 2) := by
  rw [multiscaleExHomogDriftIntegral_two]
  exact fun heq ↦ hα ((div_left_inj₀ (by positivity : (1 + α ^ 2 : ℝ) ≠ 0)).mp heq)

/-- Concrete witness at $\alpha = 2$ demonstrating the missing $\alpha$ numerator factor. -/
theorem multiscaleExHomogDriftIntegral_two_ne_printed_at_two (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral 2 x 2 ≠ 1 / (1 + (2 : ℝ) ^ 2) :=
  multiscaleExHomogDriftIntegral_two_ne_printed (by norm_num) x

/-- At $\alpha = 1$, the true drift $\frac{\alpha}{1 + \alpha^2}$ and printed drift coincide. -/
theorem multiscaleExHomogDriftIntegral_one_two (x : Fin 3 → ℝ) :
    multiscaleExHomogDriftIntegral 1 x 2 = 1 / (1 + (1 : ℝ) ^ 2) := by
  rw [multiscaleExHomogDriftIntegral_two]

/-- Effective covariance factor
$A^0_{ij}(x) = \int f_i(x,y)\mathscr{F}_{\alpha,j}(x,y)\,\mathrm{d}\mu$. -/
def multiscaleExHomogDiffZeroIntegral (α : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∫ y, multiscaleExSlowDrift x y i * multiscaleExPoissonSol α x y j ∂multiscaleExFastMeasure

@[simp, grind =] lemma multiscaleExHomogDiffZeroIntegral_apply (α : ℝ) (x : Fin 3 → ℝ)
    (i j : Fin 3) : multiscaleExHomogDiffZeroIntegral α x i j =
      ∫ y, multiscaleExSlowDrift x y i * multiscaleExPoissonSol α x y j
        ∂multiscaleExFastMeasure := by rfl

/-- Exact closed-form evaluation of `multiscaleExHomogDiffZeroIntegral`. -/
theorem multiscaleExHomogDiffZeroIntegral_eq (α : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    multiscaleExHomogDiffZeroIntegral α x i j = (1 / 2 : ℝ) * (1 + α ^ 2)⁻¹ *
      (![![1, α, α * x 0 - x 1], ![-α, 1, x 0 + α * x 1],
         ![-x 1 - α * x 0, x 0 - α * x 1, x 0 ^ 2 + x 1 ^ 2]] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
  let a : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-x 1, x 0]]
  let b : Fin 3 → Fin 2 → ℝ := ![![1, -α], ![α, 1], ![α * x 0 - x 1, x 0 + α * x 1]]
  have ha (k : Fin 3) (y : Fin 2 → ℝ) :
      multiscaleExSlowDrift x y k = a k 0 * y 0 + a k 1 * y 1 := by
    fin_cases k <;> simp [a, multiscaleExSlowDrift_apply]; ring
  have hb (k : Fin 3) (y : Fin 2 → ℝ) : multiscaleExPoissonSol α x y k =
      ((1 + α ^ 2)⁻¹ * b k 0) * y 0 + ((1 + α ^ 2)⁻¹ * b k 1) * y 1 := by
    fin_cases k <;> simp [b, multiscaleExPoissonSol_apply] <;> ring
  rw [multiscaleExHomogDiffZeroIntegral_apply, show (fun y : Fin 2 → ℝ ↦
      multiscaleExSlowDrift x y i * multiscaleExPoissonSol α x y j) = fun y ↦ (a i 0 * y 0 +
      a i 1 * y 1) * (((1 + α ^ 2)⁻¹ * b j 0) * y 0 + ((1 + α ^ 2)⁻¹ * b j 1) * y 1) from
    funext fun y ↦ by rw [ha, hb], integral_linear_mul_linear_multiscaleExFastMeasure]
  fin_cases i <;> fin_cases j <;> simp [a, b] <;> ring

/-- Effective homogenized diffusion matrix $A^0(x) + A^0(x)^{\mathsf{T}}$ for the 5D SDE. -/
def multiscaleExHomogDiffMatrix (α : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    multiscaleExHomogDiffZeroIntegral α x i j + multiscaleExHomogDiffZeroIntegral α x j i

@[simp, grind =] lemma multiscaleExHomogDiffMatrix_apply (α : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    multiscaleExHomogDiffMatrix α x i j = multiscaleExHomogDiffZeroIntegral α x i j +
      multiscaleExHomogDiffZeroIntegral α x j i := by rfl

/-- Symmetry of `multiscaleExHomogDiffMatrix`. -/
theorem multiscaleExHomogDiffMatrix_isSymm (α : ℝ) (x : Fin 3 → ℝ) :
    (multiscaleExHomogDiffMatrix α x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, multiscaleExHomogDiffMatrix_apply]; ring

/-- Homogenized noise dispersion matrix $\Sigma(x) \in \mathbb{R}^{3 \times 2}$ of the 5D SDE. -/
def multiscaleExHomogSigma (α : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  (1 + α ^ 2)⁻¹ • ![![1, -α], ![α, 1], ![α * x 0 - x 1, α * x 1 + x 0]]

@[simp, grind =] lemma multiscaleExHomogSigma_apply (α : ℝ) (x : Fin 3 → ℝ) (i : Fin 3)
    (k : Fin 2) : multiscaleExHomogSigma α x i k =
      (1 + α ^ 2)⁻¹ * ![![1, -α], ![α, 1], ![α * x 0 - x 1, α * x 1 + x 0]] i k := by rfl

/-- Exact factorization $A^0(x) + A^0(x)^{\mathsf{T}} = \Sigma(x) \Sigma(x)^{\mathsf{T}}$ for the
homogenized 5D SDE. -/
theorem multiscaleExHomogDiffMatrix_eq_sigma_mul_transpose (α : ℝ) (x : Fin 3 → ℝ) :
    multiscaleExHomogDiffMatrix α x =
      multiscaleExHomogSigma α x * (multiscaleExHomogSigma α x).transpose := by
  have hpos : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  ext i j
  simp only [multiscaleExHomogDiffMatrix_apply, multiscaleExHomogDiffZeroIntegral_eq,
    Matrix.mul_apply, Matrix.transpose_apply, multiscaleExHomogSigma_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hpos] <;> ring

end ConcreteFiveDimExample

end Papers.arxiv_2410_00278

end
end
