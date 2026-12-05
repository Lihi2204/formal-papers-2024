module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import PaperLib.Probability.LevyProcess.HuntHypothesis
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Foundational Phase-Space Geometry, Mixed Derivatives, and Asymptotic Profile $\mathcal{N}_\beta$

Foundational definitions, phase-space geometry, mixed Fréchet derivatives, anisotropic kinetic
scaling, transport shear, the asymptotic profile $\mathcal{N}_\beta$, Grube comparison bounds,
and the standing kernel assumption `(1.7)` for Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Phase space and mixed derivatives**: `PhaseSpace`, `phaseVec`, `phasePos`, `phaseVel`,
  `phasePosCLM`, `phaseVelCLM`, `phaseVecCLM`, `phaseInlLI`, `phaseInrLI`, `phaseEquiv`,
  `measurePreserving_phaseEquiv`, `integral_phaseSpace_eq`, `lintegral_phaseSpace_eq`,
  `mixedSpaceVelFDeriv`, `norm_mixedSpaceVelFDeriv_le_iteratedFDeriv`,
  `norm_mixedSpaceVelFDeriv_comp_scale`.
* **Phase-space transformations and cubes**: `galileanShift`, `measurePreserving_galileanShift`,
  `kineticScale`, `kineticScale_mul`, `transportShear`, `norm_transportShear_le`,
  `norm_transportShear_one_sq_add_neg_one_sq`, `phaseCube`, `isCompact_phaseCube`.
* **Asymptotic profile $\mathcal{N}_\beta$ and Grube comparison**: `minShearNorm`, `shearFactor`,
  `kineticKernelN`, `minShearNorm_eq_piecewise`, `kineticKernelN_eq_piecewise`,
  `kineticKernelN_dim_one_eq_piecewise`, `unitDir`, `phaseCosAngle`,
  `kineticKernelN_asymp_grube`, `kineticKernelN_dim_one_asymp_grube`.
* **Spherical measure and standing kernel assumption**: `sphereSurfaceMeasure`,
  `integral_eq_integral_sphereSurfaceMeasure`, `integral_sphereSurfaceMeasure_eq_zero_iff`,
  `IsStableLikeKernel`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.1: standing assumption `(1.7)`, Galilean shift, kinetic scaling, transport shear,
    asymptotic profile $\mathcal{N}_\beta$, and piecewise decomposition.
  * Section 1.2: Grube comparison profiles and one-dimensional phase-plane equivalence.
  * Section 1.3 and Section 2: phase-space cubes $Q_r(z)$ and parallelogram identity.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### Phase space, coordinate projections, volume preservation, and mixed Fréchet derivatives -/

/-- Euclidean phase space $\mathbb{R}^d \times \mathbb{R}^d$ endowed with the Euclidean $L^2$
product norm. -/
abbrev PhaseSpace (d : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

/-- Constructor pairing spatial position $x \in \mathbb{R}^d$ and velocity $v \in \mathbb{R}^d$
into a phase-space point $(x, v) \in \mathbb{R}^{2d}$. -/
@[expose] def phaseVec {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) : PhaseSpace d :=
  WithLp.toLp 2 (x, v)

/-- Spatial position projection $z = (x, v) \mapsto x$ on `PhaseSpace d`. -/
@[expose] def phasePos {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp z).1

/-- Velocity projection $z = (x, v) \mapsto v$ on `PhaseSpace d`. -/
@[expose] def phaseVel {d : ℕ} (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.ofLp z).2

theorem phaseVec_def {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseVec x v = WithLp.toLp 2 (x, v) := rfl

theorem phasePos_def {d : ℕ} (z : PhaseSpace d) :
    phasePos z = (WithLp.ofLp z).1 := rfl

theorem phaseVel_def {d : ℕ} (z : PhaseSpace d) :
    phaseVel z = (WithLp.ofLp z).2 := rfl

@[simp, grind =] theorem phasePos_phaseVec {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phasePos (phaseVec x v) = x := rfl

@[simp, grind =] theorem phaseVel_phaseVec {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseVel (phaseVec x v) = v := rfl

@[simp, grind =] theorem phaseVec_phasePos_phaseVel {d : ℕ} (z : PhaseSpace d) :
    phaseVec (phasePos z) (phaseVel z) = z := rfl

@[scoped ext] theorem phaseSpace_ext {d : ℕ} {z w : PhaseSpace d}
    (hx : phasePos z = phasePos w) (hv : phaseVel z = phaseVel w) : z = w := by
  rw [← phaseVec_phasePos_phaseVel z, ← phaseVec_phasePos_phaseVel w, hx, hv]

@[simp, grind =] theorem phasePos_zero {d : ℕ} :
    phasePos (0 : PhaseSpace d) = 0 := rfl

@[simp, grind =] theorem phaseVel_zero {d : ℕ} :
    phaseVel (0 : PhaseSpace d) = 0 := rfl

@[simp, grind =] theorem phaseVec_zero_zero {d : ℕ} :
    phaseVec (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := rfl

@[simp, grind =] theorem phasePos_add {d : ℕ} (z w : PhaseSpace d) :
    phasePos (z + w) = phasePos z + phasePos w := rfl

@[simp, grind =] theorem phaseVel_add {d : ℕ} (z w : PhaseSpace d) :
    phaseVel (z + w) = phaseVel z + phaseVel w := rfl

@[simp, grind =] theorem phasePos_sub {d : ℕ} (z w : PhaseSpace d) :
    phasePos (z - w) = phasePos z - phasePos w := rfl

@[simp, grind =] theorem phaseVel_sub {d : ℕ} (z w : PhaseSpace d) :
    phaseVel (z - w) = phaseVel z - phaseVel w := rfl

@[simp, grind =] theorem phasePos_neg {d : ℕ} (z : PhaseSpace d) :
    phasePos (-z) = -phasePos z := rfl

@[simp, grind =] theorem phaseVel_neg {d : ℕ} (z : PhaseSpace d) :
    phaseVel (-z) = -phaseVel z := rfl

@[simp, grind =] theorem phasePos_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    phasePos (c • z) = c • phasePos z := rfl

@[simp, grind =] theorem phaseVel_smul {d : ℕ} (c : ℝ) (z : PhaseSpace d) :
    phaseVel (c • z) = c • phaseVel z := rfl

@[simp, grind =] theorem phaseVec_add {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    phaseVec (x₁ + x₂) (v₁ + v₂) = phaseVec x₁ v₁ + phaseVec x₂ v₂ := rfl

@[simp, grind =] theorem phaseVec_sub {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    phaseVec (x₁ - x₂) (v₁ - v₂) = phaseVec x₁ v₁ - phaseVec x₂ v₂ := rfl

@[simp, grind =] theorem phaseVec_neg {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    phaseVec (-x) (-v) = -phaseVec x v := rfl

@[simp, grind =] theorem phaseVec_smul {d : ℕ} (c : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    phaseVec (c • x) (c • v) = c • phaseVec x v := rfl

@[simp, grind =] theorem phaseVec_eq_zero {d : ℕ} {x v : EuclideanSpace ℝ (Fin d)} :
    phaseVec x v = 0 ↔ x = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hv⟩ ↦ by simp [hx, hv]⟩
  · simpa using congrArg phasePos h
  · simpa using congrArg phaseVel h

/-- Continuous linear equivalence between `PhaseSpace d` and the Cartesian product
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
@[expose] def phaseEquiv (d : ℕ) :
    PhaseSpace d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))

@[simp, grind =] theorem phaseEquiv_apply {d : ℕ} (z : PhaseSpace d) :
    phaseEquiv d z = (phasePos z, phaseVel z) := rfl

@[simp, grind =] theorem phaseEquiv_symm_apply {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (phaseEquiv d).symm p = phaseVec p.1 p.2 := rfl

/-- Spatial position projection as a continuous linear map. -/
@[expose] def phasePosCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (phaseEquiv d).toContinuousLinearMap

/-- Velocity projection as a continuous linear map. -/
@[expose] def phaseVelCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))).comp
    (phaseEquiv d).toContinuousLinearMap

/-- Spatial embedding $x \mapsto (x, 0)$ as a linear isometry into `PhaseSpace d`. -/
@[expose] def phaseInlLI (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] PhaseSpace d where
  toFun x := phaseVec x 0
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  norm_map' x := by
    change ‖phaseVec x 0‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2 (phaseVec x 0)]
    simp [phaseVec_def]

/-- Velocity embedding $v \mapsto (0, v)$ as a linear isometry into `PhaseSpace d`. -/
@[expose] def phaseInrLI (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] PhaseSpace d where
  toFun v := phaseVec 0 v
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp
  norm_map' v := by
    change ‖phaseVec 0 v‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2 (phaseVec 0 v)]
    simp [phaseVec_def]

/-- Continuous linear map `(x, v) ↦ phaseVec x v` from the Cartesian product. -/
@[expose] def phaseVecCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  (phaseEquiv d).symm.toContinuousLinearMap

@[simp, grind =] theorem phasePosCLM_apply {d : ℕ} (z : PhaseSpace d) :
    phasePosCLM d z = phasePos z := rfl

@[simp, grind =] theorem phaseVelCLM_apply {d : ℕ} (z : PhaseSpace d) :
    phaseVelCLM d z = phaseVel z := rfl

@[simp, grind =] theorem phaseInlLI_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    phaseInlLI d x = phaseVec x 0 := rfl

@[simp, grind =] theorem phaseInrLI_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    phaseInrLI d v = phaseVec 0 v := rfl

@[simp, grind =] theorem phaseVecCLM_apply {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseVecCLM d p = phaseVec p.1 p.2 := rfl

@[fun_prop] theorem continuous_phasePos {d : ℕ} :
    Continuous (phasePos : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  (phasePosCLM d).continuous

@[fun_prop] theorem continuous_phaseVel {d : ℕ} :
    Continuous (phaseVel : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  (phaseVelCLM d).continuous

@[fun_prop] theorem measurable_phasePos {d : ℕ} :
    Measurable (phasePos : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  continuous_phasePos.measurable

@[fun_prop] theorem measurable_phaseVel {d : ℕ} :
    Measurable (phaseVel : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  continuous_phaseVel.measurable

@[fun_prop] theorem contDiff_phasePos {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (phasePos : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  (phasePosCLM d).contDiff

@[fun_prop] theorem contDiff_phaseVel {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (phaseVel : PhaseSpace d → EuclideanSpace ℝ (Fin d)) :=
  (phaseVelCLM d).contDiff

@[fun_prop] theorem ContDiff.phaseVec {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y ↦ phaseVec (f y) (g y)) :=
  (phaseVecCLM d).contDiff.comp (hf.prodMk hg)

@[fun_prop] theorem Continuous.phaseVec {d : ℕ} {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y ↦ phaseVec (f y) (g y)) :=
  (phaseVecCLM d).continuous.comp (hf.prodMk hg)

@[fun_prop] theorem Measurable.phaseVec {d : ℕ} {X : Type*} [MeasurableSpace X]
    {f g : X → EuclideanSpace ℝ (Fin d)} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun y ↦ phaseVec (f y) (g y)) :=
  (phaseVecCLM d).continuous.measurable.comp (hf.prodMk hg)

/-- Euclidean squared-norm decomposition $\| (x, v) \|^2 = \|x\|^2 + \|v\|^2$. -/
theorem norm_phaseVec_sq {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    ‖phaseVec x v‖ ^ 2 = ‖x‖ ^ 2 + ‖v‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (phaseVec x v)

/-- Squared-norm decomposition
$\|z\|^2 = \|\mathrm{phasePos}(z)\|^2 + \|\mathrm{phaseVel}(z)\|^2$. -/
theorem norm_phaseSpace_sq {d : ℕ} (z : PhaseSpace d) :
    ‖z‖ ^ 2 = ‖phasePos z‖ ^ 2 + ‖phaseVel z‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

/-- Spatial projection does not increase the phase-space norm. -/
theorem norm_phasePos_le {d : ℕ} (z : PhaseSpace d) : ‖phasePos z‖ ≤ ‖z‖ := by
  nlinarith [norm_phaseSpace_sq z, sq_nonneg ‖phaseVel z‖, norm_nonneg (phasePos z), norm_nonneg z]

/-- Velocity projection does not increase the phase-space norm. -/
theorem norm_phaseVel_le {d : ℕ} (z : PhaseSpace d) : ‖phaseVel z‖ ≤ ‖z‖ := by
  nlinarith [norm_phaseSpace_sq z, sq_nonneg ‖phasePos z‖, norm_nonneg (phaseVel z), norm_nonneg z]

/-- Triangle bound $\|z\| \le \|\mathrm{phasePos}(z)\| + \|\mathrm{phaseVel}(z)\|$. -/
theorem norm_le_norm_phasePos_add_norm_phaseVel {d : ℕ} (z : PhaseSpace d) :
    ‖z‖ ≤ ‖phasePos z‖ + ‖phaseVel z‖ := by
  nlinarith [norm_phaseSpace_sq z, norm_nonneg (phasePos z), norm_nonneg (phaseVel z),
    norm_nonneg z]

/-- Operator norm bound for `phasePosCLM`. -/
theorem norm_phasePosCLM_le (d : ℕ) : ‖phasePosCLM d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using norm_phasePos_le z

/-- Operator norm bound for `phaseVelCLM`. -/
theorem norm_phaseVelCLM_le (d : ℕ) : ‖phaseVelCLM d‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simpa using norm_phaseVel_le z

/-- Inner product decomposition $\langle (x_1, v_1), (x_2, v_2) \rangle =
\langle x_1, x_2 \rangle + \langle v_1, v_2 \rangle$ on `PhaseSpace d`. -/
theorem inner_phaseVec {d : ℕ} (x₁ v₁ x₂ v₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪phaseVec x₁ v₁, phaseVec x₂ v₂⟫ = ⟪x₁, x₂⟫ + ⟪v₁, v₂⟫ := rfl

/-- The coordinate equivalence `phaseEquiv d` preserves Lebesgue measure. -/
theorem measurePreserving_phaseEquiv (d : ℕ) :
    MeasurePreserving (phaseEquiv d) (volume : Measure (PhaseSpace d))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
  WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))

/-- The inverse coordinate equivalence `(phaseEquiv d).symm` preserves Lebesgue measure. -/
theorem measurePreserving_phaseEquiv_symm (d : ℕ) :
    MeasurePreserving (phaseEquiv d).symm
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (volume : Measure (PhaseSpace d)) :=
  WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))

/-- Fubini identity for Bochner integrals over `PhaseSpace d`. -/
theorem integral_phaseSpace_eq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PhaseSpace d → E} (hf : Integrable f volume) :
    ∫ z : PhaseSpace d, f z = ∫ x, ∫ v, f (phaseVec x v) := by
  have hmp := measurePreserving_phaseEquiv_symm d
  have hcomp : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (phaseVec p.1 p.2)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (phaseEquiv d).symm.toHomeomorph.measurableEmbedding).2 hf
  calc ∫ z : PhaseSpace d, f z
      = ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f ((phaseEquiv d).symm p) :=
        (hmp.integral_comp (phaseEquiv d).symm.toHomeomorph.measurableEmbedding f).symm
    _ = ∫ x, ∫ v, f (phaseVec x v) := integral_prod _ hcomp

/-- Tonelli identity for lower Lebesgue integrals over `PhaseSpace d`. -/
theorem lintegral_phaseSpace_eq {d : ℕ} {f : PhaseSpace d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : PhaseSpace d, f z = ∫⁻ x, ∫⁻ v, f (phaseVec x v) := by
  have hmp := measurePreserving_phaseEquiv_symm d
  calc ∫⁻ z : PhaseSpace d, f z
      = ∫⁻ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f ((phaseEquiv d).symm p) :=
        (hmp.lintegral_comp_emb (phaseEquiv d).symm.toHomeomorph.measurableEmbedding f).symm
    _ = ∫⁻ x, ∫⁻ v, f (phaseVec x v) :=
        lintegral_prod _ (hf.comp (phaseEquiv d).symm.continuous.measurable).aemeasurable

/-- Mixed space-velocity iterated Fréchet derivative $\nabla_x^{j_x} \nabla_v^{j_v} f(z)$, defined
by taking the $j_x$-th spatial Fréchet derivative followed by the $j_v$-th velocity Fréchet
derivative. -/
@[expose] def mixedSpaceVelFDeriv {d : ℕ} (jx jv : ℕ) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    ContinuousMultilinearMap ℝ (fun _ : Fin jv ↦ EuclideanSpace ℝ (Fin d))
      (ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ EuclideanSpace ℝ (Fin d)) ℝ) :=
  iteratedFDeriv ℝ jv (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z))
    (phaseVel z)

theorem mixedSpaceVelFDeriv_def {d : ℕ} (jx jv : ℕ) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    mixedSpaceVelFDeriv jx jv f z =
      iteratedFDeriv ℝ jv (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z))
        (phaseVel z) := rfl

@[simp, grind =] theorem norm_mixedSpaceVelFDeriv_zero_zero {d : ℕ} (f : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : ‖mixedSpaceVelFDeriv 0 0 f z‖ = |f z| := by
  simp [mixedSpaceVelFDeriv_def, norm_iteratedFDeriv_zero]

@[simp, grind =] theorem norm_mixedSpaceVelFDeriv_one_zero {d : ℕ} (f : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv 1 0 f z‖ =
      ‖fderiv ℝ (fun x ↦ f (phaseVec x (phaseVel z))) (phasePos z)‖ := by
  simp [mixedSpaceVelFDeriv_def, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]

@[simp, grind =] theorem norm_mixedSpaceVelFDeriv_zero_one {d : ℕ} (f : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv 0 1 f z‖ =
      ‖fderiv ℝ (fun v ↦ f (phaseVec (phasePos z) v)) (phaseVel z)‖ := by
  rw [mixedSpaceVelFDeriv_def]
  let hiso := (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
  have hfun : (fun v ↦ iteratedFDeriv ℝ 0 (fun x ↦ f (phaseVec x v)) (phasePos z)) =
      hiso ∘ fun v ↦ f (phaseVec (phasePos z) v) := by
    ext v m; simp [hiso]
  rw [hfun, hiso.norm_iteratedFDeriv_comp_left (fun v ↦ f (phaseVec (phasePos z) v))
    (phaseVel z) 1, norm_iteratedFDeriv_one]

private lemma iteratedFDeriv_slice_eq_comp {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (j : ℕ) {g : PhaseSpace d → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (ι : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] PhaseSpace d) (z : PhaseSpace d) :
    iteratedFDeriv ℝ j (fun u ↦ g (z + ι u)) 0 =
      (iteratedFDeriv ℝ j g z).compContinuousLinearMap fun _ ↦ ι.toContinuousLinearMap := by
  have hshift := ι.toContinuousLinearMap.iteratedFDeriv_comp_right (n := (⊤ : ℕ∞))
    (f := fun w ↦ g (z + w)) (hg.comp (contDiff_const.add contDiff_id)) 0 (i := j)
    (WithTop.coe_le_coe.2 le_top)
  simpa [Function.comp_def, iteratedFDeriv_comp_add_left] using hshift

private lemma iteratedFDeriv_phaseVec_pos {d : ℕ} (jx : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x₀ v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) x₀ =
      (iteratedFDeriv ℝ jx f (phaseVec x₀ v)).compContinuousLinearMap
        fun _ ↦ (phaseInlLI d).toContinuousLinearMap := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ f (phaseVec x₀ v + phaseInlLI d u)
  have hsh : (fun x ↦ f (phaseVec x v)) = fun x ↦ g (x - x₀) := by
    ext x
    change f (phaseVec x v) = f (phaseVec x₀ v + phaseInlLI d (x - x₀))
    congr 1; ext <;> simp
  rw [hsh]
  change iteratedFDeriv ℝ jx (fun x ↦ g (x - x₀)) x₀ = _
  rw [iteratedFDeriv_comp_sub (f := g) jx x₀ x₀, sub_self]
  exact iteratedFDeriv_slice_eq_comp jx hf (phaseInlLI d) (phaseVec x₀ v)

private lemma norm_iteratedFDeriv_iteratedFDeriv {d : ℕ} {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (jv k : ℕ) {g : PhaseSpace d → G} (z : PhaseSpace d) :
    ‖iteratedFDeriv ℝ jv (iteratedFDeriv ℝ k g) z‖ = ‖iteratedFDeriv ℝ (k + jv) g z‖ := by
  induction jv generalizing G k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    let hiso := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ PhaseSpace d) G
    have hfderiv_eq : fderiv ℝ (iteratedFDeriv ℝ k g) = hiso ∘ iteratedFDeriv ℝ (k + 1) g := rfl
    rw [hfderiv_eq]
    exact (hiso.norm_iteratedFDeriv_comp_left (iteratedFDeriv ℝ (k + 1) g) z m).trans
      (by rw [ih (k + 1), show k + 1 + m = k + (m + 1) by omega])

/-- Pointwise bound $\|\nabla_x^{j_x} \nabla_v^{j_v} f(z)\| \le \|\nabla^{j_x + j_v} f(z)\|$
for $C^\infty$ functions (`ContDiff ℝ (⊤ : ℕ∞) f`) on `PhaseSpace d`. -/
theorem norm_mixedSpaceVelFDeriv_le_iteratedFDeriv {d : ℕ} (jx jv : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv f z‖ ≤ ‖iteratedFDeriv ℝ (jx + jv) f z‖ := by
  let Rx : ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ (phaseInlLI d).toContinuousLinearMap
  have hInl_le : ‖(phaseInlLI d).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul]
      exact le_rfl
  have hInr_le : ‖(phaseInrLI d).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map, one_mul]
      exact le_rfl
  have hRx_norm : ‖Rx‖ ≤ 1 := by
    refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le
      (G := ℝ) (fun _ : Fin jx ↦ (phaseInlLI d).toContinuousLinearMap)) ?_
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hInl_le)
  have hcont_iter : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ jx f) :=
    hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)
  let h : EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ :=
    fun u ↦ iteratedFDeriv ℝ jx f (z + phaseInrLI d u)
  have hfun : (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (phasePos z)) =
      Rx ∘ fun v ↦ h (v - phaseVel z) := by
    ext v m
    rw [iteratedFDeriv_phaseVec_pos jx hf (phasePos z) v]
    have hpt : phaseVec (phasePos z) v = z + phaseInrLI d (v - phaseVel z) := by
      ext <;> simp
    simp only [comp_apply, Rx, h, ContinuousMultilinearMap.compContinuousLinearMapL_apply, hpt]
  rw [mixedSpaceVelFDeriv_def, hfun]
  have hcont_v : ContDiff ℝ (⊤ : ℕ∞) (fun v ↦ h (v - phaseVel z)) :=
    hcont_iter.comp (contDiff_const.add ((phaseInrLI d).toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)))
  rw [Rx.iteratedFDeriv_comp_left hcont_v.contDiffAt (WithTop.coe_le_coe.2 le_top),
    iteratedFDeriv_comp_sub (f := h) jv (phaseVel z) (phaseVel z), sub_self,
    iteratedFDeriv_slice_eq_comp jv hcont_iter (phaseInrLI d) z]
  have hcomp_le :
      ‖(iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z).compContinuousLinearMap
          (fun _ ↦ (phaseInrLI d).toContinuousLinearMap)‖ ≤
        ‖iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z‖ := by
    refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hInr_le))
  calc ‖Rx.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z).compContinuousLinearMap
          fun _ ↦ (phaseInrLI d).toContinuousLinearMap)‖
      ≤ ‖Rx‖ * ‖(iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z).compContinuousLinearMap
          fun _ ↦ (phaseInrLI d).toContinuousLinearMap‖ :=
        Rx.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ jv (iteratedFDeriv ℝ jx f) z‖ :=
        mul_le_mul hRx_norm hcomp_le (norm_nonneg _) zero_le_one
    _ = ‖iteratedFDeriv ℝ (jx + jv) f z‖ := by
        rw [one_mul, norm_iteratedFDeriv_iteratedFDeriv jv jx z]

/-- Anisotropic scaling identity for mixed space-velocity Fréchet derivatives: if
$g(x, v) = f(a x, b v)$, then
$\|\nabla_x^{j_x} \nabla_v^{j_v} g(z)\| = |a|^{j_x} |b|^{j_v}
\|\nabla_x^{j_x} \nabla_v^{j_v} f(a x, b v)\|$. -/
theorem norm_mixedSpaceVelFDeriv_comp_scale {d : ℕ} (jx jv : ℕ) {f : PhaseSpace d → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (a b : ℝ) (z : PhaseSpace d) :
    ‖mixedSpaceVelFDeriv jx jv (fun w ↦ f (phaseVec (a • phasePos w) (b • phaseVel w))) z‖ =
      |a| ^ jx * |b| ^ jv *
        ‖mixedSpaceVelFDeriv jx jv f (phaseVec (a • phasePos z) (b • phaseVel z))‖ := by
  let g : PhaseSpace d → ℝ := fun w ↦ f (phaseVec (a • phasePos w) (b • phaseVel w))
  have hx : ∀ v : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ jx (fun x ↦ g (phaseVec x v)) (phasePos z) =
        a ^ jx • iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x (b • v))) (a • phasePos z) := by
    intro v
    have hcont_x : ContDiff ℝ jx (fun x ↦ f (phaseVec x (b • v))) :=
      (hf.comp (ContDiff.phaseVec contDiff_id contDiff_const)).of_le
        (WithTop.coe_le_coe.2 le_top)
    simpa [g] using congrFun (iteratedFDeriv_comp_const_smul a hcont_x) (phasePos z)
  let Rx : ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ PhaseSpace d) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ (phaseInlLI d).toContinuousLinearMap
  let h : EuclideanSpace ℝ (Fin d) →
      ContinuousMultilinearMap ℝ (fun _ : Fin jx ↦ EuclideanSpace ℝ (Fin d)) ℝ :=
    fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ f (phaseVec x v)) (a • phasePos z)
  have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := by
    have hEq : h = fun v ↦ Rx (iteratedFDeriv ℝ jx f (phaseVec (a • phasePos z) v)) := by
      ext v m
      exact congrArg (· m) (iteratedFDeriv_phaseVec_pos jx hf (a • phasePos z) v)
    rw [hEq]
    exact Rx.contDiff.comp ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).comp
      (ContDiff.phaseVec contDiff_const contDiff_id))
  have hfun : (fun v ↦ iteratedFDeriv ℝ jx (fun x ↦ g (phaseVec x v)) (phasePos z)) =
      fun v ↦ a ^ jx • h (b • v) := funext hx
  change ‖mixedSpaceVelFDeriv jx jv g z‖ = _
  rw [mixedSpaceVelFDeriv_def, hfun]
  have hhb : ContDiff ℝ jv (fun v ↦ h (b • v)) :=
    (hh_smooth.comp (contDiff_id.const_smul b)).of_le (WithTop.coe_le_coe.2 le_top)
  rw [iteratedFDeriv_const_smul_apply' hhb.contDiffAt]
  rw [congrFun (iteratedFDeriv_comp_const_smul b
    (hh_smooth.of_le (WithTop.coe_le_coe.2 le_top))) (phaseVel z)]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, mul_assoc]
  rfl

/-! ### Phase-space transformations and cubes -/

/-- Galilean drift shift $\theta_t(x, v) = (x + t v, v)$ on `PhaseSpace d`. -/
@[expose] def galileanShift {d : ℕ} (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  phaseVec (phasePos z + t • phaseVel z) (phaseVel z)

theorem galileanShift_def {d : ℕ} (t : ℝ) (z : PhaseSpace d) :
    galileanShift t z = phaseVec (phasePos z + t • phaseVel z) (phaseVel z) := rfl

@[simp, grind =] theorem phasePos_galileanShift {d : ℕ} (t : ℝ) (z : PhaseSpace d) :
    phasePos (galileanShift t z) = phasePos z + t • phaseVel z := rfl

@[simp, grind =] theorem phaseVel_galileanShift {d : ℕ} (t : ℝ) (z : PhaseSpace d) :
    phaseVel (galileanShift t z) = phaseVel z := rfl

@[simp, grind =] theorem galileanShift_phaseVec {d : ℕ} (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    galileanShift t (phaseVec x v) = phaseVec (x + t • v) v := rfl

@[simp, grind =] theorem galileanShift_zero {d : ℕ} (z : PhaseSpace d) :
    galileanShift 0 z = z := by
  ext <;> simp

@[simp, grind =] theorem galileanShift_zero_right {d : ℕ} (t : ℝ) :
    galileanShift t (0 : PhaseSpace d) = 0 := by
  ext <;> simp

@[simp, grind =] theorem galileanShift_add {d : ℕ} (s t : ℝ) (z : PhaseSpace d) :
    galileanShift s (galileanShift t z) = galileanShift (s + t) z := by
  ext <;> simp [add_smul]; abel

@[simp, grind =] theorem galileanShift_map_add {d : ℕ} (t : ℝ) (z w : PhaseSpace d) :
    galileanShift t (z + w) = galileanShift t z + galileanShift t w := by
  ext <;> simp [smul_add, add_add_add_comm]

@[simp, grind =] theorem galileanShift_map_sub {d : ℕ} (t : ℝ) (z w : PhaseSpace d) :
    galileanShift t (z - w) = galileanShift t z - galileanShift t w := by
  ext <;> simp [smul_sub, sub_add_sub_comm]

@[simp, grind =] theorem galileanShift_map_smul {d : ℕ} (t c : ℝ) (z : PhaseSpace d) :
    galileanShift t (c • z) = c • galileanShift t z := by
  ext <;> simp [smul_add, smul_comm t c]

/-- Galilean shift as a measurable equivalence with inverse `galileanShift (-t)`. -/
@[expose] def galileanShiftMeasurableEquiv {d : ℕ} (t : ℝ) : PhaseSpace d ≃ᵐ PhaseSpace d where
  toFun := galileanShift t
  invFun := galileanShift (-t)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun :=
    Measurable.phaseVec (measurable_phasePos.add (measurable_phaseVel.const_smul t))
      measurable_phaseVel
  measurable_invFun :=
    Measurable.phaseVec (measurable_phasePos.add (measurable_phaseVel.const_smul (-t)))
      measurable_phaseVel

/-- The Galilean drift shift $\theta_t(x, v) = (x + t v, v)$ preserves Lebesgue measure on
`PhaseSpace d`. -/
theorem measurePreserving_galileanShift {d : ℕ} (t : ℝ) :
    MeasurePreserving (galileanShift t) (volume : Measure (PhaseSpace d))
      (volume : Measure (PhaseSpace d)) := by
  have hmeas : Measurable (galileanShift (d := d) t) :=
    (galileanShiftMeasurableEquiv t).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hind : Measurable (s.indicator (1 : PhaseSpace d → ℝ≥0∞)) := measurable_const.indicator hs
  have hae1 : AEMeasurable (Function.uncurry fun x v ↦ s.indicator (1 : PhaseSpace d → ℝ≥0∞)
      (phaseVec (x + t • v) v)) (volume.prod volume) :=
    (hind.comp (Measurable.phaseVec (measurable_fst.add (measurable_snd.const_smul t))
      measurable_snd)).aemeasurable
  have hae2 : AEMeasurable (Function.uncurry fun v x ↦ s.indicator (1 : PhaseSpace d → ℝ≥0∞)
      (phaseVec x v)) (volume.prod volume) :=
    (hind.comp (Measurable.phaseVec measurable_snd measurable_fst)).aemeasurable
  calc (volume : Measure (PhaseSpace d)) (galileanShift t ⁻¹' s)
      = ∫⁻ z, s.indicator 1 (galileanShift t z) := by
        rw [← lintegral_indicator_one (hs.preimage hmeas)]; rfl
    _ = ∫⁻ x, ∫⁻ v, s.indicator 1 (phaseVec (x + t • v) v) :=
        lintegral_phaseSpace_eq (hind.comp hmeas)
    _ = ∫⁻ v, ∫⁻ x, s.indicator 1 (phaseVec (x + t • v) v) :=
        lintegral_lintegral_swap hae1
    _ = ∫⁻ v, ∫⁻ x, s.indicator 1 (phaseVec x v) := by
        congr 1; ext v
        exact lintegral_add_right_eq_self (fun x ↦ s.indicator 1 (phaseVec x v)) (t • v)
    _ = ∫⁻ x, ∫⁻ v, s.indicator 1 (phaseVec x v) :=
        lintegral_lintegral_swap hae2
    _ = ∫⁻ z, s.indicator 1 z := (lintegral_phaseSpace_eq hind).symm
    _ = volume s := lintegral_indicator_one hs

/-- Anisotropic kinetic scaling operator
$\mathbb{T}_t^\alpha(x, v) = (t^{-1/\alpha - 1} x, t^{-1/\alpha} v)$. -/
@[expose] def kineticScale {d : ℕ} (α t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  phaseVec (t ^ (-(1 / α) - 1) • phasePos z) (t ^ (-(1 / α)) • phaseVel z)

theorem kineticScale_def {d : ℕ} (α t : ℝ) (z : PhaseSpace d) :
    kineticScale α t z =
      phaseVec (t ^ (-(1 / α) - 1) • phasePos z) (t ^ (-(1 / α)) • phaseVel z) := rfl

@[simp, grind =] theorem phasePos_kineticScale {d : ℕ} (α t : ℝ) (z : PhaseSpace d) :
    phasePos (kineticScale α t z) = t ^ (-(1 / α) - 1) • phasePos z := rfl

@[simp, grind =] theorem phaseVel_kineticScale {d : ℕ} (α t : ℝ) (z : PhaseSpace d) :
    phaseVel (kineticScale α t z) = t ^ (-(1 / α)) • phaseVel z := rfl

@[simp, grind =] theorem kineticScale_phaseVec {d : ℕ} (α t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    kineticScale α t (phaseVec x v) = phaseVec (t ^ (-(1 / α) - 1) • x) (t ^ (-(1 / α)) • v) := rfl

@[simp, grind =] theorem kineticScale_one {d : ℕ} (α : ℝ) (z : PhaseSpace d) :
    kineticScale α 1 z = z := by
  ext <;> simp

@[simp, grind =] theorem kineticScale_zero_right {d : ℕ} (α t : ℝ) :
    kineticScale α t (0 : PhaseSpace d) = 0 := by
  ext <;> simp

@[simp, grind =] theorem kineticScale_add {d : ℕ} (α t : ℝ) (z w : PhaseSpace d) :
    kineticScale α t (z + w) = kineticScale α t z + kineticScale α t w := by
  ext <;> simp [smul_add]

@[simp, grind =] theorem kineticScale_smul {d : ℕ} (α t c : ℝ) (z : PhaseSpace d) :
    kineticScale α t (c • z) = c • kineticScale α t z := by
  ext <;> simp [smul_comm _ c]

/-- Multiplicative composition law $\mathbb{T}_t^\alpha (\mathbb{T}_s^\alpha z) =
\mathbb{T}_{t s}^\alpha z$ for $t, s > 0$. -/
theorem kineticScale_mul {d : ℕ} (α : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (z : PhaseSpace d) :
    kineticScale α t (kineticScale α s z) = kineticScale α (t * s) z := by
  ext <;> simp [smul_smul, Real.mul_rpow ht.le hs.le]

/-- Transport shear map $\Gamma_t(x, v) = x - t v \in \mathbb{R}^d$. -/
@[expose] def transportShear {d : ℕ} (t : ℝ) (z : PhaseSpace d) : EuclideanSpace ℝ (Fin d) :=
  phasePos z - t • phaseVel z

theorem transportShear_def {d : ℕ} (t : ℝ) (z : PhaseSpace d) :
    transportShear t z = phasePos z - t • phaseVel z := rfl

@[simp, grind =] theorem transportShear_phaseVec {d : ℕ} (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    transportShear t (phaseVec x v) = x - t • v := rfl

@[simp, grind =] theorem transportShear_zero_left {d : ℕ} (z : PhaseSpace d) :
    transportShear 0 z = phasePos z := by
  simp [transportShear_def]

@[simp, grind =] theorem transportShear_one_left {d : ℕ} (z : PhaseSpace d) :
    transportShear 1 z = phasePos z - phaseVel z := by
  simp [transportShear_def]

@[simp, grind =] theorem transportShear_neg_one_left {d : ℕ} (z : PhaseSpace d) :
    transportShear (-1) z = phasePos z + phaseVel z := by
  simp [transportShear_def, sub_eq_add_neg]

@[simp, grind =] theorem transportShear_zero_right {d : ℕ} (t : ℝ) :
    transportShear t (0 : PhaseSpace d) = 0 := by
  simp [transportShear_def]

@[simp, grind =] theorem transportShear_add {d : ℕ} (t : ℝ) (z w : PhaseSpace d) :
    transportShear t (z + w) = transportShear t z + transportShear t w := by
  simp [transportShear_def, smul_add, sub_add_sub_comm]

@[simp, grind =] theorem transportShear_sub {d : ℕ} (t : ℝ) (z w : PhaseSpace d) :
    transportShear t (z - w) = transportShear t z - transportShear t w := by
  simp [transportShear_def, smul_sub, sub_sub_sub_comm]

@[simp, grind =] theorem transportShear_neg {d : ℕ} (t : ℝ) (z : PhaseSpace d) :
    transportShear t (-z) = -transportShear t z := by
  simp [transportShear_def, sub_eq_add_neg, add_comm]

@[simp, grind =] theorem transportShear_smul {d : ℕ} (t c : ℝ) (z : PhaseSpace d) :
    transportShear t (c • z) = c • transportShear t z := by
  simp [transportShear_def, smul_sub, smul_comm t c]

/-- For $s \in [0, 1]$, $\|\Gamma_s z\| \le 2 \|z\|$. -/
theorem norm_transportShear_le {d : ℕ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : PhaseSpace d) :
    ‖transportShear s z‖ ≤ 2 * ‖z‖ := by
  calc ‖phasePos z - s • phaseVel z‖
      ≤ ‖phasePos z‖ + ‖s • phaseVel z‖ := norm_sub_le _ _
    _ = ‖phasePos z‖ + |s| * ‖phaseVel z‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖z‖ + 1 * ‖z‖ := by
        rw [abs_of_nonneg hs.1]
        gcongr
        · exact norm_phasePos_le z
        · exact hs.2
        · exact norm_phaseVel_le z
    _ = 2 * ‖z‖ := by ring

/-- Parallelogram identity $\|\Gamma_1 z\|^2 + \|\Gamma_{-1} z\|^2 = 2 \|z\|^2$. -/
theorem norm_transportShear_one_sq_add_neg_one_sq {d : ℕ} (z : PhaseSpace d) :
    ‖transportShear 1 z‖ ^ 2 + ‖transportShear (-1) z‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
  rw [transportShear_one_left, transportShear_neg_one_left, norm_sub_sq_real, norm_add_sq_real,
    norm_phaseSpace_sq]
  ring

/-- Phase-space cube
$Q_r(z) = \{w \in \mathbb{R}^{2d} : \|x - x'\| \le r \wedge \|v - v'\| \le r\}$. -/
@[expose] def phaseCube {d : ℕ} (r : ℝ) (z : PhaseSpace d) : Set (PhaseSpace d) :=
  {w | ‖phasePos z - phasePos w‖ ≤ r ∧ ‖phaseVel z - phaseVel w‖ ≤ r}

theorem phaseCube_def {d : ℕ} (r : ℝ) (z : PhaseSpace d) :
    phaseCube r z = {w | ‖phasePos z - phasePos w‖ ≤ r ∧ ‖phaseVel z - phaseVel w‖ ≤ r} := rfl

@[simp, grind =] theorem mem_phaseCube {d : ℕ} {r : ℝ} {z w : PhaseSpace d} :
    w ∈ phaseCube r z ↔ ‖phasePos z - phasePos w‖ ≤ r ∧ ‖phaseVel z - phaseVel w‖ ≤ r := Iff.rfl

/-- Every phase-space point lies in its own phase-space cube `phaseCube r z` for `0 ≤ r`. -/
theorem self_mem_phaseCube {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (z : PhaseSpace d) :
    z ∈ phaseCube r z := by simp [hr]

/-- The origin lies in the centered phase-space cube `phaseCube r 0` for `0 ≤ r`. -/
theorem zero_mem_phaseCube {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (0 : PhaseSpace d) ∈ phaseCube r 0 := self_mem_phaseCube hr 0

/-- Translation invariance of phase-space cube membership:
$w \in Q_r(z) \iff z - w \in Q_r(0)$. -/
theorem mem_phaseCube_iff_sub_mem_zero {d : ℕ} (r : ℝ) (z w : PhaseSpace d) :
    w ∈ phaseCube r z ↔ z - w ∈ phaseCube r 0 := by
  simp only [mem_phaseCube, phasePos_zero, zero_sub, norm_neg, phaseVel_zero, phasePos_sub,
    phaseVel_sub]

/-- Symmetry of phase-space cube membership: $w \in Q_r(z) \iff z \in Q_r(w)$. -/
theorem mem_phaseCube_symm {d : ℕ} {r : ℝ} {z w : PhaseSpace d} :
    w ∈ phaseCube r z ↔ z ∈ phaseCube r w := by
  simp only [mem_phaseCube, norm_sub_rev]

/-- Norm bound $\|z\| \le \sqrt{2}\,r$ for points in the centered cube $Q_r(0)$ ($0 \le r$). -/
theorem norm_le_sqrt_two_mul_of_mem_phaseCube_zero {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    {z : PhaseSpace d} (hz : z ∈ phaseCube r 0) : ‖z‖ ≤ Real.sqrt 2 * r := by
  simp only [mem_phaseCube, phasePos_zero, zero_sub, norm_neg, phaseVel_zero] at hz
  have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt 2 * r) ^ 2 := by
    rw [norm_phaseSpace_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hz.1, hz.2, norm_nonneg (phasePos z), norm_nonneg (phaseVel z)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- Every phase-space cube `phaseCube r z` is closed in `PhaseSpace d`. -/
theorem isClosed_phaseCube {d : ℕ} (r : ℝ) (z : PhaseSpace d) :
    IsClosed (phaseCube r z) :=
  (isClosed_le (continuous_const.sub continuous_phasePos).norm continuous_const).inter
    (isClosed_le (continuous_const.sub continuous_phaseVel).norm continuous_const)

/-- Every phase-space cube `phaseCube r z` is compact in `PhaseSpace d`. -/
theorem isCompact_phaseCube {d : ℕ} (r : ℝ) (z : PhaseSpace d) :
    IsCompact (phaseCube r z) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_phaseCube r z) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z‖ + 2 * max r 0, fun w hw ↦ ?_⟩
  have hx : ‖phasePos z - phasePos w‖ ≤ max r 0 := hw.1.trans (le_max_left r 0)
  have hv : ‖phaseVel z - phaseVel w‖ ≤ max r 0 := hw.2.trans (le_max_left r 0)
  calc ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by simpa [sub_eq_add_neg, norm_neg] using norm_sub_le z (z - w)
    _ ≤ ‖z‖ + (‖phasePos (z - w)‖ + ‖phaseVel (z - w)‖) := by
        gcongr; exact norm_le_norm_phasePos_add_norm_phaseVel (z - w)
    _ ≤ ‖z‖ + 2 * max r 0 := by
        simp only [phasePos_sub, phaseVel_sub]; linarith

/-- Every phase-space cube `phaseCube r z` is Borel measurable. -/
theorem measurableSet_phaseCube {d : ℕ} (r : ℝ) (z : PhaseSpace d) :
    MeasurableSet (phaseCube r z) :=
  (isClosed_phaseCube r z).measurableSet

/-! ### Minimal shear norm, asymptotic kernel $\mathcal{N}_\beta$, and Grube comparison -/

/-- Minimal transport-shear norm $\inf_{s \in [0, 1]} \|\Gamma_s z\|$ over $s \in [0, 1]$. -/
@[expose] def minShearNorm {d : ℕ} (z : PhaseSpace d) : ℝ :=
  sInf ((fun s : ℝ ↦ ‖transportShear s z‖) '' Icc 0 1)

theorem minShearNorm_def {d : ℕ} (z : PhaseSpace d) :
    minShearNorm z = sInf ((fun s : ℝ ↦ ‖transportShear s z‖) '' Icc 0 1) := rfl

/-- Shear decay factor
$\mathcal{M}_\beta(z) = (\inf_{s \in [0, 1]} \|\Gamma_s z\| + 1)^{1 - \beta}$. -/
@[expose] def shearFactor {d : ℕ} (β : ℝ) (z : PhaseSpace d) : ℝ :=
  (minShearNorm z + 1) ^ (1 - β)

theorem shearFactor_def {d : ℕ} (β : ℝ) (z : PhaseSpace d) :
    shearFactor β z = (minShearNorm z + 1) ^ (1 - β) := rfl

/-- Asymptotic kinetic heat-kernel profile
$\mathcal{N}_\beta(z) = (1 + \|z\|)^{-(1 + \beta)}
(\inf_{s \in [0, 1]} \|\Gamma_s z\| + 1)^{1 - \beta}$. -/
@[expose] def kineticKernelN {d : ℕ} (β : ℝ) (z : PhaseSpace d) : ℝ :=
  (1 + ‖z‖) ^ (-(1 + β)) * shearFactor β z

theorem kineticKernelN_def {d : ℕ} (β : ℝ) (z : PhaseSpace d) :
    kineticKernelN β z = (1 + ‖z‖) ^ (-(1 + β)) * shearFactor β z := rfl

/-- Lower boundedness by $0$ of $\{\|\Gamma_s z\| : s \in [0, 1]\}$. -/
theorem bddBelow_image_norm_transportShear {d : ℕ} (z : PhaseSpace d) :
    BddBelow ((fun s : ℝ ↦ ‖transportShear s z‖) '' Icc 0 1) :=
  ⟨0, by rintro _ ⟨s, _, rfl⟩; exact norm_nonneg _⟩

/-- Nonemptiness of the shear-norm image $\{\|\Gamma_s z\| : s \in [0, 1]\}$. -/
theorem nonempty_image_norm_transportShear {d : ℕ} (z : PhaseSpace d) :
    ((fun s : ℝ ↦ ‖transportShear s z‖) '' Icc (0 : ℝ) 1).Nonempty :=
  (nonempty_Icc.2 zero_le_one).image _

/-- Compactness of $[0, 1]$ yields an explicit minimizer $s_0 \in [0, 1]$ attaining
`minShearNorm z`. -/
theorem exists_mem_Icc_eq_minShearNorm {d : ℕ} (z : PhaseSpace d) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖transportShear s z‖ = minShearNorm z := by
  have hcont : Continuous (fun s : ℝ ↦ ‖transportShear s z‖) :=
    (continuous_const.sub (continuous_id.smul continuous_const)).norm
  have hK : IsCompact ((fun s : ℝ ↦ ‖transportShear s z‖) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image hcont
  simpa [minShearNorm_def] using hK.sInf_mem (nonempty_image_norm_transportShear z)

/-- Nonnegativity `0 ≤ minShearNorm z` across phase space. -/
theorem minShearNorm_nonneg {d : ℕ} (z : PhaseSpace d) : 0 ≤ minShearNorm z := by
  obtain ⟨s, _, hs⟩ := exists_mem_Icc_eq_minShearNorm z
  rw [← hs]; exact norm_nonneg _

/-- Upper bound `minShearNorm z ≤ ‖transportShear s z‖` for every $s \in [0, 1]$. -/
theorem minShearNorm_le_of_mem_Icc {d : ℕ} (z : PhaseSpace d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    minShearNorm z ≤ ‖transportShear s z‖ :=
  csInf_le (bddBelow_image_norm_transportShear z) ⟨s, hs, rfl⟩

/-- Characterization of lower bounds on `minShearNorm z` via all $s \in [0, 1]$. -/
theorem le_minShearNorm_iff {d : ℕ} {z : PhaseSpace d} {c : ℝ} :
    c ≤ minShearNorm z ↔ ∀ s ∈ Icc (0 : ℝ) 1, c ≤ ‖transportShear s z‖ := by
  rw [minShearNorm_def, le_csInf_iff (bddBelow_image_norm_transportShear z)
    (nonempty_image_norm_transportShear z)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Spatial norm bound `minShearNorm z ≤ ‖phasePos z‖` obtained at $s = 0$. -/
theorem minShearNorm_le_norm_phasePos {d : ℕ} (z : PhaseSpace d) :
    minShearNorm z ≤ ‖phasePos z‖ := by
  simpa using minShearNorm_le_of_mem_Icc z (left_mem_Icc.2 zero_le_one)

/-- Unit-time shear bound `minShearNorm z ≤ ‖phasePos z - phaseVel z‖` obtained at $s = 1$. -/
theorem minShearNorm_le_norm_sub {d : ℕ} (z : PhaseSpace d) :
    minShearNorm z ≤ ‖phasePos z - phaseVel z‖ := by
  simpa using minShearNorm_le_of_mem_Icc z (right_mem_Icc.2 zero_le_one)

/-- Coarse phase-space norm bound `minShearNorm z ≤ 2 * ‖z‖`. -/
theorem minShearNorm_le_two_mul_norm {d : ℕ} (z : PhaseSpace d) :
    minShearNorm z ≤ 2 * ‖z‖ :=
  (minShearNorm_le_norm_phasePos z).trans
    ((norm_phasePos_le z).trans (by linarith [norm_nonneg z]))

/-- The minimal shear norm vanishes at the origin. -/
@[simp, grind =] theorem minShearNorm_zero {d : ℕ} :
    minShearNorm (0 : PhaseSpace d) = 0 :=
  le_antisymm (by simpa using minShearNorm_le_norm_phasePos (0 : PhaseSpace d))
    (minShearNorm_nonneg 0)

/-- Strict positivity `0 < shearFactor β z` across phase space. -/
theorem shearFactor_pos {d : ℕ} (β : ℝ) (z : PhaseSpace d) : 0 < shearFactor β z :=
  Real.rpow_pos_of_pos (by linarith [minShearNorm_nonneg z]) _

/-- Strict positivity `0 < kineticKernelN β z` of the asymptotic profile $\mathcal{N}_\beta$. -/
theorem kineticKernelN_pos {d : ℕ} (β : ℝ) (z : PhaseSpace d) : 0 < kineticKernelN β z :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _) (shearFactor_pos β z)

/-- Normalized direction vector $\bar{u} := \|u\|^{-1} u$, satisfying $\bar{0} = 0$. -/
@[expose] def unitDir {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖u‖⁻¹ • u

theorem unitDir_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    unitDir u = ‖u‖⁻¹ • u := rfl

/-- The normalized direction of the zero vector vanishes. -/
@[simp, grind =] theorem unitDir_zero {d : ℕ} :
    unitDir (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [unitDir_def]

/-- A nonzero vector normalized by `unitDir` has unit norm. -/
theorem norm_unitDir_of_ne_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    ‖unitDir u‖ = 1 := by
  rw [unitDir_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]

/-- Every normalized direction satisfies `‖unitDir u‖ ≤ 1`. -/
theorem norm_unitDir_le_one {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖unitDir u‖ ≤ 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (norm_unitDir_of_ne_zero hu).le

/-- Nonnegativity of $\|x\|^2 - \langle x, \bar{v}\rangle^2$ by Cauchy–Schwarz. -/
theorem sub_inner_unitDir_sq_nonneg {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2 := by
  have hcs : |⟪x, unitDir v⟫| ≤ ‖x‖ * ‖unitDir v‖ := abs_real_inner_le_norm x (unitDir v)
  have hle : |⟪x, unitDir v⟫| ≤ ‖x‖ :=
    hcs.trans (mul_le_of_le_one_right (norm_nonneg x) (norm_unitDir_le_one v))
  nlinarith [sq_abs ⟪x, unitDir v⟫, abs_nonneg ⟪x, unitDir v⟫, norm_nonneg x]

/-- Orthogonal pythagorean identity
$\|x - s v\|^2 = (s \|v\| - \langle x, \bar{v}\rangle)^2 + \|x\|^2 - \langle x, \bar{v}\rangle^2$
for $v \ne 0$. -/
theorem norm_transportShear_sq_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (s : ℝ) :
    ‖x - s • v‖ ^ 2 = (s * ‖v‖ - ⟪x, unitDir v⟫) ^ 2 + (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) := by
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hinner : ⟪x, unitDir v⟫ * ‖v‖ = ⟪x, v⟫ := by
    rw [unitDir_def, real_inner_smul_right]; field_simp [hvn]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  calc ‖x‖ ^ 2 - 2 * (s * ⟪x, v⟫) + s ^ 2 * ‖v‖ ^ 2
      = ‖x‖ ^ 2 - 2 * (s * (⟪x, unitDir v⟫ * ‖v‖)) + s ^ 2 * ‖v‖ ^ 2 := by rw [hinner]
    _ = (s * ‖v‖ - ⟪x, unitDir v⟫) ^ 2 + (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) := by ring

/-- Exact three-branch formula for `minShearNorm z`:
* $\|x\|$ when $\langle x, v\rangle \le 0$;
* $\sqrt{\|x\|^2 - \langle x, \bar{v}\rangle^2}$ when $0 < \langle x, v\rangle \le \|v\|^2$;
* $\|x - v\|$ when $\|v\|^2 < \langle x, v\rangle$. -/
theorem minShearNorm_eq_piecewise {d : ℕ} (z : PhaseSpace d) :
    minShearNorm z =
      if ⟪phasePos z, phaseVel z⟫ ≤ 0 then ‖phasePos z‖
      else if ⟪phasePos z, phaseVel z⟫ ≤ ‖phaseVel z‖ ^ 2 then
        Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2)
      else ‖phasePos z - phaseVel z‖ := by
  set x := phasePos z
  set v := phaseVel z
  split_ifs with h1 h2
  · refine le_antisymm (minShearNorm_le_norm_phasePos z) (le_minShearNorm_iff.2 fun s hs ↦ ?_)
    have hsq : ‖x‖ ^ 2 ≤ ‖x - s • v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right]
      have hs0 : 0 ≤ s := hs.1
      nlinarith [sq_nonneg ‖s • v‖, mul_nonpos_of_nonneg_of_nonpos hs0 h1]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  · push Not at h1
    have hv : v ≠ 0 := by
      intro hv0
      have h0 : ⟪x, v⟫ = 0 := by rw [hv0, inner_zero_right]
      linarith
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    let s₀ : ℝ := ⟪x, v⟫ / ‖v‖ ^ 2
    have hs₀_mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg h1.le (sq_nonneg _), (div_le_one (sq_pos_of_pos hvn)).2 h2⟩
    have hs₀_val : s₀ * ‖v‖ = ⟪x, unitDir v⟫ := by
      rw [unitDir_def, real_inner_smul_right]
      dsimp [s₀]; field_simp [hvn.ne']
    refine le_antisymm ?_ (le_minShearNorm_iff.2 fun s _ ↦ ?_)
    · calc minShearNorm z ≤ ‖transportShear s₀ z‖ := minShearNorm_le_of_mem_Icc z hs₀_mem
        _ = Real.sqrt (‖x - s₀ • v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) := by
            rw [norm_transportShear_sq_eq x hv s₀, hs₀_val, sub_self, zero_pow two_ne_zero,
              zero_add]
    · rw [← Real.sqrt_sq (norm_nonneg (transportShear s z))]
      exact Real.sqrt_le_sqrt (by
        rw [transportShear_def, norm_transportShear_sq_eq x hv s]
        linarith [sq_nonneg (s * ‖v‖ - ⟪x, unitDir v⟫)])
  · push Not at h1 h2
    refine le_antisymm (minShearNorm_le_norm_sub z) (le_minShearNorm_iff.2 fun s hs ↦ ?_)
    have hsq : ‖x - v‖ ^ 2 ≤ ‖x - s • v‖ ^ 2 := by
      rw [norm_sub_sq_real x v, norm_sub_sq_real x (s • v), real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hs0 : 0 ≤ s := hs.1
      have hs1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have hdiff : 0 ≤ ⟪x, v⟫ - ‖v‖ ^ 2 := by linarith
      nlinarith [mul_nonneg hs1 hdiff, sq_nonneg (1 - s), sq_nonneg ‖v‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

/-- Explicit three-region representation of $\mathcal{N}_\beta(z)$ across phase space. -/
theorem kineticKernelN_eq_piecewise {d : ℕ} (β : ℝ) (z : PhaseSpace d) :
    kineticKernelN β z =
      (1 + ‖z‖) ^ (-(1 + β)) *
        if ⟪phasePos z, phaseVel z⟫ ≤ 0 then (1 + ‖phasePos z‖) ^ (1 - β)
        else if ⟪phasePos z, phaseVel z⟫ ≤ ‖phaseVel z‖ ^ 2 then
          (1 + Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2)) ^ (1 - β)
        else (1 + ‖phasePos z - phaseVel z‖) ^ (1 - β) := by
  rw [kineticKernelN_def, shearFactor_def, minShearNorm_eq_piecewise]
  split_ifs <;> simp [add_comm]

private lemma euclidean_dim_one_norm (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma euclidean_dim_one_inner (u w : EuclideanSpace ℝ (Fin 1)) : ⟪u, w⟫ = u 0 * w 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- One-dimensional phase-plane specialization of $\mathcal{N}_\beta(z)$ ($d = 1$), where the
orthogonal projection residual vanishes identically on $0 < x_0 v_0 \le v_0^2$. -/
theorem kineticKernelN_dim_one_eq_piecewise (β : ℝ) (z : PhaseSpace 1) :
    kineticKernelN β z =
      if phasePos z 0 * phaseVel z 0 ≤ 0 then
        (1 + ‖z‖) ^ (-(1 + β)) * (1 + |phasePos z 0|) ^ (1 - β)
      else if phasePos z 0 * phaseVel z 0 ≤ (phaseVel z 0) ^ 2 then
        (1 + ‖z‖) ^ (-(1 + β))
      else
        (1 + ‖z‖) ^ (-(1 + β)) * (1 + |phasePos z 0 - phaseVel z 0|) ^ (1 - β) := by
  rw [kineticKernelN_eq_piecewise, euclidean_dim_one_inner]
  have hv_sq : ‖phaseVel z‖ ^ 2 = (phaseVel z 0) ^ 2 := by
    rw [euclidean_dim_one_norm, sq_abs]
  rw [hv_sq]
  split_ifs with h1 h2
  · rw [euclidean_dim_one_norm]
  · push Not at h1
    have hv0 : phaseVel z 0 ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
    have horth : ‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2 = 0 := by
      rw [euclidean_dim_one_norm, unitDir_def, real_inner_smul_right,
        euclidean_dim_one_inner, euclidean_dim_one_norm, sq_abs]
      calc (phasePos z 0) ^ 2 - (|phaseVel z 0|⁻¹ * (phasePos z 0 * phaseVel z 0)) ^ 2
          = (phasePos z 0) ^ 2 -
              (|phaseVel z 0| ^ 2)⁻¹ * ((phasePos z 0) ^ 2 * (phaseVel z 0) ^ 2) := by ring
        _ = 0 := by rw [sq_abs]; field_simp [pow_ne_zero 2 hv0]; ring
    rw [horth]; simp
  · rw [euclidean_dim_one_norm, PiLp.sub_apply]

/-- Cosine $\omega_z = \langle \bar{x}, \bar{v} \rangle$ of the angle between position and velocity
on `PhaseSpace d` (with $\omega_z = 0$ whenever $x = 0$ or $v = 0$). -/
@[expose] def phaseCosAngle {d : ℕ} (z : PhaseSpace d) : ℝ :=
  ⟪unitDir (phasePos z), unitDir (phaseVel z)⟫

theorem phaseCosAngle_def {d : ℕ} (z : PhaseSpace d) :
    phaseCosAngle z = ⟪unitDir (phasePos z), unitDir (phaseVel z)⟫ := rfl

/-- Cauchy–Schwarz bound $|\omega_z| \le 1$ on the phase-space angle cosine. -/
theorem abs_phaseCosAngle_le_one {d : ℕ} (z : PhaseSpace d) : |phaseCosAngle z| ≤ 1 := by
  calc |⟪unitDir (phasePos z), unitDir (phaseVel z)⟫|
      ≤ ‖unitDir (phasePos z)‖ * ‖unitDir (phaseVel z)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (norm_unitDir_le_one _) (norm_unitDir_le_one _)
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Nonnegativity $0 \le 1 - \omega_z^2$ of the squared sine factor. -/
theorem one_sub_phaseCosAngle_sq_nonneg {d : ℕ} (z : PhaseSpace d) :
    0 ≤ 1 - phaseCosAngle z ^ 2 := by
  have h := abs_phaseCosAngle_le_one z
  nlinarith [sq_abs (phaseCosAngle z), abs_nonneg (phaseCosAngle z)]

private lemma norm_mul_phaseCosAngle {d : ℕ} (z : PhaseSpace d) :
    ‖phasePos z‖ * phaseCosAngle z = ⟪phasePos z, unitDir (phaseVel z)⟫ := by
  by_cases hx : phasePos z = 0
  · simp [phaseCosAngle_def, hx]
  · have hxn : ‖phasePos z‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [phaseCosAngle_def, unitDir_def (phasePos z), real_inner_smul_left,
      mul_inv_cancel_left₀ hxn]

private lemma norm_phasePos_mul_sqrt_sin_sq {d : ℕ} (z : PhaseSpace d) :
    ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2) =
      Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2) := by
  calc ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2)
      = Real.sqrt (‖phasePos z‖ ^ 2) * Real.sqrt (1 - phaseCosAngle z ^ 2) := by
        rw [Real.sqrt_sq (norm_nonneg _)]
    _ = Real.sqrt (‖phasePos z‖ ^ 2 * (1 - phaseCosAngle z ^ 2)) :=
        Eq.symm (Real.sqrt_mul (sq_nonneg ‖phasePos z‖) (1 - phaseCosAngle z ^ 2))
    _ = Real.sqrt (‖phasePos z‖ ^ 2 - (‖phasePos z‖ * phaseCosAngle z) ^ 2) := by ring_nf
    _ = Real.sqrt (‖phasePos z‖ ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2) := by
        rw [norm_mul_phaseCosAngle]

private lemma grube_base_two_sided {d : ℕ} (z : PhaseSpace d) :
    let G := 1 + ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2) +
      max 0 (|2 * ‖phasePos z‖ * phaseCosAngle z - ‖phaseVel z‖| - ‖phaseVel z‖)
    (minShearNorm z + 1) / 2 ≤ G ∧ G ≤ 3 * (minShearNorm z + 1) := by
  intro G
  set x := phasePos z
  set v := phaseVel z
  set ω := phaseCosAngle z
  have hsqrt_le1 : Real.sqrt (1 - ω ^ 2) ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg ω))
  have hxω : ‖x‖ * ω = ⟪x, unitDir v⟫ := norm_mul_phaseCosAngle z
  have hinner_eq : ‖x‖ * ‖v‖ * ω = ⟪x, v⟫ := by
    by_cases hv : v = 0
    · simp [ω, phaseCosAngle_def, hv]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      calc ‖x‖ * ‖v‖ * ω = (‖x‖ * ω) * ‖v‖ := by ring
        _ = ⟪x, unitDir v⟫ * ‖v‖ := by rw [hxω]
        _ = ⟪x, v⟫ := by rw [unitDir_def, real_inner_smul_right]; field_simp [hvn]
  rw [minShearNorm_eq_piecewise]
  split_ifs with h1 h2
  · have hω_le : ω ≤ 0 := by
      by_cases hxv : ‖x‖ * ‖v‖ = 0
      · rcases mul_eq_zero.1 hxv with hx0 | hv0
        · have hx' : phasePos z = 0 := norm_eq_zero.1 hx0
          simp [ω, phaseCosAngle_def, hx']
        · have hv' : phaseVel z = 0 := norm_eq_zero.1 hv0
          simp [ω, phaseCosAngle_def, hv']
      · have hpos : 0 < ‖x‖ * ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm hxv)
        nlinarith [hinner_eq]
    have hmax_eq : max 0 (|2 * ‖x‖ * ω - ‖v‖| - ‖v‖) = -2 * ‖x‖ * ω := by
      have hneg : 2 * ‖x‖ * ω - ‖v‖ ≤ 0 := by nlinarith [norm_nonneg x, norm_nonneg v]
      rw [abs_of_nonpos hneg]
      have hnonneg : 0 ≤ -(2 * ‖x‖ * ω - ‖v‖) - ‖v‖ := by nlinarith [norm_nonneg x]
      rw [max_eq_right hnonneg]; ring
    have hG : G = 1 + ‖x‖ * Real.sqrt (1 - ω ^ 2) + (-2 * ‖x‖ * ω) := by
      dsimp [G]; rw [hmax_eq]
    rw [hG]
    refine ⟨?_, ?_⟩
    · have htrig : (1 : ℝ) ≤ Real.sqrt (1 - ω ^ 2) - 2 * ω := by
        have h_abs : |ω| ≤ 1 := abs_phaseCosAngle_le_one z
        have hω1 : -1 ≤ ω := (abs_le.1 h_abs).1
        by_cases hhalf : ω ≤ -(1 / 2 : ℝ)
        · linarith [Real.sqrt_nonneg (1 - ω ^ 2)]
        · push Not at hhalf
          have hsub : 0 ≤ 1 + 2 * ω := by linarith
          have hsq : 1 + 2 * ω ≤ Real.sqrt (1 - ω ^ 2) := by
            rw [← Real.sqrt_sq hsub]
            exact Real.sqrt_le_sqrt (by nlinarith)
          linarith
      nlinarith [norm_nonneg x]
    · have h_abs : |ω| ≤ 1 := abs_phaseCosAngle_le_one z
      have hω1 : -1 ≤ ω := (abs_le.1 h_abs).1
      nlinarith [norm_nonneg x, mul_le_of_le_one_right (norm_nonneg x) hsqrt_le1]
  · push Not at h1
    have hv : v ≠ 0 := by
      intro hv0
      have h0 : ⟪phasePos z, phaseVel z⟫ = 0 := by change ⟪x, v⟫ = 0; rw [hv0, inner_zero_right]
      linarith
    have hxω_pos : 0 < ‖x‖ * ω := by nlinarith [hinner_eq, norm_nonneg v]
    have hxω_le : ‖x‖ * ω ≤ ‖v‖ := by nlinarith [hinner_eq, norm_pos_iff.2 hv]
    have hmax_zero : max 0 (|2 * ‖x‖ * ω - ‖v‖| - ‖v‖) = 0 := by
      refine max_eq_left ?_
      have habs : |2 * ‖x‖ * ω - ‖v‖| ≤ ‖v‖ := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hG : G = 1 + Real.sqrt (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) := by
      dsimp [G]; rw [hmax_zero, add_zero, norm_phasePos_mul_sqrt_sin_sq z]
    rw [hG]
    have hsq0 : 0 ≤ Real.sqrt (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) := Real.sqrt_nonneg _
    exact ⟨by linarith, by linarith⟩
  · push Not at h1 h2
    have hv : v ≠ 0 := by
      intro hv0
      have h0 : ⟪phasePos z, phaseVel z⟫ = 0 := by change ⟪x, v⟫ = 0; rw [hv0, inner_zero_right]
      have hvn0 : ‖phaseVel z‖ = 0 := by change ‖v‖ = 0; simp [hv0]
      linarith [sq_nonneg ‖phaseVel z‖]
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hxω_gt : ‖v‖ < ‖x‖ * ω := by nlinarith [hinner_eq]
    have hmax_eq : max 0 (|2 * ‖x‖ * ω - ‖v‖| - ‖v‖) = 2 * (‖x‖ * ω - ‖v‖) := by
      have hpos : 0 ≤ 2 * ‖x‖ * ω - ‖v‖ := by linarith
      rw [abs_of_nonneg hpos, max_eq_right (by linarith)]; ring
    have hpyth : ‖x - v‖ ^ 2 =
        (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2) + (‖x‖ * ω - ‖v‖) ^ 2 := by
      have h := norm_transportShear_sq_eq x hv 1
      rw [one_smul, one_mul] at h
      have hsq1 : (‖v‖ - ‖x‖ * ω) ^ 2 = (‖x‖ * ω - ‖v‖) ^ 2 := by ring
      have hsq2 : (‖v‖ - ⟪x, unitDir v⟫) ^ 2 = (‖x‖ * ω - ‖v‖) ^ 2 := by
        rw [← hxω]; exact hsq1
      linarith
    set A := Real.sqrt (‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2)
    set B := ‖x‖ * ω - ‖v‖
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hB0 : 0 ≤ B := by linarith
    have hA_sq : A ^ 2 = ‖x‖ ^ 2 - ⟪x, unitDir v⟫ ^ 2 :=
      Real.sq_sqrt (sub_inner_unitDir_sq_nonneg x v)
    have hxv_sq : ‖x - v‖ ^ 2 = A ^ 2 + B ^ 2 := by rw [hpyth, hA_sq]
    have hG : G = 1 + A + 2 * B := by
      dsimp [G]; rw [hmax_eq, norm_phasePos_mul_sqrt_sin_sq z]
    rw [hG]
    have hAB_ge : ‖x - v‖ ≤ A + B := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [hxv_sq]; nlinarith
    have hA_le : A ≤ ‖x - v‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [hxv_sq]; nlinarith
    have hB_le : B ≤ ‖x - v‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [hxv_sq]; nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Two-sided asymptotic equivalence between $\mathcal{N}_\beta(z)$ and the angle-shear
comparison profile for every $\beta > 1$ in arbitrary dimension $d$. -/
theorem kineticKernelN_asymp_grube {d : ℕ} {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : PhaseSpace d,
      C⁻¹ * ((1 + ‖z‖) ^ (-(1 + β)) *
        (1 + ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2) +
          max 0 (|2 * ‖phasePos z‖ * phaseCosAngle z - ‖phaseVel z‖| - ‖phaseVel z‖)) ^ (1 - β)) ≤
        kineticKernelN β z ∧
      kineticKernelN β z ≤
        C * ((1 + ‖z‖) ^ (-(1 + β)) *
          (1 + ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2) +
            max 0 (|2 * ‖phasePos z‖ * phaseCosAngle z - ‖phaseVel z‖| -
              ‖phaseVel z‖)) ^ (1 - β)) := by
  refine ⟨3 ^ (β - 1), Real.one_le_rpow (by norm_num) (by linarith), fun z ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := grube_base_two_sided z
  set M := minShearNorm z + 1
  set G := 1 + ‖phasePos z‖ * Real.sqrt (1 - phaseCosAngle z ^ 2) +
    max 0 (|2 * ‖phasePos z‖ * phaseCosAngle z - ‖phaseVel z‖| - ‖phaseVel z‖)
  have hM_pos : 0 < M := by linarith [minShearNorm_nonneg z]
  have hG_pos : 0 < G := by linarith
  have hw_pos : 0 < (1 + ‖z‖) ^ (-(1 + β)) := Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _
  have hβ0 : 0 ≤ β - 1 := by linarith
  have h1 : (3 ^ (β - 1))⁻¹ * G ^ (1 - β) ≤ M ^ (1 - β) := by
    have hle : M ^ (β - 1) ≤ (3 * G) ^ (β - 1) :=
      Real.rpow_le_rpow hM_pos.le (by linarith) hβ0
    rw [Real.mul_rpow (by norm_num) hG_pos.le] at hle
    rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg hG_pos.le, Real.rpow_neg hM_pos.le,
      ← mul_inv, inv_le_inv₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos hG_pos _)) (Real.rpow_pos_of_pos hM_pos _)]
    exact hle
  have h2 : M ^ (1 - β) ≤ 3 ^ (β - 1) * G ^ (1 - β) := by
    have hle : G ^ (β - 1) ≤ (3 * M) ^ (β - 1) :=
      Real.rpow_le_rpow hG_pos.le hhigh hβ0
    rw [Real.mul_rpow (by norm_num) hM_pos.le] at hle
    rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg hM_pos.le, Real.rpow_neg hG_pos.le]
    have hMpow : 0 < M ^ (β - 1) := Real.rpow_pos_of_pos hM_pos _
    have hGpow : 0 < G ^ (β - 1) := Real.rpow_pos_of_pos hG_pos _
    rw [← div_eq_mul_inv, le_div_iff₀ hGpow, inv_mul_eq_div, div_le_iff₀ hMpow]
    linarith
  rw [kineticKernelN_def, shearFactor_def]
  exact ⟨by nlinarith, by nlinarith⟩

/-- One-dimensional two-sided equivalence between $\mathcal{N}_{1 + \alpha}(x_0, v_0)$ and Grube's
fractional Kolmogorov kernel bound
$(1 + |x_0| + |v_0|)^{-(2 + \alpha)} (1 + (|2 x_0 - v_0| - |v_0|)_+)^{-\alpha}$ for $\alpha > 0$. -/
theorem kineticKernelN_dim_one_asymp_grube {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : PhaseSpace 1,
      C⁻¹ * ((1 + |phasePos z 0| + |phaseVel z 0|) ^ (-(2 + α)) *
        (1 + max 0 (|2 * phasePos z 0 - phaseVel z 0| - |phaseVel z 0|)) ^ (-α)) ≤
        kineticKernelN (1 + α) z ∧
      kineticKernelN (1 + α) z ≤
        C * ((1 + |phasePos z 0| + |phaseVel z 0|) ^ (-(2 + α)) *
          (1 + max 0 (|2 * phasePos z 0 - phaseVel z 0| - |phaseVel z 0|)) ^ (-α)) := by
  refine ⟨2 ^ (2 + 2 * α), Real.one_le_rpow (by norm_num) (by linarith), fun z ↦ ?_⟩
  set x₀ := phasePos z 0
  set v₀ := phaseVel z 0
  have hx_norm : ‖phasePos z‖ = |x₀| := euclidean_dim_one_norm (phasePos z)
  have hv_norm : ‖phaseVel z‖ = |v₀| := euclidean_dim_one_norm (phaseVel z)
  set A := 1 + ‖z‖
  set B := 1 + |x₀| + |v₀|
  have hA_pos : 0 < A := by linarith [norm_nonneg z]
  have hB_pos : 0 < B := by positivity
  have hAB1 : A ≤ B := by
    have := norm_le_norm_phasePos_add_norm_phaseVel z
    rw [hx_norm, hv_norm] at this
    dsimp [A, B]; linarith
  have hAB2 : B ≤ 2 * A := by
    have hx_le : |x₀| ≤ ‖z‖ := hx_norm ▸ norm_phasePos_le z
    have hv_le : |v₀| ≤ ‖z‖ := hv_norm ▸ norm_phaseVel_le z
    dsimp [A, B]; linarith
  set H := 1 + max 0 (|2 * x₀ - v₀| - |v₀|)
  set M := minShearNorm z + 1
  have hM_pos : 0 < M := by linarith [minShearNorm_nonneg z]
  have hH_pos : 0 < H := by positivity
  have hHM : M ≤ 2 * H ∧ H ≤ 2 * M := by
    have hM_eq : M = if x₀ * v₀ ≤ 0 then 1 + |x₀|
        else if x₀ * v₀ ≤ v₀ ^ 2 then 1
        else 1 + |x₀ - v₀| := by
      dsimp [M]
      rw [minShearNorm_eq_piecewise, euclidean_dim_one_inner, hx_norm, hv_norm, sq_abs]
      change (if x₀ * v₀ ≤ 0 then |x₀|
        else if x₀ * v₀ ≤ v₀ ^ 2 then Real.sqrt (|x₀| ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2)
        else ‖phasePos z - phaseVel z‖) + 1 = _
      split_ifs with c1 c2
      · ring
      · push Not at c1
        have hv0 : v₀ ≠ 0 := fun h ↦ by rw [h, mul_zero] at c1; exact lt_irrefl 0 c1
        have horth : |x₀| ^ 2 - ⟪phasePos z, unitDir (phaseVel z)⟫ ^ 2 = 0 := by
          rw [unitDir_def, real_inner_smul_right, euclidean_dim_one_inner, hv_norm, sq_abs]
          change x₀ ^ 2 - (|v₀|⁻¹ * (x₀ * v₀)) ^ 2 = 0
          calc x₀ ^ 2 - (|v₀|⁻¹ * (x₀ * v₀)) ^ 2
              = x₀ ^ 2 - (|v₀| ^ 2)⁻¹ * (x₀ ^ 2 * v₀ ^ 2) := by ring
            _ = 0 := by rw [sq_abs]; field_simp [pow_ne_zero 2 hv0]; ring
        rw [horth]; simp
      · have hsub : ‖phasePos z - phaseVel z‖ = |x₀ - v₀| := by
          rw [euclidean_dim_one_norm]; rfl
        rw [hsub]; ring
    rw [hM_eq]
    split_ifs with c1 c2
    · have habs : |2 * x₀ - v₀| = 2 * |x₀| + |v₀| := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity)]
        have hmul : |x₀| * |v₀| = -x₀ * v₀ := by
          rw [← abs_mul, abs_of_nonpos c1]; ring
        calc |2 * x₀ - v₀| ^ 2 = 4 * x₀ ^ 2 - 4 * x₀ * v₀ + v₀ ^ 2 := by rw [sq_abs]; ring
          _ = 4 * |x₀| ^ 2 + 4 * (|x₀| * |v₀|) + |v₀| ^ 2 := by
              rw [sq_abs, sq_abs, hmul]; ring
          _ = (2 * |x₀| + |v₀|) ^ 2 := by ring
      have hH_eq : H = 1 + 2 * |x₀| := by
        dsimp [H]; rw [habs, add_sub_cancel_right, max_eq_right (by positivity)]
      rw [hH_eq]
      exact ⟨by linarith [abs_nonneg x₀], by linarith [abs_nonneg x₀]⟩
    · push Not at c1
      have habs : |2 * x₀ - v₀| ≤ |v₀| := by
        rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
        nlinarith
      have hH_eq : H = 1 := by
        dsimp [H]; rw [max_eq_left (by linarith), add_zero]
      rw [hH_eq]; norm_num
    · push Not at c1 c2
      have habs : |2 * x₀ - v₀| - |v₀| = 2 * |x₀ - v₀| := by
        have hv0 : v₀ ≠ 0 := fun h ↦ by rw [h, mul_zero] at c1; exact lt_irrefl 0 c1
        rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
        · have h1 : 2 * x₀ - v₀ < 0 := by nlinarith
          have h2 : x₀ - v₀ < 0 := by nlinarith
          rw [abs_of_neg h1, abs_of_neg hv_neg, abs_of_neg h2]; ring
        · have h1 : 0 < 2 * x₀ - v₀ := by nlinarith
          have h2 : 0 < x₀ - v₀ := by nlinarith
          rw [abs_of_pos h1, abs_of_pos hv_pos, abs_of_pos h2]; ring
      have hH_eq : H = 1 + 2 * |x₀ - v₀| := by
        dsimp [H]; rw [habs, max_eq_right (by positivity)]
      rw [hH_eq]
      exact ⟨by linarith [abs_nonneg (x₀ - v₀)], by linarith [abs_nonneg (x₀ - v₀)]⟩
  have hrad_low : B ^ (-(2 + α)) ≤ A ^ (-(2 + α)) := by
    rw [Real.rpow_neg hB_pos.le, Real.rpow_neg hA_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hA_pos _)
      (Real.rpow_le_rpow hA_pos.le hAB1 (by linarith))
  have hrad_high : A ^ (-(2 + α)) ≤ 2 ^ (2 + α) * B ^ (-(2 + α)) := by
    have hle : B ^ (2 + α) ≤ (2 * A) ^ (2 + α) :=
      Real.rpow_le_rpow hB_pos.le hAB2 (by linarith)
    rw [Real.mul_rpow (by norm_num) hA_pos.le] at hle
    have hAp : 0 < A ^ (2 + α) := Real.rpow_pos_of_pos hA_pos _
    have hBp : 0 < B ^ (2 + α) := Real.rpow_pos_of_pos hB_pos _
    rw [Real.rpow_neg hA_pos.le, Real.rpow_neg hB_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ hBp, inv_mul_eq_div, div_le_iff₀ hAp]
    exact hle
  have hsh_low : (2 ^ α)⁻¹ * H ^ (-α) ≤ M ^ (-α) := by
    have hle : M ^ α ≤ (2 * H) ^ α := Real.rpow_le_rpow hM_pos.le hHM.1 hα.le
    rw [Real.mul_rpow (by norm_num) hH_pos.le] at hle
    rw [Real.rpow_neg hH_pos.le, Real.rpow_neg hM_pos.le, ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _) hle
  have hsh_high : M ^ (-α) ≤ 2 ^ α * H ^ (-α) := by
    have hle : H ^ α ≤ (2 * M) ^ α := Real.rpow_le_rpow hH_pos.le hHM.2 hα.le
    rw [Real.mul_rpow (by norm_num) hM_pos.le] at hle
    have hMp : 0 < M ^ α := Real.rpow_pos_of_pos hM_pos _
    have hHp : 0 < H ^ α := Real.rpow_pos_of_pos hH_pos _
    rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hH_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ hHp, inv_mul_eq_div, div_le_iff₀ hMp]
    exact hle
  have hN : kineticKernelN (1 + α) z = A ^ (-(2 + α)) * M ^ (-α) := by
    rw [kineticKernelN_def, shearFactor_def, show -(1 + (1 + α)) = -(2 + α) by ring,
      show 1 - (1 + α) = -α by ring]
  rw [hN]
  refine ⟨?_, ?_⟩
  · have hC_inv : ((2 : ℝ) ^ (2 + 2 * α))⁻¹ ≤ (2 ^ α)⁻¹ := by
      refine inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) ?_
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ((2 : ℝ) ^ (2 + 2 * α))⁻¹ * (B ^ (-(2 + α)) * H ^ (-α))
        ≤ (2 ^ α)⁻¹ * (B ^ (-(2 + α)) * H ^ (-α)) :=
          mul_le_mul_of_nonneg_right hC_inv (by positivity)
      _ = B ^ (-(2 + α)) * ((2 ^ α)⁻¹ * H ^ (-α)) := by ring
      _ ≤ A ^ (-(2 + α)) * M ^ (-α) :=
          mul_le_mul hrad_low hsh_low (by positivity) (by positivity)
  · calc A ^ (-(2 + α)) * M ^ (-α)
        ≤ (2 ^ (2 + α) * B ^ (-(2 + α))) * (2 ^ α * H ^ (-α)) :=
          mul_le_mul hrad_high hsh_high (by positivity) (by positivity)
      _ = (2 ^ (2 + α) * 2 ^ α) * (B ^ (-(2 + α)) * H ^ (-α)) := by ring
      _ ≤ 2 ^ (2 + 2 * α) * (B ^ (-(2 + α)) * H ^ (-α)) := by
          gcongr
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### Surface measure on the unit sphere, stable-like kernels, and Lévy measures -/

/-- Surface measure $\sigma(d\theta) = \mathrm{vol}.\mathrm{toSphere}(d\theta)$ on the unit
sphere $\mathbb{S}^{d - 1} \subset \mathbb{R}^d$, normalized so that polar integration reads
$\int_{\mathbb{R}^d} f(w)\,dw =
\int_{\mathbb{S}^{d-1}} \int_{(0, \infty)} r^{d-1} f(r\theta)\,dr\,d\sigma(\theta)$. -/
@[expose] def sphereSurfaceMeasure (d : ℕ) : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

theorem sphereSurfaceMeasure_def (d : ℕ) :
    sphereSurfaceMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := rfl

scoped instance instIsFiniteMeasure_sphereSurfaceMeasure (d : ℕ) :
    IsFiniteMeasure (sphereSurfaceMeasure d) := by
  rw [sphereSurfaceMeasure_def]
  infer_instance

/-- Polar integration identity for Bochner integrals on $\mathbb{R}^d$ ($d \ge 1$):
$\int_{\mathbb{R}^d} f(w)\,dw =
\int_{\mathbb{S}^{d - 1}} \int_{(0, \infty)} r^{d - 1} f(r \theta)\,dr\,\sigma(d\theta)$. -/
theorem integral_eq_integral_sphereSurfaceMeasure {d : ℕ} (hd : 1 ≤ d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Integrable f volume) :
    ∫ w : EuclideanSpace ℝ (Fin d), f w =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f (r • θ.1)) ∂sphereSurfaceMeasure d := by
  have : NeZero d := ⟨by omega⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d :=
    finrank_euclideanSpace_fin
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d)))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
      ((sphereSurfaceMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
    simpa [sphereSurfaceMeasure_def, hdim] using
      Measure.measurePreserving_homeomorphUnitSphereProd
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hzero : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
      univ := by
    rw [ae_eq_univ, compl_compl]
    exact measure_singleton 0
  have hf_sub : Integrable (fun w : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ :
      Set (EuclideanSpace ℝ (Fin d))) ↦ f w.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) := by
    change Integrable (f ∘ Subtype.val)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hf.integrableOn
  have hcomp_prod : Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦
      f (p.2.1 • p.1.1)) ((sphereSurfaceMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
    refine (hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).1 ?_
    refine hf_sub.congr (ae_of_all _ fun x ↦ ?_)
    have hx0 : (x.1 : EuclideanSpace ℝ (Fin d)) ≠ 0 := x.2
    have hxn : ‖(x.1 : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    simp only [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hxn, one_smul]
  calc ∫ w : EuclideanSpace ℝ (Fin d), f w
      = ∫ w in ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))), f w := by
        rw [← setIntegral_univ, setIntegral_congr_set hzero]
    _ = ∫ w : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ : Set (EuclideanSpace ℝ (Fin d))), f w.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) :=
        (integral_subtype_comap (measurableSet_singleton _).compl f).symm
    _ = ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
          ∂((sphereSurfaceMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
        have hcomp_eq : ∫ x : ({(0 : EuclideanSpace ℝ (Fin d))}ᶜ :
              Set (EuclideanSpace ℝ (Fin d))), f (‖x.1‖ • ‖x.1‖⁻¹ • x.1)
              ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).comap Subtype.val) =
            ∫ p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ), f (p.2.1 • p.1.1)
              ∂((sphereSurfaceMeasure d).prod (Measure.volumeIoiPow (d - 1))) := by
          simpa [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe,
            homeomorphUnitSphereProd_apply_fst_coe] using
            hmp.integral_comp (Homeomorph.measurableEmbedding _)
              (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • p.1.1))
        rw [← hcomp_eq]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hx0 : (x.1 : EuclideanSpace ℝ (Fin d)) ≠ 0 := x.2
        have hxn : ‖(x.1 : EuclideanSpace ℝ (Fin d))‖ ≠ 0 := norm_ne_zero_iff.2 hx0
        dsimp
        rw [smul_smul, mul_inv_cancel₀ hxn, one_smul]
    _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∫ r : Ioi (0 : ℝ), f (r.1 • θ.1) ∂(Measure.volumeIoiPow (d - 1))
            ∂sphereSurfaceMeasure d := integral_prod _ hcomp_prod
    _ = ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f (r • θ.1)) ∂sphereSurfaceMeasure d := by
        congr 1; ext θ
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          ((measurable_subtype_coe.pow_const _).real_toNNReal),
          integral_subtype_comap measurableSet_Ioi
            (fun r : ℝ ↦ Real.toNNReal (r ^ (d - 1)) • f (r • θ.1))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]

/-- Vanishing of a Bochner integral against `sphereSurfaceMeasure` for a nonnegative integrand is
equivalent to almost-everywhere vanishing on $\mathbb{S}^{d - 1}$. -/
theorem integral_sphereSurfaceMeasure_eq_zero_iff {d : ℕ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf_int : Integrable f (sphereSurfaceMeasure d)) (hf_nonneg : 0 ≤ᵐ[sphereSurfaceMeasure d] f) :
    ∫ θ, f θ ∂sphereSurfaceMeasure d = 0 ↔ f =ᵐ[sphereSurfaceMeasure d] 0 :=
  integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int

/-- Standing kernel assumption `(1.7)` on $\kappa : \mathbb{R}^d \to (0, \infty)$:
1. Measurability of $\kappa$;
2. Uniform two-sided bounds $0 < \kappa_0 \le \kappa(w) \le \kappa_1$ for all $w \in \mathbb{R}^d$;
3. Spherical balance $\int_{\mathbb{S}^{d - 1}} \theta \kappa(r \theta)\,d\sigma(\theta) = 0$
   for every $r > 0$. -/
structure IsStableLikeKernel {d : ℕ} (κ : EuclideanSpace ℝ (Fin d) → ℝ) : Type where
  /-- Uniform lower ellipticity bound $\kappa_0 > 0$. -/
  κ₀ : ℝ
  /-- Uniform upper bound $\kappa_1 \ge \kappa_0$. -/
  κ₁ : ℝ
  /-- Positivity of the lower bound $\kappa_0 > 0$. -/
  κ₀_pos : 0 < κ₀
  /-- Compatibility $\kappa_0 \le \kappa_1$. -/
  κ₀_le_κ₁ : κ₀ ≤ κ₁
  /-- Borel measurability of $\kappa$. -/
  measurable_κ : Measurable κ
  /-- Pointwise lower bound $\kappa_0 \le \kappa(w)$. -/
  lower : ∀ w, κ₀ ≤ κ w
  /-- Pointwise upper bound $\kappa(w) \le \kappa_1$. -/
  upper : ∀ w, κ w ≤ κ₁
  /-- Spherical balance $\int_{\mathbb{S}^{d-1}} \theta \kappa(r\theta)\,d\sigma(\theta) = 0$. -/
  balance : ∀ r : ℝ, 0 < r →
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, κ (r • θ.1) • θ.1
      ∂sphereSurfaceMeasure d = 0

end Papers.arxiv_2410_18614

