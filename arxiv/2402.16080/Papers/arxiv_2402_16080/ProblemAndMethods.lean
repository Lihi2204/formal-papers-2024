module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Problem Statement, Galerkin FEM, SoftFEM, and Generalized SoftFEM Formulations

Formalization of Sections 2 and 3 of Jipei Chen, Victor M. Calo, and Quanling Deng,
*Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems* (`arXiv:2402.16080v1`),
expressed on the canonical Sobolev spaces `TauCeti.W1p` and `TauCeti.W1p0` (`H¹(Ω)` and
`H¹₀(Ω)`) and Galerkin stiffness/Gram matrices `Matrix.galerkinStiffness` and `Matrix.gramMass`.

## Main declarations

* `Papers.arxiv_2402_16080.ellipticStiffnessForm`,
  `Papers.arxiv_2402_16080.ellipticStiffnessBilin`,
  `Papers.arxiv_2402_16080.ellipticMassForm`,
  `Papers.arxiv_2402_16080.ellipticMassBilin`,
  `Papers.arxiv_2402_16080.IsVariationalEigenpair`,
  `Papers.arxiv_2402_16080.variationalEigenpair_orthogonal`:
  continuous elliptic Dirichlet eigenvalue bilinear forms `a(v, w) = ∫_Ω κ ⟨∇v, ∇w⟩` and
  `b(v, w) = ∫_Ω v w` on `TauCeti.W1p` / `TauCeti.W1p0`, variational eigenpair predicate
  (`\eqref{eq:pde}`–`\eqref{eq:vf}`), and `L²`/energy orthogonality of distinct eigenmodes.
* `Papers.arxiv_2402_16080.exactEigenvalue1D`, `Papers.arxiv_2402_16080.exactEigenfunction1D`,
  `Papers.arxiv_2402_16080.exactEigenfunction1DW1p0`,
  `Papers.arxiv_2402_16080.exactEigenfunction1DW1p0_isVariationalEigenpair`,
  `Papers.arxiv_2402_16080.exactEigenfunction1DW1p0_orthonormal`:
  exact 1D Laplace Dirichlet eigenpairs `(λ_j = j² π², u_j(x) = √2 sin(j π x))` inside
  `TauCeti.W1p0 volume unitIntervalOpens 2`, their `L²`-orthonormality, energy orthogonality,
  and variational eigenpair property.
* `Papers.arxiv_2402_16080.interfaceDiameter`, `Papers.arxiv_2402_16080.interfaceDiffusivity`,
  `Papers.arxiv_2402_16080.normalDerivJump`, `Papers.arxiv_2402_16080.jumpPenaltyForm`,
  `Papers.arxiv_2402_16080.scaledJumpPenaltyForm`,
  `Papers.arxiv_2402_16080.softStiffnessForm`, `Papers.arxiv_2402_16080.gsfemMassForm`:
  interface geometric/diffusivity quantities (`\eqref{eq:def_F_based}`), normal-derivative jump
  bilinear penalty forms `s` and `s_g`, SoftFEM stiffness form `a_s = a - η_K s`, and GSFEM
  mass form `b_{gs} = b + η_M s_g` (`\eqref{eq:softFEMbf}`–`\eqref{eq:bilinearOfGeneSoftFEM}`).
* `Papers.arxiv_2402_16080.IsGenEigenpair`, `Papers.arxiv_2402_16080.softStiffnessMatrix`,
  `Papers.arxiv_2402_16080.gsfemMassMatrix`, `Papers.arxiv_2402_16080.softfembqMassMatrix`,
  `Papers.arxiv_2402_16080.gsfembqMassMatrix`:
  generalized matrix eigenvalue problem (`GMEVP`) operators built on `Matrix.galerkinStiffness`
  and `Matrix.gramMass` (`\eqref{eq:mevp}`–`\eqref{eq:GSFEMBQ}`), variational equivalence,
  parameter specializations, Remark 3.1 row-sum lumping invariance, and Remark 3.3 convex
  combination equivalence.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{sec:problem}` (`\eqref{eq:pde}`, `\eqref{eq:vf}`): `ellipticStiffnessForm`,
    `ellipticMassForm`, `IsVariationalEigenpair`, `variationalEigenpair_orthogonal`,
    `exactEigenvalue1D`, `exactEigenfunction1D`, `exactEigenfunction1DW1p0`,
    `exactEigenfunction1DW1p0_isVariationalEigenpair`, `exactEigenfunction1DW1p0_orthonormal`.
  * `\label{sec:GalerkinFEM}` (`\eqref{eq:vfh}`, `\eqref{eq:mevp}`): `IsGenEigenpair`,
    `ellipticMassBilin_galerkinStiffness_eq_gramMass`, `isGenEigenpair_iff_variational`.
  * `\label{sec:softFEM}` (`\eqref{eq:def_F_based}`–`\eqref{eq:npmevp}`): `interfaceDiameter`,
    `interfaceDiffusivity`, `normalDerivJump`, `jumpPenaltyForm`, `softStiffnessForm`,
    `softStiffnessMatrix`, `softStiffnessForm_zero`, `softStiffnessMatrix_zero`.
  * `\label{sec:geneSoftFEM}` (`\eqref{eq:gsFEM}`, `\eqref{eq:bilinearOfGeneSoftFEM}`,
    `\eqref{eq:GeneSoftFEM}`, Remark 3.1): `scaledJumpPenaltyForm`, `gsfemMassForm`,
    `gsfemMassMatrix`, `gsfemMassForm_zero`, `gsfemMassMatrix_zero`,
    `rowSum_gsfemMassMatrix_eq_of_rowSum_zero`,
    `rowSum_gsfemMassMatrix_eq_of_partition_of_unity`.
  * `\label{sec:softFEMBQ}` (`\eqref{eq:alphaM}`, `\eqref{eq:softFEMBQ}`, `\eqref{eq:GSFEMBQ}`,
    Remark 3.3): `softfembqMassMatrix`, `gsfembqMassMatrix`, `softfembqMassMatrix_one`,
    `gsfembqMassMatrix_zero`, `gsfembqMassMatrix_one`,
    `altCombinationMassMatrix_eq_gsfembqMassMatrix`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions Matrix RealInnerProductSpace

namespace Papers.arxiv_2402_16080

/-! ### 1. Continuous Elliptic Eigenvalue Problem on `H¹₀(Ω)` and 1D Exact Eigenpairs -/

section ContinuousProblem

section SobolevForms

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [OpensMeasurableSpace E]

/-- Stiffness bilinear form `a(v, w) := ∫ x in Ω, κ x * ⟪∇v x, ∇w x⟫_ℝ ∂μ` on `H¹(Ω)` for the
second-order elliptic operator `-∇ · (κ ∇u)` (`\eqref{eq:vf}`). -/
noncomputable def ellipticStiffnessForm
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (v w : TauCeti.W1p mu Omega 2) : ℝ :=
  ∫ x in Omega, κ x * inner ℝ (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient w x) ∂mu

/-- Definitional unfolding of `ellipticStiffnessForm`. -/
theorem ellipticStiffnessForm_def
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticStiffnessForm mu Omega κ v w =
      ∫ x in Omega, κ x * inner ℝ (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient w x) ∂mu := by
  rfl

/-- Symmetry of `ellipticStiffnessForm`. -/
theorem ellipticStiffnessForm_symm
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticStiffnessForm mu Omega κ v w = ellipticStiffnessForm mu Omega κ w v := by
  simp only [ellipticStiffnessForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- For `κ = 1`, `ellipticStiffnessForm` equals the `L²(Ω)` inner product of weak gradients. -/
theorem ellipticStiffnessForm_one
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticStiffnessForm mu Omega (fun _ ↦ 1) v w =
      inner ℝ (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient w) := by
  simp only [ellipticStiffnessForm_def, one_mul, L2.inner_def]

/-- `L²` mass bilinear form `b(v, w) := ∫ x in Ω, v x * w x ∂μ` on `H¹(Ω)` (`\eqref{eq:vf}`). -/
noncomputable def ellipticMassForm
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p mu Omega 2) : ℝ :=
  ∫ x in Omega, TauCeti.W1p.value v x * TauCeti.W1p.value w x ∂mu

/-- Definitional unfolding of `ellipticMassForm`. -/
theorem ellipticMassForm_def
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticMassForm mu Omega v w =
      ∫ x in Omega, TauCeti.W1p.value v x * TauCeti.W1p.value w x ∂mu := by
  rfl

/-- Symmetry of `ellipticMassForm`. -/
theorem ellipticMassForm_symm
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticMassForm mu Omega v w = ellipticMassForm mu Omega w v := by
  simp only [ellipticMassForm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_comm]

/-- Identification of `ellipticMassForm` with the `L²(Ω)` Hilbert space inner product of values. -/
theorem ellipticMassForm_eq_inner
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p mu Omega 2) :
    ellipticMassForm mu Omega v w = inner ℝ (TauCeti.W1p.value v) (TauCeti.W1p.value w) :=
  (TauCeti.W1p.inner_value_eq_setIntegral v w).symm

private lemma integrable_weighted_inner_gradient
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (hκm : AEStronglyMeasurable κ (mu.restrict Omega))
    (hκb : ∃ C : ℝ, ∀ᵐ x ∂(mu.restrict Omega), ‖κ x‖ ≤ C)
    (v w : TauCeti.W1p mu Omega 2) :
    Integrable
      (fun x ↦ κ x * inner ℝ (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient w x))
      (mu.restrict Omega) := by
  have hint_inner : Integrable
      (fun x ↦ inner ℝ (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient w x))
      (mu.restrict Omega) := by
    have hv : MemLp (fun x ↦ ‖TauCeti.W1p.gradient v x‖) 2 (mu.restrict Omega) :=
      (Lp.memLp (TauCeti.W1p.gradient v)).norm
    have hw : MemLp (fun x ↦ ‖TauCeti.W1p.gradient w x‖) 2 (mu.restrict Omega) :=
      (Lp.memLp (TauCeti.W1p.gradient w)).norm
    have hmul : Integrable (fun x ↦ ‖TauCeti.W1p.gradient v x‖ * ‖TauCeti.W1p.gradient w x‖)
        (mu.restrict Omega) :=
      hv.integrable_mul hw
    have haesm : AEStronglyMeasurable
        (fun x ↦ inner ℝ (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient w x))
        (mu.restrict Omega) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient v)).inner
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w))
    exact hmul.mono' haesm (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
  obtain ⟨C, hC⟩ := hκb
  exact hint_inner.bdd_mul hκm hC

private lemma gradient_add_ae {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (u v : TauCeti.W1p mu Omega 2) :
    (⇑(TauCeti.W1p.gradient (u + v)) : E → E) =ᵐ[mu.restrict Omega]
      fun x ↦ TauCeti.W1p.gradient u x + TauCeti.W1p.gradient v x := by
  rw [TauCeti.W1p.gradient_add]
  exact Lp.coeFn_add (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)

private lemma gradient_smul_ae {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    (c : ℝ) (u : TauCeti.W1p mu Omega 2) :
    (⇑(TauCeti.W1p.gradient (c • u)) : E → E) =ᵐ[mu.restrict Omega]
      fun x ↦ c • TauCeti.W1p.gradient u x := by
  have h : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  rw [h]
  exact Lp.coeFn_smul c (TauCeti.W1p.gradient u)

end SobolevForms

section VariationalEigenpair

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Elliptic stiffness bilinear form `a : H¹₀(Ω) →ₗ[ℝ] H¹₀(Ω) →ₗ[ℝ] ℝ` for bounded measurable
diffusion `κ ∈ L^∞(Ω)` (`\eqref{eq:vf}`). -/
noncomputable def ellipticStiffnessBilin
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (hκm : AEStronglyMeasurable κ (mu.restrict Omega))
    (hκb : ∃ C : ℝ, ∀ᵐ x ∂(mu.restrict Omega), ‖κ x‖ ≤ C) :
    TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ ellipticStiffnessForm mu Omega κ v.1 w.1
      map_add' := fun w₁ w₂ ↦ by
        simp only [ellipticStiffnessForm_def]
        have h1 := integrable_weighted_inner_gradient mu Omega κ hκm hκb v.1 w₁.1
        have h2 := integrable_weighted_inner_gradient mu Omega κ hκm hκb v.1 w₂.1
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [gradient_add_ae w₁.1 w₂.1] with x hx
        change κ x * inner ℝ (TauCeti.W1p.gradient v.1 x)
            (TauCeti.W1p.gradient (w₁.1 + w₂.1) x) =
          κ x * inner ℝ (TauCeti.W1p.gradient v.1 x) (TauCeti.W1p.gradient w₁.1 x) +
          κ x * inner ℝ (TauCeti.W1p.gradient v.1 x) (TauCeti.W1p.gradient w₂.1 x)
        rw [hx, inner_add_right, mul_add]
      map_smul' := fun c w ↦ by
        simp only [ellipticStiffnessForm_def, RingHom.id_apply, smul_eq_mul]
        rw [← smul_eq_mul c _, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [gradient_smul_ae c w.1] with x hx
        change κ x * inner ℝ (TauCeti.W1p.gradient v.1 x)
            (TauCeti.W1p.gradient (c • w.1) x) =
          c • (κ x * inner ℝ (TauCeti.W1p.gradient v.1 x) (TauCeti.W1p.gradient w.1 x))
        rw [hx, real_inner_smul_right, smul_eq_mul]
        ring }
  map_add' v₁ v₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ellipticStiffnessForm_def]
    have h1 := integrable_weighted_inner_gradient mu Omega κ hκm hκb v₁.1 w.1
    have h2 := integrable_weighted_inner_gradient mu Omega κ hκm hκb v₂.1 w.1
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [gradient_add_ae v₁.1 v₂.1] with x hx
    change κ x * inner ℝ (TauCeti.W1p.gradient (v₁.1 + v₂.1) x)
        (TauCeti.W1p.gradient w.1 x) =
      κ x * inner ℝ (TauCeti.W1p.gradient v₁.1 x) (TauCeti.W1p.gradient w.1 x) +
      κ x * inner ℝ (TauCeti.W1p.gradient v₂.1 x) (TauCeti.W1p.gradient w.1 x)
    rw [hx, inner_add_left, mul_add]
  map_smul' c v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      ellipticStiffnessForm_def, RingHom.id_apply]
    rw [← smul_eq_mul c _, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [gradient_smul_ae c v.1] with x hx
    change κ x * inner ℝ (TauCeti.W1p.gradient (c • v.1) x)
        (TauCeti.W1p.gradient w.1 x) =
      c • (κ x * inner ℝ (TauCeti.W1p.gradient v.1 x) (TauCeti.W1p.gradient w.1 x))
    rw [hx, real_inner_smul_left, smul_eq_mul]
    ring

/-- Evaluation of `ellipticStiffnessBilin`. -/
@[simp]
theorem ellipticStiffnessBilin_apply
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (hκm : AEStronglyMeasurable κ (mu.restrict Omega))
    (hκb : ∃ C : ℝ, ∀ᵐ x ∂(mu.restrict Omega), ‖κ x‖ ≤ C)
    (v w : TauCeti.W1p0 mu Omega 2) :
    ellipticStiffnessBilin mu Omega κ hκm hκb v w =
      ellipticStiffnessForm mu Omega κ v.1 w.1 := by
  rfl

/-- Constant-diffusivity (`κ = 1`) elliptic stiffness bilinear form on `H¹₀(Ω)`. -/
noncomputable def ellipticStiffnessBilinOne
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] ℝ :=
  ellipticStiffnessBilin mu Omega (fun _ ↦ 1) aestronglyMeasurable_const
    ⟨1, Filter.Eventually.of_forall fun _ ↦ by norm_num⟩

/-- Evaluation of `ellipticStiffnessBilinOne`. -/
@[simp]
theorem ellipticStiffnessBilinOne_apply
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p0 mu Omega 2) :
    ellipticStiffnessBilinOne mu Omega v w =
      ellipticStiffnessForm mu Omega (fun _ ↦ 1) v.1 w.1 := by
  rfl

/-- Elliptic `L²` mass bilinear form `b : H¹₀(Ω) →ₗ[ℝ] H¹₀(Ω) →ₗ[ℝ] ℝ` (`\eqref{eq:vf}`). -/
noncomputable def ellipticMassBilin
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) :
    TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] TauCeti.W1p0 mu Omega 2 →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w ↦ ellipticMassForm mu Omega v.1 w.1
      map_add' := fun w₁ w₂ ↦ by
        simp only [ellipticMassForm_eq_inner]
        change inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value (w₁.1 + w₂.1)) =
          inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value w₁.1) +
          inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value w₂.1)
        simp only [← TauCeti.W1p.valueL_apply, map_add, inner_add_right]
      map_smul' := fun c w ↦ by
        simp only [ellipticMassForm_eq_inner, RingHom.id_apply, smul_eq_mul]
        change inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value (c • w.1)) =
          c * inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value w.1)
        simp only [← TauCeti.W1p.valueL_apply, map_smul, real_inner_smul_right] }
  map_add' v₁ v₂ := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ellipticMassForm_eq_inner]
    change inner ℝ (TauCeti.W1p.value (v₁.1 + v₂.1)) (TauCeti.W1p.value w.1) =
      inner ℝ (TauCeti.W1p.value v₁.1) (TauCeti.W1p.value w.1) +
      inner ℝ (TauCeti.W1p.value v₂.1) (TauCeti.W1p.value w.1)
    simp only [← TauCeti.W1p.valueL_apply, map_add, inner_add_left]
  map_smul' c v := by
    ext w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      ellipticMassForm_eq_inner]
    change inner ℝ (TauCeti.W1p.value (c • v.1)) (TauCeti.W1p.value w.1) =
      c * inner ℝ (TauCeti.W1p.value v.1) (TauCeti.W1p.value w.1)
    simp only [← TauCeti.W1p.valueL_apply, map_smul, real_inner_smul_left]

/-- Evaluation of `ellipticMassBilin`. -/
@[simp]
theorem ellipticMassBilin_apply
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (v w : TauCeti.W1p0 mu Omega 2) :
    ellipticMassBilin mu Omega v w = ellipticMassForm mu Omega v.1 w.1 := by
  rfl

/-- The Galerkin stiffness matrix of `ellipticMassBilin` coincides with the Gram mass matrix
`Matrix.gramMass TauCeti.W1p0.valueL.toLinearMap Φ` (`\eqref{eq:mevp}`). -/
theorem ellipticMassBilin_galerkinStiffness_eq_gramMass {I : Type*}
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (Φ : I → TauCeti.W1p0 mu Omega 2) :
    Matrix.galerkinStiffness (ellipticMassBilin mu Omega) Φ =
      Matrix.gramMass (TauCeti.W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap Φ := by
  ext i j
  simp [Matrix.galerkinStiffness_apply, Matrix.gramMass_apply, ellipticMassBilin_apply,
    ellipticMassForm_eq_inner, TauCeti.W1p0.valueL_apply]

/-- Variational eigenpair predicate for `-∇ · (κ ∇u) = λ u` in `H¹₀(Ω) = TauCeti.W1p0 mu Omega 2`
(`\eqref{eq:vf}`): `0 < lam`, `L²` normalization `b(u, u) = 1`, and
`a(u, w) = lam * b(u, w)` for all `w ∈ H¹₀(Ω)`. -/
def IsVariationalEigenpair
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (lam : ℝ) (u : TauCeti.W1p0 mu Omega 2) : Prop :=
  0 < lam ∧
    ellipticMassForm mu Omega u.1 u.1 = 1 ∧
    ∀ w : TauCeti.W1p0 mu Omega 2,
      ellipticStiffnessForm mu Omega κ u.1 w.1 = lam * ellipticMassForm mu Omega u.1 w.1

/-- Characterization of `IsVariationalEigenpair`. -/
@[simp]
theorem isVariationalEigenpair_iff
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    (lam : ℝ) (u : TauCeti.W1p0 mu Omega 2) :
    IsVariationalEigenpair mu Omega κ lam u ↔
      0 < lam ∧ ellipticMassForm mu Omega u.1 u.1 = 1 ∧
        ∀ w : TauCeti.W1p0 mu Omega 2,
          ellipticStiffnessForm mu Omega κ u.1 w.1 = lam * ellipticMassForm mu Omega u.1 w.1 := by
  rfl

/-- **`L²` and energy orthogonality of variational eigenfunctions**:
if `(lam₁, u₁)` and `(lam₂, u₂)` solve `\eqref{eq:vf}` with `lam₁ ≠ lam₂`, then
`b(u₁, u₂) = 0` and `a(u₁, u₂) = 0`. -/
theorem variationalEigenpair_orthogonal
    (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (κ : E → ℝ)
    {lam₁ lam₂ : ℝ} {u₁ u₂ : TauCeti.W1p0 mu Omega 2}
    (h₁ : IsVariationalEigenpair mu Omega κ lam₁ u₁)
    (h₂ : IsVariationalEigenpair mu Omega κ lam₂ u₂) (hne : lam₁ ≠ lam₂) :
    ellipticMassForm mu Omega u₁.1 u₂.1 = 0 ∧
      ellipticStiffnessForm mu Omega κ u₁.1 u₂.1 = 0 := by
  have h12 := (isVariationalEigenpair_iff mu Omega κ lam₁ u₁).mp h₁ |>.2.2 u₂
  have h21 := (isVariationalEigenpair_iff mu Omega κ lam₂ u₂).mp h₂ |>.2.2 u₁
  rw [ellipticStiffnessForm_symm mu Omega κ u₂.1 u₁.1,
    ellipticMassForm_symm mu Omega u₂.1 u₁.1] at h21
  have hmul : (lam₁ - lam₂) * ellipticMassForm mu Omega u₁.1 u₂.1 = 0 := by linarith
  have hb : ellipticMassForm mu Omega u₁.1 u₂.1 = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have ha : ellipticStiffnessForm mu Omega κ u₁.1 u₂.1 = 0 := by
    rw [h12, hb, mul_zero]
  exact ⟨hb, ha⟩

end VariationalEigenpair

/-- Open unit interval `(0, 1) ⊆ ℝ` as an `Opens ℝ`. -/
abbrev unitIntervalOpens : Opens ℝ :=
  ⟨Set.Ioo 0 1, isOpen_Ioo⟩

/-- Exact `j`-th eigenvalue `λ_j = (j π)²` (`j ≥ 1`) of the 1D Dirichlet Laplacian on `(0, 1)`. -/
noncomputable def exactEigenvalue1D (j : ℕ) : ℝ :=
  ((j : ℝ) * Real.pi) ^ 2

/-- Definitional unfolding of `exactEigenvalue1D`. -/
theorem exactEigenvalue1D_def (j : ℕ) :
    exactEigenvalue1D j = ((j : ℝ) * Real.pi) ^ 2 := by
  rfl

/-- Exact `j`-th `L²`-normalized eigenfunction `u_j(x) = √2 sin(j π x)` on `(0, 1)`. -/
noncomputable def exactEigenfunction1D (j : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x)

/-- Definitional unfolding of `exactEigenfunction1D`. -/
theorem exactEigenfunction1D_def (j : ℕ) (x : ℝ) :
    exactEigenfunction1D j x = Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x) := by
  rfl

/-- Every exact 1D Dirichlet eigenvalue `λ_j` (`1 ≤ j`) is strictly positive. -/
theorem exactEigenvalue1D_pos {j : ℕ} (hj : 1 ≤ j) : 0 < exactEigenvalue1D j := by
  rw [exactEigenvalue1D_def]
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi := Real.pi_pos
  positivity

/-- The exact 1D Dirichlet eigenvalues `λ_j = (j π)²` are strictly increasing in `j`. -/
theorem exactEigenvalue1D_strictMono : StrictMono exactEigenvalue1D := by
  intro j k hjk
  rw [exactEigenvalue1D_def, exactEigenvalue1D_def]
  have hjk_real : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) * Real.pi := by positivity
  have hlt : (j : ℝ) * Real.pi < (k : ℝ) * Real.pi :=
    mul_lt_mul_of_pos_right hjk_real Real.pi_pos
  nlinarith

/-- Homogeneous Dirichlet boundary values `u_j(0) = 0` and `u_j(1) = 0`. -/
theorem exactEigenfunction1D_boundary (j : ℕ) :
    exactEigenfunction1D j 0 = 0 ∧ exactEigenfunction1D j 1 = 0 := by
  simp [exactEigenfunction1D_def, Real.sin_nat_mul_pi]

/-- **`L²`-orthonormality of exact 1D Dirichlet eigenfunctions**:
`∫₀¹ u_j(x) u_k(x) dx = δ_{jk}` for `1 ≤ j, k`. -/
theorem integral_exactEigenfunction1D_mul {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∫ x in (0 : ℝ)..1, exactEigenfunction1D j x * exactEigenfunction1D k x) =
      if j = k then 1 else 0 := by
  have hprod : ∀ x : ℝ, exactEigenfunction1D j x * exactEigenfunction1D k x =
      Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * x) -
        Real.cos (((j + k : ℕ) : ℝ) * Real.pi * x) := by
    intro x
    rw [exactEigenfunction1D_def, exactEigenfunction1D_def]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig : 2 * Real.sin ((j : ℝ) * Real.pi * x) * Real.sin ((k : ℝ) * Real.pi * x) =
        Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * x) -
          Real.cos (((j + k : ℕ) : ℝ) * Real.pi * x) := by
      have ha : ((j : ℝ) - (k : ℝ)) * Real.pi * x =
          (j : ℝ) * Real.pi * x - (k : ℝ) * Real.pi * x := by ring
      have hb : ((j + k : ℕ) : ℝ) * Real.pi * x =
          (j : ℝ) * Real.pi * x + (k : ℝ) * Real.pi * x := by push_cast; ring
      rw [ha, hb, Real.cos_sub, Real.cos_add]
      ring
    calc Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x) *
          (Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin ((j : ℝ) * Real.pi * x) * Real.sin ((k : ℝ) * Real.pi * x)) := by ring
      _ = 2 * Real.sin ((j : ℝ) * Real.pi * x) * Real.sin ((k : ℝ) * Real.pi * x) := by
            rw [hsq]; ring
      _ = _ := htrig
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hint_cos_nat : ∀ n : ℕ, n ≠ 0 →
      (∫ x in (0 : ℝ)..1, Real.cos ((n : ℝ) * Real.pi * x)) = 0 := by
    intro n hn
    have hc : (n : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin ((n : ℝ) * Real.pi * t) / ((n : ℝ) * Real.pi))
          (Real.cos ((n : ℝ) * Real.pi * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t ↦ (n : ℝ) * Real.pi * t) ((n : ℝ) * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)
      refine (((Real.hasDerivAt_sin ((n : ℝ) * Real.pi * x)).comp x h1).div_const
        ((n : ℝ) * Real.pi)).congr_deriv ?_
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_nat_mul_pi]
  have hsum_part : (∫ x in (0 : ℝ)..1, Real.cos (((j + k : ℕ) : ℝ) * Real.pi * x)) = 0 :=
    hint_cos_nat (j + k) (by omega)
  rw [hsum_part, sub_zero]
  by_cases hjk : j = k
  · subst hjk
    simp
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hdiff : ∀ x : ℝ, Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * x) =
          Real.cos (((k - j : ℕ) : ℝ) * Real.pi * x) := fun x ↦ by
        rw [← Real.cos_neg]
        congr 1
        rw [Nat.cast_sub (le_of_lt hlt)]
        ring
      simp_rw [hdiff]
      exact hint_cos_nat (k - j) (by omega)
    · have hdiff : ∀ x : ℝ, Real.cos (((j : ℝ) - (k : ℝ)) * Real.pi * x) =
          Real.cos (((j - k : ℕ) : ℝ) * Real.pi * x) := fun x ↦ by
        congr 1
        rw [Nat.cast_sub (le_of_lt hgt)]
      simp_rw [hdiff]
      exact hint_cos_nat (j - k) (by omega)

/-- Classical variational integration-by-parts identity for `u_j`:
for any `C¹` test function `w` with `w(0) = w(1) = 0`,
`∫₀¹ u_j'(x) w'(x) dx = λ_j ∫₀¹ u_j(x) w(x) dx`. -/
theorem exactEigenfunction1D_variational (j : ℕ) {w w' : ℝ → ℝ}
    (hw_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt w (w' x) x)
    (hw_int : IntervalIntegrable w' volume 0 1)
    (hw0 : w 0 = 0) (hw1 : w 1 = 0) :
    (∫ x in (0 : ℝ)..1, deriv (exactEigenfunction1D j) x * w' x) =
      exactEigenvalue1D j * ∫ x in (0 : ℝ)..1, exactEigenfunction1D j x * w x := by
  have hu_deriv : ∀ x : ℝ, HasDerivAt (exactEigenfunction1D j)
      (Real.sqrt 2 * ((j : ℝ) * Real.pi) * Real.cos ((j : ℝ) * Real.pi * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t ↦ (j : ℝ) * Real.pi * t) ((j : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((j : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_sin ((j : ℝ) * Real.pi * x)).comp x h1).const_mul
      (Real.sqrt 2)).congr_deriv ?_
    ring
  have hderiv_eq : deriv (exactEigenfunction1D j) =
      fun x ↦ Real.sqrt 2 * ((j : ℝ) * Real.pi) * Real.cos ((j : ℝ) * Real.pi * x) :=
    funext fun x ↦ (hu_deriv x).deriv
  have hu'_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sqrt 2 * ((j : ℝ) * Real.pi) * Real.cos ((j : ℝ) * Real.pi * t))
        (-exactEigenvalue1D j * exactEigenfunction1D j x) x := by
    intro x _
    have h1 : HasDerivAt (fun t ↦ (j : ℝ) * Real.pi * t) ((j : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((j : ℝ) * Real.pi)
    refine (((Real.hasDerivAt_cos ((j : ℝ) * Real.pi * x)).comp x h1).const_mul
      (Real.sqrt 2 * ((j : ℝ) * Real.pi))).congr_deriv ?_
    rw [exactEigenvalue1D_def, exactEigenfunction1D_def]
    ring
  have hcont : Continuous fun x ↦ -exactEigenvalue1D j * exactEigenfunction1D j x := by
    have h : Continuous fun x ↦
        -exactEigenvalue1D j * (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x)) := by
      fun_prop
    simpa only [exactEigenfunction1D_def] using h
  rw [hderiv_eq]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu'_deriv hw_deriv
    (hcont.intervalIntegrable _ _) hw_int
  rw [hibp, hw0, hw1]
  simp only [mul_zero, sub_self, zero_sub, neg_mul, mul_assoc,
    intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]

private lemma exists_exactEigenfunction1DW1p0 (j : ℕ) :
    ∃ u : TauCeti.W1p0 volume unitIntervalOpens 2,
      TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ioo 0 1)] exactEigenfunction1D j ∧
      TauCeti.W1p.gradient u.1 =ᵐ[volume.restrict (Ioo 0 1)]
        deriv (exactEigenfunction1D j) := by
  have hcd : ContDiffOn ℝ 1 (exactEigenfunction1D j) Set.univ := by
    have h : ContDiff ℝ 1 (exactEigenfunction1D j) := by
      have heq : exactEigenfunction1D j =
          fun x ↦ Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x) :=
        funext (exactEigenfunction1D_def j)
      rw [heq]
      fun_prop
    exact h.contDiffOn
  obtain ⟨v, hv_val, hv_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitIntervalOpens) (p := 2)
      isOpen_univ hcd isCompact_Icc Ioo_subset_Icc_self (subset_univ _)
  have hcont : ContinuousOn (exactEigenfunction1D j) (closure (Ioo (0 : ℝ) 1)) := by
    have h : Continuous (exactEigenfunction1D j) := by
      have heq : exactEigenfunction1D j =
          fun x ↦ Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x) :=
        funext (exactEigenfunction1D_def j)
      rw [heq]
      fun_prop
    exact h.continuousOn
  have hbd : ∀ x ∈ frontier (Ioo (0 : ℝ) 1), exactEigenfunction1D j x = 0 := by
    intro x hx
    rw [frontier_Ioo zero_lt_one] at hx
    rcases hx with rfl | rfl
    · exact (exactEigenfunction1D_boundary j).1
    · exact (exactEigenfunction1D_boundary j).2
  have hv_mem := TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
    (mu := volume) (Omega := unitIntervalOpens) (p := 2) (by norm_num)
    (Metric.isBounded_Ioo (0 : ℝ) 1) hcont hbd hv_val
  refine ⟨⟨v, hv_mem⟩, hv_val, ?_⟩
  filter_upwards [hv_grad] with x hx
  rw [hx, gradient_eq_deriv']

/-- Exact `j`-th 1D Dirichlet Laplace eigenfunction `u_j(x) = √2 sin(j π x)` lifted to
`TauCeti.W1p0 volume unitIntervalOpens 2` (`H¹₀(0, 1)`). -/
noncomputable def exactEigenfunction1DW1p0 (j : ℕ) :
    TauCeti.W1p0 volume unitIntervalOpens 2 :=
  Classical.choose (exists_exactEigenfunction1DW1p0 j)

/-- Almost-everywhere value specification of `exactEigenfunction1DW1p0`. -/
theorem exactEigenfunction1DW1p0_value_ae (j : ℕ) :
    TauCeti.W1p.value (exactEigenfunction1DW1p0 j).1 =ᵐ[volume.restrict (Ioo 0 1)]
      exactEigenfunction1D j :=
  (Classical.choose_spec (exists_exactEigenfunction1DW1p0 j)).1

/-- Almost-everywhere gradient specification of `exactEigenfunction1DW1p0`. -/
theorem exactEigenfunction1DW1p0_gradient_ae (j : ℕ) :
    TauCeti.W1p.gradient (exactEigenfunction1DW1p0 j).1 =ᵐ[volume.restrict (Ioo 0 1)]
      deriv (exactEigenfunction1D j) :=
  (Classical.choose_spec (exists_exactEigenfunction1DW1p0 j)).2

/-- **Variational eigenpair theorem for exact 1D Dirichlet eigenmodes in `H¹₀(0, 1)`**:
for every `1 ≤ j`, `(exactEigenvalue1D j, exactEigenfunction1DW1p0 j)` satisfies
`IsVariationalEigenpair volume unitIntervalOpens (fun _ ↦ 1)` (`\eqref{eq:vf}`). -/
theorem exactEigenfunction1DW1p0_isVariationalEigenpair {j : ℕ} (hj : 1 ≤ j) :
    IsVariationalEigenpair volume unitIntervalOpens (fun _ ↦ 1)
      (exactEigenvalue1D j) (exactEigenfunction1DW1p0 j) := by
  refine ⟨exactEigenvalue1D_pos hj, ?_, ?_⟩
  · rw [ellipticMassForm_def]
    calc (∫ x in unitIntervalOpens,
          TauCeti.W1p.value (exactEigenfunction1DW1p0 j).1 x *
            TauCeti.W1p.value (exactEigenfunction1DW1p0 j).1 x)
        = ∫ x in Ioo (0 : ℝ) 1, exactEigenfunction1D j x * exactEigenfunction1D j x := by
            refine integral_congr_ae ?_
            filter_upwards [exactEigenfunction1DW1p0_value_ae j] with x hx
            rw [hx]
      _ = ∫ x in (0 : ℝ)..1, exactEigenfunction1D j x * exactEigenfunction1D j x := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = 1 := by simp [integral_exactEigenfunction1D_mul hj hj]
  · set u := exactEigenfunction1DW1p0 j
    let s : Set (TauCeti.W1p volume unitIntervalOpens 2) :=
      {w | ellipticStiffnessForm volume unitIntervalOpens (fun _ ↦ 1) u.1 w =
        exactEigenvalue1D j * ellipticMassForm volume unitIntervalOpens u.1 w}
    have hs_closed : IsClosed s := by
      have hl : Continuous fun w : TauCeti.W1p volume unitIntervalOpens 2 ↦
          ellipticStiffnessForm volume unitIntervalOpens (fun _ ↦ 1) u.1 w := by
        simp_rw [ellipticStiffnessForm_one, ← TauCeti.W1p.gradientL_apply]
        exact continuous_const.inner TauCeti.W1p.gradientL.continuous
      have hr : Continuous fun w : TauCeti.W1p volume unitIntervalOpens 2 ↦
          exactEigenvalue1D j * ellipticMassForm volume unitIntervalOpens u.1 w := by
        simp_rw [ellipticMassForm_eq_inner, ← TauCeti.W1p.valueL_apply]
        exact continuous_const.mul (continuous_const.inner TauCeti.W1p.valueL.continuous)
      exact isClosed_eq hl hr
    have hs_test : ∀ φ : 𝓓(unitIntervalOpens, ℝ),
        TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpens 2 φ ∈ s := by
      intro φ
      change ellipticStiffnessForm volume unitIntervalOpens (fun _ ↦ 1) u.1
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpens 2 φ) =
        exactEigenvalue1D j * ellipticMassForm volume unitIntervalOpens u.1
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpens 2 φ)
      have hφ_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x := fun x _ ↦
        (φ.contDiff.differentiable (by simp) x).hasDerivAt
      have hφ_cont_deriv : Continuous (deriv (φ : ℝ → ℝ)) :=
        (φ.contDiff.continuous_deriv (by norm_num))
      have hφ0 : (φ : ℝ → ℝ) 0 = 0 := by
        by_contra h0
        have hm : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := φ.tsupport_subset (subset_tsupport _ h0)
        exact absurd hm (by simp)
      have hφ1 : (φ : ℝ → ℝ) 1 = 0 := by
        by_contra h1
        have hm : (1 : ℝ) ∈ Ioo (0 : ℝ) 1 := φ.tsupport_subset (subset_tsupport _ h1)
        exact absurd hm (by simp)
      have hvar := exactEigenfunction1D_variational j hφ_deriv
        (hφ_cont_deriv.intervalIntegrable 0 1) hφ0 hφ1
      have hstiff : ellipticStiffnessForm volume unitIntervalOpens (fun _ ↦ 1) u.1
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpens 2 φ) =
          ∫ x in (0 : ℝ)..1, deriv (exactEigenfunction1D j) x * deriv (φ : ℝ → ℝ) x := by
        rw [ellipticStiffnessForm_def, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        have hgf := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
          (Omega := unitIntervalOpens) 2 φ
        filter_upwards [exactEigenfunction1DW1p0_gradient_ae j, hgf] with x hux hφx
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hux, hφx, gradient_eq_deriv', one_mul,
          RCLike.inner_apply, conj_trivial, mul_comm]
      have hmass : ellipticMassForm volume unitIntervalOpens u.1
          (TauCeti.W1p.ofTestFunctionₗ volume unitIntervalOpens 2 φ) =
          ∫ x in (0 : ℝ)..1, exactEigenfunction1D j x * φ x := by
        rw [ellipticMassForm_def, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [exactEigenfunction1DW1p0_value_ae j,
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := unitIntervalOpens)
            (p := 2) φ] with x hux hφx
        rw [hux, hφx]
      rw [hstiff, hmass, hvar]
    intro w
    exact TauCeti.w1p0Submodule_subset_of_isClosed hs_closed hs_test w.2

/-- **`L²`- and energy-orthonormality of exact 1D eigenmodes in `H¹₀(0, 1)`**:
`b(u_j, u_k) = δ_{jk}` and `a(u_j, u_k) = λ_j δ_{jk}` for all `1 ≤ j, k`. -/
theorem exactEigenfunction1DW1p0_orthonormal {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ellipticMassForm volume unitIntervalOpens
        (exactEigenfunction1DW1p0 j).1 (exactEigenfunction1DW1p0 k).1 =
      (if j = k then 1 else 0) ∧
    ellipticStiffnessForm volume unitIntervalOpens (fun _ ↦ 1)
        (exactEigenfunction1DW1p0 j).1 (exactEigenfunction1DW1p0 k).1 =
      (if j = k then exactEigenvalue1D j else 0) := by
  have hmass : ellipticMassForm volume unitIntervalOpens
      (exactEigenfunction1DW1p0 j).1 (exactEigenfunction1DW1p0 k).1 =
      if j = k then 1 else 0 := by
    rw [ellipticMassForm_def]
    calc (∫ x in unitIntervalOpens,
          TauCeti.W1p.value (exactEigenfunction1DW1p0 j).1 x *
            TauCeti.W1p.value (exactEigenfunction1DW1p0 k).1 x)
        = ∫ x in Ioo (0 : ℝ) 1, exactEigenfunction1D j x * exactEigenfunction1D k x := by
            refine integral_congr_ae ?_
            filter_upwards [exactEigenfunction1DW1p0_value_ae j,
              exactEigenfunction1DW1p0_value_ae k] with x hxj hxk
            rw [hxj, hxk]
      _ = ∫ x in (0 : ℝ)..1, exactEigenfunction1D j x * exactEigenfunction1D k x := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = if j = k then 1 else 0 := integral_exactEigenfunction1D_mul hj hk
  have hvar := ((isVariationalEigenpair_iff volume unitIntervalOpens (fun _ ↦ 1)
    (exactEigenvalue1D j) (exactEigenfunction1DW1p0 j)).mp
    (exactEigenfunction1DW1p0_isVariationalEigenpair hj)).2.2 (exactEigenfunction1DW1p0 k)
  refine ⟨hmass, ?_⟩
  rw [hvar, hmass]
  split_ifs <;> ring

end ContinuousProblem

/-! ### 2. SoftFEM, GSFEM, SoftFEMBQ, and GSFEMBQ Bilinear Forms and GMEVPs -/

section DiscreteMethods

/-- Interface diameter `h_F := min(h_{τ₁}⁰, h_{τ₂}⁰)` (`\eqref{eq:def_F_based}`). -/
def interfaceDiameter {Elem : Type*} (h_τ : Elem → ℝ) (e₁ e₂ : Elem) : ℝ :=
  min (h_τ e₁) (h_τ e₂)

/-- Definitional unfolding of `interfaceDiameter`. -/
theorem interfaceDiameter_def {Elem : Type*} (h_τ : Elem → ℝ) (e₁ e₂ : Elem) :
    interfaceDiameter h_τ e₁ e₂ = min (h_τ e₁) (h_τ e₂) := by
  rfl

/-- Interface diffusion lower bound `κ_F := min(κ_{τ₁}, κ_{τ₂})` (`\eqref{eq:def_F_based}`). -/
def interfaceDiffusivity {Elem : Type*} (κ_τ : Elem → ℝ) (e₁ e₂ : Elem) : ℝ :=
  min (κ_τ e₁) (κ_τ e₂)

/-- Definitional unfolding of `interfaceDiffusivity`. -/
theorem interfaceDiffusivity_def {Elem : Type*} (κ_τ : Elem → ℝ) (e₁ e₂ : Elem) :
    interfaceDiffusivity κ_τ e₁ e₂ = min (κ_τ e₁) (κ_τ e₂) := by
  rfl

/-- Normal-derivative jump across an interior interface `F = ∂τ₁ ∩ ∂τ₂`:
`⟦∇v · n⟧_F(x) := ⟨∇v|_{τ₁}(x), n_{τ₁}(x)⟩ + ⟨∇v|_{τ₂}(x), n_{τ₂}(x)⟩`. -/
def normalDerivJump {V Elem E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradElem : V → Elem → E → E) (normal : Elem → E → E) (e₁ e₂ : Elem)
    (v : V) (x : E) : ℝ :=
  inner ℝ (gradElem v e₁ x) (normal e₁ x) + inner ℝ (gradElem v e₂ x) (normal e₂ x)

/-- Definitional unfolding of `normalDerivJump`. -/
theorem normalDerivJump_def {V Elem E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradElem : V → Elem → E → E) (normal : Elem → E → E) (e₁ e₂ : Elem)
    (v : V) (x : E) :
    normalDerivJump gradElem normal e₁ e₂ v x =
      inner ℝ (gradElem v e₁ x) (normal e₁ x) + inner ℝ (gradElem v e₂ x) (normal e₂ x) := by
  rfl

/-- Interior interface normal-derivative jump penalty bilinear form
`s(v, w) := ∑_{F ∈ F_h^i} κ_F h_F ∫_{faceSet F} ⟦∇v · n⟧_F ⟦∇w · n⟧_F dμ_F`
(`\eqref{eq:bfs}`). -/
noncomputable def jumpPenaltyForm {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ) (v w : V) : ℝ :=
  ∑ F ∈ F_i, κ_F F * h_F F * ∫ x in faceSet F, jump v F x * jump w F x ∂(μ_F F)

/-- Definitional unfolding of `jumpPenaltyForm`. -/
theorem jumpPenaltyForm_def {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ) (v w : V) :
    jumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v w =
      ∑ F ∈ F_i, κ_F F * h_F F * ∫ x in faceSet F, jump v F x * jump w F x ∂(μ_F F) := by
  rfl

/-- Cubic-scaled interior interface normal-derivative jump penalty bilinear form
`s_g(v, w) := ∑_{F ∈ F_h^i} κ_F h_F³ ∫_{faceSet F} ⟦∇v · n⟧_F ⟦∇w · n⟧_F dμ_F`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
noncomputable def scaledJumpPenaltyForm {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ) (v w : V) : ℝ :=
  ∑ F ∈ F_i, κ_F F * (h_F F) ^ 3 * ∫ x in faceSet F, jump v F x * jump w F x ∂(μ_F F)

/-- Definitional unfolding of `scaledJumpPenaltyForm`. -/
theorem scaledJumpPenaltyForm_def {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ) (v w : V) :
    scaledJumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v w =
      ∑ F ∈ F_i, κ_F F * (h_F F) ^ 3 * ∫ x in faceSet F, jump v F x * jump w F x ∂(μ_F F) := by
  rfl

/-- Positive semidefiniteness of `jumpPenaltyForm` when `0 ≤ κ_F` and `0 ≤ h_F` (`\eqref{eq:bfs}`).
-/
theorem jumpPenaltyForm_self_nonneg {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ)
    (hκ : ∀ F ∈ F_i, 0 ≤ κ_F F) (hh : ∀ F ∈ F_i, 0 ≤ h_F F) (v : V) :
    0 ≤ jumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v v := by
  rw [jumpPenaltyForm_def]
  refine Finset.sum_nonneg fun F hF ↦ ?_
  refine mul_nonneg (mul_nonneg (hκ F hF) (hh F hF)) ?_
  exact integral_nonneg fun x ↦ mul_self_nonneg (jump v F x)

/-- Positive semidefiniteness of `scaledJumpPenaltyForm` when `0 ≤ κ_F` and `0 ≤ h_F`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
theorem scaledJumpPenaltyForm_self_nonneg {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ)
    (hκ : ∀ F ∈ F_i, 0 ≤ κ_F F) (hh : ∀ F ∈ F_i, 0 ≤ h_F F) (v : V) :
    0 ≤ scaledJumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v v := by
  rw [scaledJumpPenaltyForm_def]
  refine Finset.sum_nonneg fun F hF ↦ ?_
  refine mul_nonneg (mul_nonneg (hκ F hF) (pow_nonneg (hh F hF) 3)) ?_
  exact integral_nonneg fun x ↦ mul_self_nonneg (jump v F x)

/-- On a uniform mesh where `h_F F = h` on every interior interface, `s_g = h² s`. -/
theorem scaledJumpPenaltyForm_uniform {V Face E : Type*} [MeasurableSpace E]
    (F_i : Finset Face) (κ_F h_F : Face → ℝ) (faceSet : Face → Set E)
    (μ_F : Face → Measure E) (jump : V → Face → E → ℝ) (v w : V)
    {h : ℝ} (hh : ∀ F ∈ F_i, h_F F = h) :
    scaledJumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v w =
      h ^ 2 * jumpPenaltyForm F_i κ_F h_F faceSet μ_F jump v w := by
  rw [scaledJumpPenaltyForm_def, jumpPenaltyForm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [hh F hF]
  ring

/-- SoftFEM modified stiffness bilinear form `a_s(v, w) := a(v, w) - η_K s(v, w)`
(`\eqref{eq:softFEMbf}`). -/
def softStiffnessForm {V : Type*} (a s : V → V → ℝ) (η_K : ℝ) (v w : V) : ℝ :=
  a v w - η_K * s v w

/-- Definitional unfolding of `softStiffnessForm`. -/
theorem softStiffnessForm_def {V : Type*} (a s : V → V → ℝ) (η_K : ℝ) (v w : V) :
    softStiffnessForm a s η_K v w = a v w - η_K * s v w := by
  rfl

/-- At `η_K = 0`, SoftFEM stiffness reduces to Galerkin stiffness. -/
@[simp]
theorem softStiffnessForm_zero {V : Type*} (a s : V → V → ℝ) (v w : V) :
    softStiffnessForm a s 0 v w = a v w := by
  simp [softStiffnessForm_def]

/-- GSFEM modified mass bilinear form `b_{gs}(v, w) := b(v, w) + η_M s_g(v, w)`
(`\eqref{eq:bilinearOfGeneSoftFEM}`). -/
def gsfemMassForm {V : Type*} (b s_g : V → V → ℝ) (η_M : ℝ) (v w : V) : ℝ :=
  b v w + η_M * s_g v w

/-- Definitional unfolding of `gsfemMassForm`. -/
theorem gsfemMassForm_def {V : Type*} (b s_g : V → V → ℝ) (η_M : ℝ) (v w : V) :
    gsfemMassForm b s_g η_M v w = b v w + η_M * s_g v w := by
  rfl

/-- At `η_M = 0`, GSFEM mass reduces to Galerkin mass. -/
@[simp]
theorem gsfemMassForm_zero {V : Type*} (b s_g : V → V → ℝ) (v w : V) :
    gsfemMassForm b s_g 0 v w = b v w := by
  simp [gsfemMassForm_def]

/-- For `0 ≤ η_M` and `0 ≤ s_g(v, v)`, GSFEM mass dominates Galerkin mass: `b(v, v) ≤ b_{gs}(v,
v)`. -/
theorem le_gsfemMassForm_self {V : Type*} (b s_g : V → V → ℝ) {η_M : ℝ} (hηM : 0 ≤ η_M)
    {v : V} (hs : 0 ≤ s_g v v) :
    b v v ≤ gsfemMassForm b s_g η_M v v := by
  rw [gsfemMassForm_def]
  linarith [mul_nonneg hηM hs]

/-- Generalized matrix eigenpair predicate `A *ᵥ U = lam • (B *ᵥ U)` with `U ≠ 0`
(`\eqref{eq:mevp}`, `\eqref{eq:npmevp}`, `\eqref{eq:GeneSoftFEM}`, `\eqref{eq:softFEMBQ}`,
`\eqref{eq:GSFEMBQ}`). -/
def IsGenEigenpair {I : Type*} [Fintype I] (A B : Matrix I I ℝ) (lam : ℝ) (U : I → ℝ) : Prop :=
  U ≠ 0 ∧ A *ᵥ U = lam • (B *ᵥ U)

/-- Characterization of `IsGenEigenpair`. -/
@[simp]
theorem isGenEigenpair_iff {I : Type*} [Fintype I] (A B : Matrix I I ℝ) (lam : ℝ) (U : I → ℝ) :
    IsGenEigenpair A B lam U ↔ U ≠ 0 ∧ A *ᵥ U = lam • (B *ᵥ U) := by
  rfl

/-- Equivalence between discrete variational eigenproblem
`a(∑ U_l φ_l, φ_k) = lam * b(∑ U_l φ_l, φ_k)` for all basis functions `φ_k` and the
generalized matrix eigenvalue problem `(galerkinStiffness a φ) U = lam (galerkinStiffness b φ) U`
(`\eqref{eq:vfh}` ↔ `\eqref{eq:mevp}`). -/
theorem isGenEigenpair_iff_variational {V I : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (φ : I → V) (lam : ℝ) (U : I → ℝ) :
    IsGenEigenpair (Matrix.galerkinStiffness a φ) (Matrix.galerkinStiffness b φ) lam U ↔
      U ≠ 0 ∧ ∀ k : I, a (∑ l : I, U l • φ l) (φ k) = lam * b (∑ l : I, U l • φ l) (φ k) := by
  rw [isGenEigenpair_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Matrix.mulVec_galerkinStiffness_apply, Pi.smul_apply, smul_eq_mul]

/-- SoftFEM stiffness matrix `K_s := K - η_K S` (`\eqref{eq:npmevp}`). -/
def softStiffnessMatrix {I : Type*} (K S : Matrix I I ℝ) (η_K : ℝ) : Matrix I I ℝ :=
  K - η_K • S

/-- Definitional unfolding of `softStiffnessMatrix`. -/
theorem softStiffnessMatrix_def {I : Type*} (K S : Matrix I I ℝ) (η_K : ℝ) :
    softStiffnessMatrix K S η_K = K - η_K • S := by
  rfl

/-- At `η_K = 0`, SoftFEM stiffness matrix reduces to `K`. -/
@[simp]
theorem softStiffnessMatrix_zero {I : Type*} (K S : Matrix I I ℝ) :
    softStiffnessMatrix K S 0 = K := by
  simp [softStiffnessMatrix_def]

/-- GSFEM mass matrix `M_{gs} := M + η_M S_g` (`\eqref{eq:GeneSoftFEM}`). -/
def gsfemMassMatrix {I : Type*} (M S_g : Matrix I I ℝ) (η_M : ℝ) : Matrix I I ℝ :=
  M + η_M • S_g

/-- Definitional unfolding of `gsfemMassMatrix`. -/
theorem gsfemMassMatrix_def {I : Type*} (M S_g : Matrix I I ℝ) (η_M : ℝ) :
    gsfemMassMatrix M S_g η_M = M + η_M • S_g := by
  rfl

/-- At `η_M = 0`, GSFEM mass matrix reduces to `M`. -/
@[simp]
theorem gsfemMassMatrix_zero {I : Type*} (M S_g : Matrix I I ℝ) :
    gsfemMassMatrix M S_g 0 = M := by
  simp [gsfemMassMatrix_def]

/-- Row-sum invariance under mass lumping (`Remark 3.1`): on any row `k` where `S_g` has zero
row sum, the lumped diagonal entry `∑ l, (M_{gs})_{kl}` equals `∑ l, M_{kl}`. -/
theorem rowSum_gsfemMassMatrix_eq_of_rowSum_zero {I : Type*} [Fintype I]
    (M S_g : Matrix I I ℝ) (η_M : ℝ) (k : I) (hk : ∑ l : I, S_g k l = 0) :
    (∑ l : I, gsfemMassMatrix M S_g η_M k l) = ∑ l : I, M k l := by
  simp only [gsfemMassMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hk, mul_zero, add_zero]

/-- Mass lumping invariance from a partition of unity (`Remark 3.1`): if the basis functions
sum to `c` and the bilinear penalty form `s_g` annihilates `c` in its first argument, then
every row of `M_{gs}` has the same row sum as `M`. -/
theorem rowSum_gsfemMassMatrix_eq_of_partition_of_unity {V I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] (M : Matrix I I ℝ) (s_g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (φ : I → V) (c : V) (hsum : ∑ l : I, φ l = c) (hc : ∀ w : V, s_g c w = 0)
    (η_M : ℝ) (k : I) :
    (∑ l : I, gsfemMassMatrix M (Matrix.galerkinStiffness s_g φ) η_M k l) = ∑ l : I, M k l := by
  refine rowSum_gsfemMassMatrix_eq_of_rowSum_zero M (Matrix.galerkinStiffness s_g φ) η_M k ?_
  have hs : (∑ l : I, Matrix.galerkinStiffness s_g φ k l) = s_g (∑ l : I, φ l) (φ k) := by
    simp only [Matrix.galerkinStiffness_apply, map_sum, LinearMap.sum_apply]
  rw [hs, hsum, hc]

/-- SoftFEMBQ blended quadrature mass matrix `M_{sq} := α M_G + (1 - α) M_L`
(`\eqref{eq:alphaM}`). -/
def softfembqMassMatrix {I : Type*} (M_G M_L : Matrix I I ℝ) (α : ℝ) : Matrix I I ℝ :=
  α • M_G + (1 - α) • M_L

/-- Definitional unfolding of `softfembqMassMatrix`. -/
theorem softfembqMassMatrix_def {I : Type*} (M_G M_L : Matrix I I ℝ) (α : ℝ) :
    softfembqMassMatrix M_G M_L α = α • M_G + (1 - α) • M_L := by
  rfl

/-- At `α = 1`, SoftFEMBQ mass matrix reduces to `M_G`. -/
@[simp]
theorem softfembqMassMatrix_one {I : Type*} (M_G M_L : Matrix I I ℝ) :
    softfembqMassMatrix M_G M_L 1 = M_G := by
  simp [softfembqMassMatrix_def]

/-- GSFEMBQ combined mass matrix `M_{gsq} := M_{sq} + η_M S_g` (`\eqref{eq:GSFEMBQ}`). -/
def gsfembqMassMatrix {I : Type*} (M_G M_L S_g : Matrix I I ℝ) (α η_M : ℝ) :
    Matrix I I ℝ :=
  softfembqMassMatrix M_G M_L α + η_M • S_g

/-- Definitional unfolding of `gsfembqMassMatrix`. -/
theorem gsfembqMassMatrix_def {I : Type*} (M_G M_L S_g : Matrix I I ℝ) (α η_M : ℝ) :
    gsfembqMassMatrix M_G M_L S_g α η_M = softfembqMassMatrix M_G M_L α + η_M • S_g := by
  rfl

/-- At `η_M = 0`, GSFEMBQ mass matrix reduces to SoftFEMBQ mass matrix `M_{sq}`. -/
@[simp]
theorem gsfembqMassMatrix_zero {I : Type*} (M_G M_L S_g : Matrix I I ℝ) (α : ℝ) :
    gsfembqMassMatrix M_G M_L S_g α 0 = softfembqMassMatrix M_G M_L α := by
  simp [gsfembqMassMatrix_def]

/-- At `α = 1` and `M_G = M`, GSFEMBQ mass matrix reduces to GSFEM mass matrix `M_{gs}`. -/
@[simp]
theorem gsfembqMassMatrix_one {I : Type*} (M M_L S_g : Matrix I I ℝ) (η_M : ℝ) :
    gsfembqMassMatrix M M_L S_g 1 η_M = gsfemMassMatrix M S_g η_M := by
  simp [gsfembqMassMatrix_def, gsfemMassMatrix_def]

/-- Alternative convex combination `γ M_{sq} + (1 - γ) M_{gs}` (`Remark 3.3`) coincides with
`M_{gsq}` at rescaled blending weight `1 - γ + γ α` and mass softness `(1 - γ) η_M` when
`M_G = M`. -/
theorem altCombinationMassMatrix_eq_gsfembqMassMatrix {I : Type*}
    (M M_L S_g : Matrix I I ℝ) (α η_M γ : ℝ) :
    γ • softfembqMassMatrix M M_L α + (1 - γ) • gsfemMassMatrix M S_g η_M =
      gsfembqMassMatrix M M_L S_g (1 - γ + γ * α) ((1 - γ) * η_M) := by
  ext i j
  simp only [softfembqMassMatrix_def, gsfemMassMatrix_def, gsfembqMassMatrix_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end DiscreteMethods

end Papers.arxiv_2402_16080
