module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uday Chand De, Krishnendu De, "Pseudo
   generalized Ricci-recurrent spacetimes with certain applications to modified gravity",
   arXiv:2406.16113 (v1), https://arxiv.org/abs/2406.16113, DOI:
   https://doi.org/10.1016/j.cjph.2024.05.025. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.IndefiniteBianchi
public import PaperLib.Geometry.PseudoRiemannian.WeylDecomp
public import PaperLib.Geometry.RobertsonWalker.Concircular
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis

/-!
# Shared Definitions and Calculus API for arXiv:2406.16113

Paper-specific predicates, modified-gravity operators, and 1-form/Hessian/d'Alembertian APIs for
U. C. De and K. De, "Pseudo generalized Ricci-recurrent spacetimes with certain applications to
modified gravity" (`arXiv:2406.16113v1`).

## Main declarations

- `covDerivCovector`, `covectorInner`, `covHessian`, `dAlembertian`: covariant derivative of
  1-forms, metric dual inner product `g^{ij} \alpha_i \beta_j`, covariant Hessian, and
  d'Alembertian `\square h = tr_g(\nabla^2 h)`.
- `IsPseudoGenRicciRecurrent`: pseudo generalized Ricci-recurrent spacetime `P(GR_n)` (eqs.
  1.7–1.8).
- `IsGRWTorseFormingData`: unit timelike torse-forming Ricci-eigenvector characterization (eqs.
  4.1–4.2).
- `IsPerfectFluidRicci`, `IsPerfectFluidSpacetime`, `perfectFluidEMT`, `SatisfiesEinsteinFieldEqs`,
  `IsStiffMatterFluid`, `IsDarkEnergyEpoch`, `IsDustMatterFluid`, `IsRadiationEra`: perfect fluid
  and Einstein field equation predicates (eqs. 1.1–1.4).
- `IsRiemannCompatible`, `IsWeylCompatible`, `SatisfiesRicciCompatibility`, and
  `isRiemannCompatible_iff_isWeylCompatible_and_ricciCompat`: Definition 1 (eq. 4.14) and
  Mantica–Molinari compatibility equivalence.
- `IsParallelVectorField`, `IsConservativeVectorField`, `accelVec`, `IsAccelFree`, `vorticityForm`,
  `IsVorticityFree`, `shearForm`, `IsShearFree`, `IsIrrotational`, `IsStaticSpacetime`: spacetime
  kinematics (eqs. 5.7–5.10, c5).
- `SatisfiesFOfRGravity`, `fOfRCurvatureEMT`, `fOfREffectiveEMT`, energy conditions
  (`SatisfiesNEC`, `SatisfiesTEC`, `SatisfiesSEC`, `SatisfiesDEC`, `SatisfiesWEC`), and
  `tanhGravityModel`: `f(\mathcal{R})` gravity operators and `tanh` model derivatives.
-/

public section

namespace Papers.arxiv_2406_16113

open Bundle CovariantDerivative FiberBundle Module TauCeti TauCeti.Manifold
open TauCeti.Manifold.ContMDiffNondegenerateMetric
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Covariant Derivative of 1-Forms, Covector Inner Product, Hessian, and d'Alembertian -/

section CovectorInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Metric inner product `g^{ij} \alpha_i \beta_j` on covectors at `x : M`. -/
def covectorInner (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  g x (g.sharp x α) (g.sharp x β)

theorem covectorInner_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α β = g x (g.sharp x α) (g.sharp x β) := by rfl

theorem covectorInner_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α β = covectorInner g x β α :=
  g.apply_comm x _ _

@[simp]
theorem covectorInner_add_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α₁ α₂ β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x (α₁ + α₂) β = covectorInner g x α₁ β + covectorInner g x α₂ β := by
  rw [covectorInner_def, covectorInner_def, covectorInner_def]
  change g x (g.sharp x (α₁.toLinearMap + α₂.toLinearMap)) (g.sharp x β.toLinearMap) = _
  simp

@[simp]
theorem covectorInner_add_right (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β₁ β₂ : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α (β₁ + β₂) = covectorInner g x α β₁ + covectorInner g x α β₂ := by
  rw [covectorInner_comm, covectorInner_add_left, covectorInner_comm g x β₁ α,
    covectorInner_comm g x β₂ α]

@[simp]
theorem covectorInner_smul_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (c : ℝ) (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x (c • α) β = c * covectorInner g x α β := by
  rw [covectorInner_def, covectorInner_def]
  change g x (g.sharp x (c • α.toLinearMap)) (g.sharp x β.toLinearMap) = _
  simp

@[simp]
theorem covectorInner_smul_right (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (c : ℝ) (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α (c • β) = c * covectorInner g x α β := by
  rw [covectorInner_comm, covectorInner_smul_left, covectorInner_comm]

@[simp]
theorem covectorInner_neg_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x (-α) β = -covectorInner g x α β := by
  rw [← neg_one_smul ℝ α, covectorInner_smul_left]; ring

@[simp]
theorem covectorInner_neg_right (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α (-β) = -covectorInner g x α β := by
  rw [← neg_one_smul ℝ β, covectorInner_smul_right]; ring

@[simp, grind =]
theorem covectorInner_flat_left (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x (g x u) β = β u := by
  have hfl : (g x u : TangentSpace I x →L[ℝ] ℝ).toLinearMap = g.flat x u := by
    ext v; exact (g.flat_apply_apply x u v).symm
  rw [covectorInner_def, hfl, g.sharp_flat_apply, g.apply_apply_sharp]
  rfl

@[simp, grind =]
theorem covectorInner_flat_right (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    covectorInner g x α (g x v) = α v := by
  rw [covectorInner_comm, covectorInner_flat_left]

theorem covectorInner_flat_flat (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    covectorInner g x (g x u) (g x v) = g x u v := by
  rw [covectorInner_flat_left, g.apply_comm]

theorem covectorInner_eq_metricTrace_smulRight
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α β =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (α.toLinearMap.smulRight β.toLinearMap) := by
  rw [LinearMap.BilinForm.metricTrace_smulRight, ← g.sharp_eq_metricSharp x, covectorInner_def,
    g.apply_sharp_apply]

theorem covectorInner_eq_sum_dualBasis
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (α β : TangentSpace I x →L[ℝ] ℝ) :
    covectorInner g x α β =
      ∑ i, α ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) * β (b i) := by
  rw [covectorInner_eq_metricTrace_smulRight,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  simp

end CovectorInner

section CovariantCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Covariant derivative `\nabla \eta` of a 1-form `\eta : (x : M) → T_x^* M` induced by a
tangent connection `cov` and the canonical connection on the trivial bundle `M × ℝ`. -/
def covDerivCovector (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.hom (CovariantDerivative.trivial (I := I) ℝ) η x

omit [T2Space M] in
theorem covDerivCovector_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    covDerivCovector cov η x = cov.hom (CovariantDerivative.trivial (I := I) ℝ) η x := by rfl

omit [T2Space M] in
@[simp, grind =]
theorem covDerivCovector_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) (a b : TangentSpace I x) :
    covDerivCovector cov η x a b =
      cov.hom (CovariantDerivative.trivial (I := I) ℝ) η x a b := by rfl

omit [T2Space M] in
/-- Evaluation of `covDerivCovector cov η` on a differentiable vector field `Y`. -/
theorem covDerivCovector_apply_section
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {Y : Π x : M, TangentSpace I x} {x : M}
    (hη : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (η y)) x)
    (hY : MDiffAt (T% Y) x) (a : TangentSpace I x) :
    covDerivCovector cov η x a (Y x) =
      mvfderiv I (fun y ↦ η y (Y y)) x a - η x (cov Y x a) := by
  rw [covDerivCovector_apply, cov.hom_apply (CovariantDerivative.trivial (I := I) ℝ) hη hY a,
    CovariantDerivative.trivial_apply]

omit [T2Space M] in
/-- Metric-lowering compatibility for `covDerivCovector`: along a `g`-compatible connection `cov`,
`\nabla_a (V^\flat)(b) = g(\nabla_a V, b)`. -/
theorem covDerivCovector_flat_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) {V : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) (a b : TangentSpace I x) :
    covDerivCovector cov (fun y ↦ g y (V y)) x a b = g x (cov V x a) b := by
  have hη : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (g y (V y))) x :=
    ((g.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply hV
  let Y := extend E b
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E b
  have hYb : Y x = b := extend_apply_self ..
  rw [← hYb, covDerivCovector_apply_section cov hη hY a, hcov.mvfderiv_eq hV hY a]
  ring

omit [T2Space M] in
/-- Additivity of `covDerivCovector` on differentiable 1-forms. -/
theorem covDerivCovector_add
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {η₁ η₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hη₁ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (η₁ y)) x)
    (hη₂ : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (η₂ y)) x)
    (a b : TangentSpace I x) :
    covDerivCovector cov (η₁ + η₂) x a b =
      covDerivCovector cov η₁ x a b + covDerivCovector cov η₂ x a b := by
  have h12 :=
    (cov.hom (CovariantDerivative.trivial (I := I) ℝ)).isCovariantDerivativeOnUniv.add hη₁ hη₂
  simpa only [covDerivCovector_apply, add_apply] using congrArg
    (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T a b) h12

omit [T2Space M] in
/-- Leibniz rule for `covDerivCovector` on scalar multiples `f • η`. -/
theorem covDerivCovector_smul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {η : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hη : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (η y)) x)
    (a b : TangentSpace I x) :
    covDerivCovector cov (f • η) x a b =
      mvfderiv I f x a * η x b + f x * covDerivCovector cov η x a b := by
  have hleib :=
    (cov.hom (CovariantDerivative.trivial (I := I) ℝ)).isCovariantDerivativeOnUniv.leibniz hη hf
  have hb := congrArg
    (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T a b) hleib
  simpa only [covDerivCovector_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, add_comm] using hb

/-- Covariant Hessian `\nabla^2 h` of a scalar function `h : M → ℝ`. -/
def covHessian (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : M → ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (CovariantDerivative.trivial (I := I) ℝ).secondCovariantDerivative cov h x

theorem covHessian_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : M → ℝ) (x : M) :
    covHessian cov h x =
      (CovariantDerivative.trivial (I := I) ℝ).secondCovariantDerivative cov h x := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma contMDiff_trivial_section {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨x, (h x : Bundle.Trivial M ℝ x)⟩ :
        Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) := fun x ↦ by
  simpa only [contMDiffAt_section_iff (F := ℝ) (E := Bundle.Trivial M ℝ),
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using hh x

theorem covHessian_apply_section
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (a : TangentSpace I x) :
    covHessian cov h x a (Y x) =
      mvfderiv I (fun y ↦ mvfderiv I h y (Y y)) x a - mvfderiv I h x (cov Y x a) := by
  rw [covHessian_def, (CovariantDerivative.trivial (I := I) ℝ).secondCovariantDerivative_apply
    cov (contMDiff_trivial_section hh) x hY a]
  simp only [CovariantDerivative.trivial_apply]

theorem covHessian_eq_covDerivCovector
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) (a b : TangentSpace I x) :
    covHessian cov h x a b = covDerivCovector cov (mvfderiv I h) x a b := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  have hh' : ContMDiff I 𝓘(ℝ, ℝ) ((∞ : ℕ∞ω) + 1) h := by simpa using hh
  have hdh := (hh'.contMDiff_totalSpaceMk_mvfderiv x).mdifferentiableAt (by simp)
  rw [covHessian_apply_section cov hh x hY a,
    covDerivCovector_apply_section cov hdh (hY.mdifferentiable (by simp) x) a]

theorem covDerivCovector_mvfderiv
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) (a b : TangentSpace I x) :
    covDerivCovector cov (mvfderiv I h) x a b = covHessian cov h x a b :=
  (covHessian_eq_covDerivCovector cov hh x a b).symm

/-- Symmetry of the covariant Hessian for a torsion-free tangent connection on smooth `h`. -/
theorem covHessian_symm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ht : cov.torsion = 0) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (a b : TangentSpace I x) :
    covHessian cov h x a b = covHessian cov h x b a := by
  have hM2 : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  rw [covHessian_apply_section cov hh x hY (X x), covHessian_apply_section cov hh x hX (Y x)]
  have hcomm := mvfderiv_mlieBracket (hh x) (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have htf := (cov.torsion_eq_zero_iff.mp ht) (hX.mdifferentiable (by simp) x)
    (hY.mdifferentiable (by simp) x)
  rw [← htf, map_sub] at hcomm
  linarith

theorem covHessian_add
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {h₁ h₂ : M → ℝ} (hh₁ : ContMDiff I 𝓘(ℝ) ∞ h₁) (hh₂ : ContMDiff I 𝓘(ℝ) ∞ h₂) (x : M) :
    covHessian cov (h₁ + h₂) x = covHessian cov h₁ x + covHessian cov h₂ x := by
  rw [covHessian_def, covHessian_def, covHessian_def]
  exact (CovariantDerivative.trivial (I := I) ℝ).secondCovariantDerivative_add cov
    (contMDiff_trivial_section hh₁) (contMDiff_trivial_section hh₂) x

theorem covHessian_const_smul
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (h : M → ℝ) (x : M) :
    covHessian cov (c • h) x = c • covHessian cov h x := by
  rw [covHessian_def, covHessian_def]
  exact (CovariantDerivative.trivial (I := I) ℝ).secondCovariantDerivative_const_smul cov c x

/-- Chain rule for the covariant Hessian (paper eq. 11z):
`\nabla_a \nabla_b (F \circ h) = F'(h) \nabla_a \nabla_b h + F''(h) (\nabla_a h)(\nabla_b h)`. -/
theorem covHessian_comp
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (x : M) (a b : TangentSpace I x) :
    covHessian cov (F ∘ h) x a b =
      deriv F (h x) * covHessian cov h x a b +
        deriv (deriv F) (h x) * mvfderiv I h x a * mvfderiv I h x b := by
  have hFh : ContMDiff I 𝓘(ℝ) ∞ (F ∘ h) := hF.contMDiff.comp hh
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  rw [covHessian_apply_section cov hFh x hY a, covHessian_apply_section cov hh x hY a]
  have hF1 : ContDiff ℝ ∞ (deriv F) := hF.iterate_deriv 1
  have hFh_diff : ∀ y, MDiffAt h y := fun y ↦ (hh y).mdifferentiableAt (by simp)
  have hF_diff : ∀ y, DifferentiableAt ℝ F (h y) := fun y ↦ hF.differentiable (by simp) _
  have hderiv_eq : (fun y ↦ mvfderiv I (F ∘ h) y (Y y)) =
      fun y ↦ deriv F (h y) * mvfderiv I h y (Y y) := funext fun y ↦ by
    rw [TauCeti.mvfderiv_scalar_comp (hFh_diff y) (hF_diff y), smul_apply, smul_eq_mul]
  have hdiff_dF : MDiffAt (fun y ↦ deriv F (h y)) x :=
    ((hF1.contMDiff.comp hh) x).mdifferentiableAt (by simp)
  have hdiff_dhY : MDiffAt (fun y ↦ mvfderiv I h y (Y y)) x := by
    have hh' : ContMDiff I 𝓘(ℝ, ℝ) ((∞ : ℕ∞ω) + 1) h := by simpa using hh
    have hdh := hh'.contMDiff_totalSpaceMk_mvfderiv
    have hsec : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
        (fun m ↦ (⟨m, mvfderiv I h m (Y m)⟩ : Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) x :=
      ((hdh x).mdifferentiableAt (by simp)).clm_bundle_apply (hY.mdifferentiable (by simp) x)
    simpa only [mdifferentiableAt_section (F := ℝ) (E := Bundle.Trivial M ℝ),
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply] using hsec
  rw [hderiv_eq, mvfderiv_fun_mul hdiff_dF hdiff_dhY,
    TauCeti.mvfderiv_scalar_comp (hFh_diff x) (hF_diff x)]
  have hcomp_dF : mvfderiv I (fun y ↦ deriv F (h y)) x a =
      deriv (deriv F) (h x) * mvfderiv I h x a := by
    change mvfderiv I ((deriv F) ∘ h) x a = _
    rw [TauCeti.mvfderiv_scalar_comp (hFh_diff x) (hF1.differentiable (by simp) _), smul_apply,
      smul_eq_mul]
  simp only [add_apply, smul_apply, smul_eq_mul, hcomp_dF]
  ring

/-- Metric d'Alembertian `\square h = g^{ij} \nabla_i \nabla_j h`. -/
def dAlembertian (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : M → ℝ) (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (covHessian cov h x)

theorem dAlembertian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (h : M → ℝ) (x : M) :
    dAlembertian g cov h x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (covHessian cov h x) := by rfl

/-- Chain rule for the d'Alembertian (paper eq. 12z):
`\square (F \circ h) = F'(h) \square h + F''(h) g^{ij} (\nabla_i h)(\nabla_j h)`. -/
theorem dAlembertian_comp (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    dAlembertian g cov (F ∘ h) x =
      deriv F (h x) * dAlembertian g cov h x +
        deriv (deriv F) (h x) * covectorInner g x (mvfderiv I h x) (mvfderiv I h x) := by
  have hhess : covHessian cov (F ∘ h) x =
      deriv F (h x) • covHessian cov h x +
        deriv (deriv F) (h x) •
          ((mvfderiv I h x).toLinearMap.smulRight (mvfderiv I h x).toLinearMap) := by
    ext a b
    rw [covHessian_comp cov hF hh x a b]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.smulRight_apply]
    change deriv F (h x) * covHessian cov h x a b +
        deriv (deriv F) (h x) * mvfderiv I h x a * mvfderiv I h x b =
      deriv F (h x) * covHessian cov h x a b +
        deriv (deriv F) (h x) * (mvfderiv I h x a * mvfderiv I h x b)
    ring
  rw [dAlembertian_def, hhess, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    ← dAlembertian_def, ← covectorInner_eq_metricTrace_smulRight]

end CovariantCalculus

/-! ### 2. Pseudo Generalized Ricci-Recurrent and GRW Torse-Forming Predicates -/

section CorePredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Pseudo generalized Ricci-recurrent spacetime `P(GR_n)`** (paper eqs. 1.7–1.8):
`u` is a smooth unit timelike vector field (`g(u, u) = -1`), `v` and `w` are non-zero 1-forms, `D`
is a symmetric trace-free `(0, 2)` tensor field satisfying `D(a, u) = 0`, and
`\nabla_i \mathrm{Ric}_{lk} = u_i \mathrm{Ric}_{lk} + v_i g_{lk} + w_i D_{lk}`. -/
structure IsPseudoGenRicciRecurrent
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x)
    (v w : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop where
  u_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M))
  u_unit_timelike : ∀ x : M, g x (u x) (u x) = -1
  v_ne_zero : ∃ x : M, v x ≠ 0
  w_ne_zero : ∃ x : M, w x ≠ 0
  D_symm : ∀ x : M, (D x).IsSymm
  D_trace_zero : ∀ x : M, (g x).toBilinForm.metricTrace (g.nondegenerate x) (D x) = 0
  D_ortho : ∀ (x : M) (a : TangentSpace I x), D x a (u x) = 0
  ricci_recurrence : ∀ (x : M) (l k i : TangentSpace I x),
    cov.derivRicciTensor x l k i =
      g x (u x) i * cov.ricciTensor x l k + v x i * g x l k + w x i * D x l k

theorem IsPseudoGenRicciRecurrent.isTimelikeVectorField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {u : Π x : M, TangentSpace I x}
    {v w : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    {D : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hP : IsPseudoGenRicciRecurrent g cov u v w D) :
    IsTimelikeVectorField g u :=
  (isTimelikeVectorField_iff g u).mpr ⟨hP.u_smooth, fun x ↦ by rw [hP.u_unit_timelike x]; norm_num⟩

/-- **GRW unit torse-forming velocity and Ricci eigenvector data** (paper Theorem A, eqs.
4.1–4.2): `u` is a smooth unit timelike vector field, `\varphi, \theta` are nowhere-vanishing
scalars, `\nabla_k u_i = \varphi (g_{ki} + u_k u_i)`, and `\mathrm{Ric}(a, u) = \theta u_a`. -/
structure IsGRWTorseFormingData
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (φ θ : M → ℝ) : Prop where
  u_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M))
  u_unit_timelike : ∀ x : M, g x (u x) (u x) = -1
  φ_ne_zero : ∀ x : M, φ x ≠ 0
  θ_ne_zero : ∀ x : M, θ x ≠ 0
  torse_forming : ∀ (x : M) (k i : TangentSpace I x),
    g x (cov u x k) i = φ x * (g x k i + g x (u x) k * g x (u x) i)
  ricci_eigen : ∀ (x : M) (a : TangentSpace I x),
    cov.ricciTensor x a (u x) = θ x * g x (u x) a

theorem IsGRWTorseFormingData.cov_apply
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {u : Π x : M, TangentSpace I x} {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) (x : M) (k : TangentSpace I x) :
    cov u x k = φ x • (k + g x (u x) k • u x) := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun i ↦ ?_
  change g x (cov u x k - φ x • (k + g x (u x) k • u x)) i = 0
  rw [map_sub, sub_apply, hG.torse_forming x k i, map_smul, map_add, map_smul, smul_apply,
    add_apply, smul_apply, smul_eq_mul, smul_eq_mul, g.apply_comm x (u x) k]
  ring

theorem IsGRWTorseFormingData.contMDiff_θ
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {u : Π x : M, TangentSpace I x} {φ θ : M → ℝ}
    (hG : IsGRWTorseFormingData g cov u φ θ) :
    ContMDiff I 𝓘(ℝ) ∞ θ := by
  have hθ_eq : θ = fun x ↦ -(cov.ricciTensor x (u x) (u x)) := by
    funext x; rw [hG.ricci_eigen x (u x), hG.u_unit_timelike x]; ring
  rw [hθ_eq]
  intro x
  exact (cov.contMDiffAt_ricciTensor_apply (hG.u_smooth x) (hG.u_smooth x)).neg

end CorePredicates

/-! ### 3. Perfect Fluid Spacetime and Einstein Field Equations (Eqs. 1.1–1.4) -/

section PerfectFluid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Perfect-fluid Ricci identity `\mathrm{Ric}_{lk} = \alpha g_{lk} + \beta u_l u_k` (eq. 1.1).
-/
def IsPerfectFluidRicci
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (α β : M → ℝ) : Prop :=
  ∀ (x : M) (l k : TangentSpace I x),
    cov.ricciTensor x l k = α x * g x l k + β x * (g x (u x) l * g x (u x) k)

theorem isPerfectFluidRicci_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (α β : M → ℝ) :
    IsPerfectFluidRicci g cov u α β ↔
      ∀ (x : M) (l k : TangentSpace I x),
        cov.ricciTensor x l k = α x * g x l k + β x * (g x (u x) l * g x (u x) k) := Iff.rfl

@[simp, grind =]
theorem isPerfectFluidRicci_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (α β : M → ℝ) :
    IsPerfectFluidRicci g cov u α β ↔
      ∀ (x : M) (l k : TangentSpace I x),
        cov.ricciTensor x l k = α x * g x l k + β x * (g x (u x) l * g x (u x) k) := Iff.rfl

/-- **Perfect fluid spacetime (PFS)** (paper eq. 1.1): `u` is a smooth unit timelike vector field,
`\alpha` and `\beta` are not simultaneously identically zero, and `IsPerfectFluidRicci` holds. -/
structure IsPerfectFluidSpacetime
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (u : Π x : M, TangentSpace I x) (α β : M → ℝ) : Prop where
  u_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, u x⟩ : TangentBundle I M))
  u_unit_timelike : ∀ x : M, g x (u x) (u x) = -1
  nonvanishing : ∃ x : M, α x ≠ 0 ∨ β x ≠ 0
  ricci_eq : IsPerfectFluidRicci g cov u α β

/-- Perfect fluid energy-momentum tensor `T_{lk} = (\sigma + p) u_l u_k + p g_{lk}` (eq. 1.2). -/
def perfectFluidEMT
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (σ p : M → ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (σ x + p x) • (g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap +
    p x • (g x).toBilinForm

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =]
theorem perfectFluidEMT_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (u : Π x : M, TangentSpace I x) (σ p : M → ℝ) (x : M) (l k : TangentSpace I x) :
    perfectFluidEMT g u σ p x l k =
      (σ x + p x) * (g x (u x) l * g x (u x) k) + p x * g x l k := by
  rw [perfectFluidEMT]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.smulRight_apply,
    ContinuousLinearMap.toBilinForm_apply]
  rfl

/-- Einstein's field equations without cosmological constant (eq. 1.3):
`\kappa T_{lk} - \mathrm{Ric}_{lk} + (\mathcal{R} / 2) g_{lk} = 0`. -/
def SatisfiesEinsteinFieldEqs
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (κ : ℝ) : Prop :=
  ∀ (x : M) (l k : TangentSpace I x),
    κ * T x l k - cov.ricciTensor x l k + (g.scalarCurvature cov x / 2) * g x l k = 0

/-- Stiff matter fluid epoch: `\sigma = p`. -/
def IsStiffMatterFluid (σ p : M → ℝ) : Prop := ∀ x : M, σ x = p x

/-- Dark energy epoch of the Universe: `\sigma + p = 0`. -/
def IsDarkEnergyEpoch (σ p : M → ℝ) : Prop := ∀ x : M, σ x + p x = 0

/-- Dust matter fluid epoch: `p = 0`. -/
def IsDustMatterFluid (p : M → ℝ) : Prop := ∀ x : M, p x = 0

/-- Radiation era: `\sigma = 3 p`. -/
def IsRadiationEra (σ p : M → ℝ) : Prop := ∀ x : M, σ x = 3 * p x

/-- Equivalence of Einstein's field equations for a perfect fluid EMT in 4 dimensions with
`Ric = \kappa (\sigma - p)/2 g + \kappa (\sigma + p) u^\flat \otimes u^\flat` (eq. 1.4). -/
theorem perfectFluid_efe_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (hdim : Module.finrank ℝ E = 4)
    {u : Π x : M, TangentSpace I x} (hu : ∀ x : M, g x (u x) (u x) = -1)
    (σ p : M → ℝ) (κ : ℝ) :
    SatisfiesEinsteinFieldEqs g cov (perfectFluidEMT g u σ p) κ ↔
      IsPerfectFluidRicci g cov u (fun x ↦ κ * ((σ x - p x) / 2)) (fun x ↦ κ * (σ x + p x)) := by
  have htr_uu (x : M) :
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) = -1 := by
    rw [← covectorInner_eq_metricTrace_smulRight, covectorInner_flat_flat, hu x]
  have htr_g (x : M) : (g x).toBilinForm.metricTrace (g.nondegenerate x) (g x).toBilinForm = 4 := by
    rw [LinearMap.BilinForm.metricTrace_self]
    have hf4 : Module.finrank ℝ (TangentSpace I x) = 4 := hdim
    exact_mod_cast hf4
  constructor
  · intro hEFE x l k
    have hric_eq : cov.ricciTensor x =
        (κ * p x + g.scalarCurvature cov x / 2) • (g x).toBilinForm +
          (κ * (σ x + p x)) •
            ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) := by
      ext a b
      have hab := hEFE x a b
      rw [perfectFluidEMT_apply] at hab
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.smulRight_apply,
        ContinuousLinearMap.toBilinForm_apply]
      change cov.ricciTensor x a b = (κ * p x + g.scalarCurvature cov x / 2) * g x a b +
        κ * (σ x + p x) * (g x (u x) a * g x (u x) b)
      linarith
    have hscal := congrArg (fun B ↦ (g x).toBilinForm.metricTrace (g.nondegenerate x) B) hric_eq
    rw [← g.scalarCurvature_def cov x, LinearMap.BilinForm.metricTrace_add,
      LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
      htr_g x, htr_uu x] at hscal
    have hR : g.scalarCurvature cov x = κ * (σ x - 3 * p x) := by linarith
    have hlk := hEFE x l k
    rw [perfectFluidEMT_apply, hR] at hlk
    linarith
  · intro hRic x l k
    have hric_eq : cov.ricciTensor x =
        (κ * ((σ x - p x) / 2)) • (g x).toBilinForm +
          (κ * (σ x + p x)) •
            ((g x (u x)).toLinearMap.smulRight (g x (u x)).toLinearMap) := by
      ext a b
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.smulRight_apply,
        ContinuousLinearMap.toBilinForm_apply]
      exact hRic x a b
    have hscal : g.scalarCurvature cov x = κ * (σ x - 3 * p x) := by
      rw [g.scalarCurvature_def, hric_eq, LinearMap.BilinForm.metricTrace_add,
        LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
        htr_g x, htr_uu x]
      ring
    rw [hRic x l k, hscal, perfectFluidEMT_apply]
    ring

end PerfectFluid

/-! ### 4. Riemann Compatibility and Weyl Compatibility (Definition 1, Eq. 4.14) -/

section Compatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Riemann compatibility** of a vector `v : T_x M` (Mantica–Molinari):
`\sum_{\mathrm{cyc}(a, b, c)} g(v, a) R(b, c, d, v) = 0`. -/
def IsRiemannCompatible
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (v : TangentSpace I x) : Prop :=
  ∀ a b c d : TangentSpace I x,
    g x v a * g.indefiniteRiemannTensor cov x b c d v +
      g x v b * g.indefiniteRiemannTensor cov x c a d v +
      g x v c * g.indefiniteRiemannTensor cov x a b d v = 0

/-- **Weyl compatibility** of a vector `v : T_x M` (Mantica–Molinari):
`\sum_{\mathrm{cyc}(a, b, c)} g(v, a) W(b, c, d, v) = 0`. -/
def IsWeylCompatible
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (v : TangentSpace I x) : Prop :=
  ∀ a b c d : TangentSpace I x,
    g x v a * g.indefiniteWeylTensor cov x b c d v +
      g x v b * g.indefiniteWeylTensor cov x c a d v +
      g x v c * g.indefiniteWeylTensor cov x a b d v = 0

/-- **Ricci compatibility condition** (paper eq. 4.14):
`v_a \mathrm{Ric}(v, b) - v_b \mathrm{Ric}(v, a) = 0`. -/
def SatisfiesRicciCompatibility
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (v : TangentSpace I x) : Prop :=
  ∀ a b : TangentSpace I x, g x v a * cov.ricciTensor x v b - g x v b * cov.ricciTensor x v a = 0

private lemma cyclic_kulkarniNomizu_schouten_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v a b c d : TangentSpace I x) :
    let P := g.indefiniteSchoutenTensor cov x
    let S := fun p q : TangentSpace I x ↦
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (g x v p * cov.ricciTensor x v q - g x v q * cov.ricciTensor x v p)
    g x v a * LinearMap.BilinForm.kulkarniNomizu P (g x).toBilinForm b c d v +
      g x v b * LinearMap.BilinForm.kulkarniNomizu P (g x).toBilinForm c a d v +
      g x v c * LinearMap.BilinForm.kulkarniNomizu P (g x).toBilinForm a b d v =
      S a b * g x c d + S b c * g x a d + S c a * g x b d := by
  have hP (p q : TangentSpace I x) :
      g x v p * g.indefiniteSchoutenTensor cov x q v -
        g x v q * g.indefiniteSchoutenTensor cov x p v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (g x v p * cov.ricciTensor x v q - g x v q * cov.ricciTensor x v p) := by
    simp only [indefiniteSchoutenTensor_apply, hcov.ricciTensor_comm ht x q v,
      hcov.ricciTensor_comm ht x p v, g.apply_comm x q v, g.apply_comm x p v]
    ring
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
  have h1 := hP a b
  have h2 := hP b c
  have h3 := hP c a
  rw [g.apply_comm x b v, g.apply_comm x c v, g.apply_comm x a v]
  linear_combination g x c d * h1 + g x a d * h2 + g x b d * h3

private lemma cyclic_ricci_trace
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v a b : TangentSpace I x) :
    let base := Module.finBasis ℝ (TangentSpace I x)
    let dual := (g x).toBilinForm.dualBasis (g.nondegenerate x) base
    ∑ i, (g x v a * g.indefiniteRiemannTensor cov x b (dual i) (base i) v +
      g x v b * g.indefiniteRiemannTensor cov x (dual i) a (base i) v +
      g x v (dual i) * g.indefiniteRiemannTensor cov x a b (base i) v) =
      g x v a * cov.ricciTensor x v b - g x v b * cov.ricciTensor x v a := by
  intro base dual
  have h1 : ∑ i, g.indefiniteRiemannTensor cov x b (dual i) (base i) v = cov.ricciTensor x v b := by
    rw [hcov.ricciTensor_comm ht x v b, g.ricciTensor_eq_ricciContract cov x,
      (g x).toBilinForm.ricciContract_apply (g.nondegenerate x) _ base b v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [indefiniteRiemannTensor_apply]
    rw [cov.curvatureTensor_antisymm x b (dual i), LinearMap.neg_apply, map_neg, neg_apply,
      hcov.apply_curvatureTensor_eq_neg x (dual i) b (base i) v, g.apply_comm x (base i)]
    ring
  have h2 :
      ∑ i, g.indefiniteRiemannTensor cov x (dual i) a (base i) v = -cov.ricciTensor x v a := by
    rw [hcov.ricciTensor_comm ht x v a, g.ricciTensor_eq_ricciContract cov x,
      (g x).toBilinForm.ricciContract_apply (g.nondegenerate x) _ base a v,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [indefiniteRiemannTensor_apply]
    rw [hcov.apply_curvatureTensor_eq_neg x (dual i) a (base i) v, g.apply_comm x (base i)]
  have hv_sum : ∑ i, g x v (dual i) • base i = v := by
    have hdd : (g x).toBilinForm.dualBasis (g.nondegenerate x) dual = base :=
      LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) base
    have hrepr := LinearMap.BilinForm.sum_apply_smul_dualBasis (g.nondegenerate x) dual v
    simpa only [hdd, ContinuousLinearMap.toBilinForm_apply] using hrepr
  have h3 : ∑ i, g x v (dual i) * g.indefiniteRiemannTensor cov x a b (base i) v = 0 := by
    have hlin : (∑ i, g x v (dual i) * g.indefiniteRiemannTensor cov x a b (base i) v) =
        g.indefiniteRiemannTensor cov x a b (∑ i, g x v (dual i) • base i) v := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hlin, hv_sum, indefiniteRiemannTensor_apply]
    linarith [hcov.apply_curvatureTensor_eq_neg x a b v v,
      g.apply_comm x v (cov.curvatureTensor x a b v)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
  ring

/-- **Mantica–Molinari compatibility equivalence** (paper Definition 1, eq. 4.14): away from
dimension `2`, a tangent vector `v` is Riemann compatible if and only if it is Weyl compatible
and satisfies `v_a \mathrm{Ric}(v, b) - v_b \mathrm{Ric}(v, a) = 0`. -/
theorem isRiemannCompatible_iff_isWeylCompatible_and_ricciCompat
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) (v : TangentSpace I x) :
    IsRiemannCompatible g cov x v ↔
      IsWeylCompatible g cov x v ∧ SatisfiesRicciCompatibility g cov x v := by
  have hn2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hn)
  have mkK := fun a b c d : TangentSpace I x ↦
    congrArg (fun r ↦ ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) * r)
      (cyclic_kulkarniNomizu_schouten_eq g cov hcov ht x v a b c d)
  constructor
  · intro hR
    have hric : SatisfiesRicciCompatibility g cov x v := fun a b ↦ by
      let base := Module.finBasis ℝ (TangentSpace I x)
      let dual := (g x).toBilinForm.dualBasis (g.nondegenerate x) base
      rw [← cyclic_ricci_trace g cov hcov ht x v a b]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact hR a b (dual i) (base i)
    refine ⟨fun a b c d ↦ ?_, hric⟩
    have hRm := hR a b c d
    have hK := mkK a b c d
    dsimp only at hK
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul] at hK
    have hab := hric a b; have hbc := hric b c; have hca := hric c a
    simp only [indefiniteWeylTensor_apply]
    refine mul_left_cancel₀ hn2 ?_
    rw [mul_zero]
    linear_combination ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) * hRm - hK -
      g x c d * hab - g x a d * hbc - g x b d * hca
  · rintro ⟨hW, hric⟩ a b c d
    have hWc := hW a b c d
    have hK := mkK a b c d
    dsimp only at hK
    simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul] at hK
    have hab := hric a b; have hbc := hric b c; have hca := hric c a
    simp only [indefiniteWeylTensor_apply] at hWc
    refine mul_left_cancel₀ hn2 ?_
    rw [mul_zero]
    linear_combination ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) * hWc + hK +
      g x c d * hab + g x a d * hbc + g x b d * hca

end Compatibility

/-! ### 5. Kinematic Tensors and Static Spacetimes (Eqs. 5.7–5.10, c5) -/

section Kinematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Parallel vector field: `\nabla u = 0`. -/
def IsParallelVectorField
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), cov u x v = 0

/-- Conservative vector field: its metric-dual 1-form is closed,
`g(\nabla_a u, b) = g(\nabla_b u, a)`. -/
def IsConservativeVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ (x : M) (a b : TangentSpace I x), g x (cov u x a) b = g x (cov u x b) a

/-- Acceleration vector field `\dot{u} = \nabla_u u`. -/
def accelVec
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  cov u x (u x)

theorem accelVec_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) :
    accelVec cov u x = cov u x (u x) := by rfl

/-- Acceleration-free vector field: `\dot{u} = 0`. -/
def IsAccelFree
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, accelVec cov u x = 0

/-- Vorticity `(0, 2)` tensor `\mu_{lk}` of a velocity vector field `u` (paper eq. c5 with
`u_k` correcting the typo `a_k`):
`\mu_{lk} = (1/2) (\nabla_l u_k - \nabla_k u_l) + (1/2) (u_l \dot{u}_k - u_k \dot{u}_l)`. -/
def vorticityForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun l k ↦ (1 / 2 : ℝ) * (g x (cov u x l) k - g x (cov u x k) l) +
      (1 / 2 : ℝ) * (g x (u x) l * g x (accelVec cov u x) k -
        g x (u x) k * g x (accelVec cov u x) l))
    (fun l₁ l₂ k ↦ by simp only [map_add, add_apply]; ring)
    (fun c l k ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)
    (fun l k₁ k₂ ↦ by simp only [map_add, add_apply]; ring)
    (fun c l k ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; ring)

@[simp, grind =]
theorem vorticityForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) (l k : TangentSpace I x) :
    vorticityForm g cov u x l k =
      (1 / 2 : ℝ) * (g x (cov u x l) k - g x (cov u x k) l) +
        (1 / 2 : ℝ) * (g x (u x) l * g x (accelVec cov u x) k -
          g x (u x) k * g x (accelVec cov u x) l) := by rfl

/-- Vorticity-free vector field: `\mu = 0`. -/
def IsVorticityFree
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, vorticityForm g cov u x = 0

/-- Shear `(0, 2)` tensor `\sigma_{kj}` from the kinematic decomposition (eq. 5.10):
`\sigma_{kj} = \nabla_k u_j - (\mathrm{div}\, u / (n - 1))(g_{kj} + u_k u_j) + u_k \dot{u}_j
- \mu_{kj}`. -/
def shearForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun k j ↦ g x (cov u x k) j -
      (TauCeti.Manifold.divVec cov u x /
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) *
        (g x k j + g x (u x) k * g x (u x) j) +
      g x (u x) k * g x (accelVec cov u x) j - vorticityForm g cov u x k j)
    (fun k₁ k₂ j ↦ by simp only [map_add, add_apply, LinearMap.add_apply]; ring)
    (fun c k j ↦ by simp only [map_smul, smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun k j₁ j₂ ↦ by simp only [map_add]; ring)
    (fun c k j ↦ by simp only [map_smul, smul_eq_mul]; ring)

@[simp, grind =]
theorem shearForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) (x : M) (k j : TangentSpace I x) :
    shearForm g cov u x k j =
      g x (cov u x k) j -
        (TauCeti.Manifold.divVec cov u x /
          ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) *
          (g x k j + g x (u x) k * g x (u x) j) +
        g x (u x) k * g x (accelVec cov u x) j - vorticityForm g cov u x k j := by rfl

/-- Shear-free vector field: `\sigma = 0`. -/
def IsShearFree
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, shearForm g cov u x = 0

/-- Hypersurface-orthogonality / irrotationality of `u`: `u^\flat \wedge d u^\flat = 0`. -/
def IsIrrotational
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  ∀ (x : M) (a b c : TangentSpace I x),
    g x (u x) a * (g x (cov u x b) c - g x (cov u x c) b) +
      g x (u x) b * (g x (cov u x c) a - g x (cov u x a) c) +
      g x (u x) c * (g x (cov u x a) b - g x (cov u x b) a) = 0

/-- **Static spacetime** (paper Sec. 4): `u` is a smooth timelike Killing vector field that is
irrotational. -/
def IsStaticSpacetime
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (u : Π x : M, TangentSpace I x) : Prop :=
  IsTimelikeVectorField g u ∧ g.IsKillingField cov u ∧ IsIrrotational g cov u

/-- A parallel vector field is conservative, acceleration-free, divergence-free, vorticity-free,
shear-free, Killing, and irrotational. -/
theorem IsParallelVectorField.kinematics
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {u : Π x : M, TangentSpace I x} (hpar : IsParallelVectorField cov u) :
    IsConservativeVectorField g cov u ∧ IsAccelFree cov u ∧
      (∀ x, TauCeti.Manifold.divVec cov u x = 0) ∧
      IsVorticityFree g cov u ∧ IsShearFree g cov u ∧
      g.IsKillingField cov u ∧ IsIrrotational g cov u := by
  have hcov0 : ∀ x : M, cov u x = 0 := fun x ↦ ContinuousLinearMap.ext (hpar x)
  have hacc : IsAccelFree cov u := fun x ↦ hpar x (u x)
  have hdiv : ∀ x, TauCeti.Manifold.divVec cov u x = 0 := fun x ↦ by
    rw [TauCeti.Manifold.divVec_def, hcov0 x]; simp
  have hvort : IsVorticityFree g cov u := fun x ↦ by
    ext l k; simp [hpar x, hacc x]
  refine ⟨fun x a b ↦ by simp [hpar x], hacc, hdiv, hvort, ?_, ?_, ?_⟩
  · intro x; ext k j; simp [hpar x, hdiv x, hacc x, hvort x]
  · rw [g.isKillingField_iff_apply]; intro x a b; simp [hpar x]
  · intro x a b c; simp [hpar x]

end Kinematics

/-! ### 6. Modified `f(\mathcal{R})` Gravity, Energy Conditions, and `tanh` Model (Sec. 5) -/

section FOfRGravity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Field equations of `f(\mathcal{R})` gravity with coupling constant `coeff` (`\kappa^2` in eq.
36, `\kappa` in eq. d1):
`f'(\mathcal{R}) \mathrm{Ric}_{lk} - (f(\mathcal{R})/2) g_{lk} + (g_{lk} \square
- \nabla_l \nabla_k)(f'(\mathcal{R})) = \mathrm{coeff}\, T_{lk}`. -/
def SatisfiesFOfRGravity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (coeff : ℝ) : Prop :=
  ∀ (x : M) (l k : TangentSpace I x),
    let R := g.scalarCurvature cov
    deriv F (R x) * cov.ricciTensor x l k - (F (R x) / 2) * g x l k +
      dAlembertian g cov (fun y ↦ deriv F (R y)) x * g x l k -
      covHessian cov (fun y ↦ deriv F (R y)) x l k = coeff * T x l k

/-- Geometric curvature energy-momentum tensor `T^{(curve)}_{lk}` (paper eq. 40, generalized to
coupling `coeff`). -/
def fOfRCurvatureEMT
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (coeff : ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let R := g.scalarCurvature cov
  coeff⁻¹ • (((F (R x) - R x * deriv F (R x)) / 2) • (g x).toBilinForm +
    covHessian cov (fun y ↦ deriv F (R y)) x -
    dAlembertian g cov (fun y ↦ deriv F (R y)) x • (g x).toBilinForm)

@[simp, grind =]
theorem fOfRCurvatureEMT_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (coeff : ℝ) (x : M) (l k : TangentSpace I x) :
    fOfRCurvatureEMT g cov F coeff x l k =
      coeff⁻¹ * (((F (g.scalarCurvature cov x) -
          g.scalarCurvature cov x * deriv F (g.scalarCurvature cov x)) / 2) * g x l k +
        covHessian cov (fun y ↦ deriv F (g.scalarCurvature cov y)) x l k -
        dAlembertian g cov (fun y ↦ deriv F (g.scalarCurvature cov y)) x * g x l k) := by
  rw [fOfRCurvatureEMT]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply]

/-- Effective energy-momentum tensor `T^{(eff)} = T + T^{(curve)}` (paper eq. 39). -/
def fOfREffectiveEMT
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (coeff : ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  T x + fOfRCurvatureEMT g cov F coeff x

@[simp, grind =]
theorem fOfREffectiveEMT_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (F : ℝ → ℝ) (T : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (coeff : ℝ) (x : M) (l k : TangentSpace I x) :
    fOfREffectiveEMT g cov F T coeff x l k = T x l k + fOfRCurvatureEMT g cov F coeff x l k := by
  rfl

/-- Scalar Null Energy Condition (NEC): `\sigma + p \ge 0`. -/
def SatisfiesNECScalar (σ p : ℝ) : Prop := 0 ≤ σ + p

/-- Scalar Trace Energy Condition (TEC): `\sigma - 3 p \ge 0`. -/
def SatisfiesTECScalar (σ p : ℝ) : Prop := 0 ≤ σ - 3 * p

/-- Scalar Strong Energy Condition (SEC): `\sigma + p \ge 0` and `\sigma + 3 p \ge 0`. -/
def SatisfiesSECScalar (σ p : ℝ) : Prop := 0 ≤ σ + p ∧ 0 ≤ σ + 3 * p

/-- Scalar Dominant Energy Condition (DEC): `\sigma - p \ge 0`, `\sigma + p \ge 0`, `\sigma \ge 0`.
-/
def SatisfiesDECScalar (σ p : ℝ) : Prop := 0 ≤ σ - p ∧ 0 ≤ σ + p ∧ 0 ≤ σ

/-- Scalar Weak Energy Condition (WEC): `\sigma + p \ge 0` and `\sigma \ge 0`. -/
def SatisfiesWECScalar (σ p : ℝ) : Prop := 0 ≤ σ + p ∧ 0 ≤ σ

/-- Pointwise NEC on `M`. -/
def SatisfiesNEC (σ p : M → ℝ) : Prop := ∀ x : M, SatisfiesNECScalar (σ x) (p x)

/-- Pointwise TEC on `M`. -/
def SatisfiesTEC (σ p : M → ℝ) : Prop := ∀ x : M, SatisfiesTECScalar (σ x) (p x)

/-- Pointwise SEC on `M`. -/
def SatisfiesSEC (σ p : M → ℝ) : Prop := ∀ x : M, SatisfiesSECScalar (σ x) (p x)

/-- Pointwise DEC on `M`. -/
def SatisfiesDEC (σ p : M → ℝ) : Prop := ∀ x : M, SatisfiesDECScalar (σ x) (p x)

/-- Pointwise WEC on `M`. -/
def SatisfiesWEC (σ p : M → ℝ) : Prop := ∀ x : M, SatisfiesWECScalar (σ x) (p x)

end FOfRGravity

section TanhModel

/-- Tsujikawa hyperbolic-tangent `f(\mathcal{R})` gravity model (paper Subsec. 5.1):
`f(R) = R - \mu R_c \tanh(R / R_c)`. -/
def tanhGravityModel (μ Rc R : ℝ) : ℝ := R - μ * Rc * Real.tanh (R / Rc)

theorem tanhGravityModel_def (μ Rc R : ℝ) :
    tanhGravityModel μ Rc R = R - μ * Rc * Real.tanh (R / Rc) := by rfl

theorem contDiff_tanhGravityModel (μ Rc : ℝ) : ContDiff ℝ ∞ (tanhGravityModel μ Rc) := by
  unfold tanhGravityModel
  exact contDiff_id.sub (contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_id.div_const Rc)))

private lemma hasDerivAt_tanh_div (Rc R : ℝ) :
    HasDerivAt (fun x ↦ Real.tanh (x / Rc))
      ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc)) R := by
  have hg : HasDerivAt (fun x : ℝ ↦ x / Rc) (1 / Rc) R := (hasDerivAt_id' R).div_const Rc
  have hf : HasDerivAt Real.tanh (1 / Real.cosh (R / Rc) ^ 2) (R / Rc) :=
    Real.hasDerivAt_tanh (R / Rc)
  exact hf.comp R hg

theorem deriv_tanhGravityModel (μ Rc : ℝ) (hRc : Rc ≠ 0) (R : ℝ) :
    deriv (tanhGravityModel μ Rc) R = 1 - μ * (1 - Real.tanh (R / Rc) ^ 2) := by
  have ht := hasDerivAt_tanh_div Rc R
  have hm : HasDerivAt (tanhGravityModel μ Rc)
      (1 - (μ * Rc) * ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc))) R :=
    (hasDerivAt_id R).sub (ht.const_mul (μ * Rc))
  rw [hm.deriv, ← Real.one_sub_tanh_sq (R / Rc)]
  field_simp [hRc]

theorem deriv_deriv_tanhGravityModel (μ Rc : ℝ) (hRc : Rc ≠ 0) (R : ℝ) :
    deriv (deriv (tanhGravityModel μ Rc)) R =
      (2 * μ * Real.tanh (R / Rc) * (1 - Real.tanh (R / Rc) ^ 2)) / Rc := by
  have heq : deriv (tanhGravityModel μ Rc) = fun x ↦ 1 - μ * (1 - Real.tanh (x / Rc) ^ 2) :=
    funext (deriv_tanhGravityModel μ Rc hRc)
  rw [heq]
  have ht := hasDerivAt_tanh_div Rc R
  have hsq : HasDerivAt (fun x ↦ Real.tanh (x / Rc) ^ 2)
      (2 * Real.tanh (R / Rc) * ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc))) R :=
    (ht.fun_pow' 2).congr_deriv (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.pred_succ,
        Nat.sub_self, Nat.sub_zero, pow_zero, pow_one]
      ring)
  have hfull : HasDerivAt (fun x ↦ 1 - μ * (1 - Real.tanh (x / Rc) ^ 2))
      (0 - μ * (0 - (2 * Real.tanh (R / Rc) * ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc))))) R :=
    (hasDerivAt_const R 1).sub (((hasDerivAt_const R 1).sub hsq).const_mul μ)
  rw [hfull.deriv, ← Real.one_sub_tanh_sq (R / Rc)]
  field_simp [hRc]
  ring

/-- For `Rc ≠ 0` and `μ < 1`, the first derivative `f'(R)` of `tanhGravityModel μ Rc` is
strictly positive everywhere. -/
theorem deriv_tanhGravityModel_pos {μ Rc R : ℝ} (hRc : Rc ≠ 0) (hμ : μ < 1) :
    0 < deriv (tanhGravityModel μ Rc) R := by
  rw [deriv_tanhGravityModel μ Rc hRc]
  have ht1 : Real.tanh (R / Rc) ^ 2 < 1 := by
    have hlt := Real.abs_tanh_lt_one (R / Rc)
    rw [abs_lt] at hlt; nlinarith
  have h1t_pos : 0 < 1 - Real.tanh (R / Rc) ^ 2 := sub_pos.mpr ht1
  nlinarith [sq_nonneg (Real.tanh (R / Rc))]

/-- For `μ > 0`, `Rc > 0`, and `R > 0`, the second derivative `f''(R)` of `tanhGravityModel μ Rc`
is strictly positive. -/
theorem deriv_deriv_tanhGravityModel_pos {μ Rc R : ℝ} (hμ : 0 < μ) (hRc : 0 < Rc) (hR : 0 < R) :
    0 < deriv (deriv (tanhGravityModel μ Rc)) R := by
  rw [deriv_deriv_tanhGravityModel μ Rc hRc.ne']
  have ht_pos : 0 < Real.tanh (R / Rc) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (div_pos hR hRc)) (Real.cosh_pos _)
  have h1t_pos : 0 < 1 - Real.tanh (R / Rc) ^ 2 := by
    have hlt := Real.abs_tanh_lt_one (R / Rc)
    rw [abs_lt] at hlt; nlinarith
  exact div_pos (mul_pos (mul_pos (mul_pos two_pos hμ) ht_pos) h1t_pos) hRc

theorem deriv_deriv_deriv_tanhGravityModel (μ Rc : ℝ) (hRc : Rc ≠ 0) (R : ℝ) :
    deriv (deriv (deriv (tanhGravityModel μ Rc))) R =
      2 * μ * (1 - Real.tanh (R / Rc) ^ 2) ^ 2 / Rc ^ 2 -
        4 * μ * Real.tanh (R / Rc) ^ 2 * (1 - Real.tanh (R / Rc) ^ 2) / Rc ^ 2 := by
  have heq : deriv (deriv (tanhGravityModel μ Rc)) =
      fun x ↦ (2 * μ / Rc) * (Real.tanh (x / Rc) * (1 - Real.tanh (x / Rc) ^ 2)) := by
    funext x; rw [deriv_deriv_tanhGravityModel μ Rc hRc x]; ring
  rw [heq]
  have ht := hasDerivAt_tanh_div Rc R
  have hsq : HasDerivAt (fun x ↦ Real.tanh (x / Rc) ^ 2)
      (2 * Real.tanh (R / Rc) * ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc))) R :=
    (ht.fun_pow' 2).congr_deriv (by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.pred_succ,
        Nat.sub_self, Nat.sub_zero, pow_zero, pow_one]
      ring)
  have hprod := ht.mul ((hasDerivAt_const R 1).sub hsq)
  have hfull : HasDerivAt (fun x ↦ (2 * μ / Rc) * (Real.tanh (x / Rc) *
      (1 - Real.tanh (x / Rc) ^ 2)))
      ((2 * μ / Rc) * ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc) * (1 - Real.tanh (R / Rc) ^ 2) +
        Real.tanh (R / Rc) * (0 - 2 * Real.tanh (R / Rc) *
          ((1 / Real.cosh (R / Rc) ^ 2) * (1 / Rc))))) R :=
    hprod.const_mul (2 * μ / Rc)
  rw [hfull.deriv, ← Real.one_sub_tanh_sq (R / Rc)]
  field_simp [hRc]
  ring

end TanhModel

end

end Papers.arxiv_2406_16113
