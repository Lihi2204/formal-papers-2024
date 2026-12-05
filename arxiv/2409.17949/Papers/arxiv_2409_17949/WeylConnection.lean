module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso García-Parrado, "The
   $\mathcal{C}$-connection and the 4-dimensional Einstein spaces", arXiv:2409.17949,
   https://arxiv.org/abs/2409.17949, DOI: https://doi.org/10.1016/j.geomphys.2025.105419.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import PaperLib.Geometry.PseudoRiemannian.Conformal.LorentzianProduct

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Preliminaries, the Weyl-Cotton 1-Form, Scalar Conformal Differentiation, and the C-Connection

Formalization of Section 2, the Section 3 Weyl-Cotton 1-form $\Lambda_d$ and its conformal shift
law, Subsection 3.1 (scalar conformal pseudo-differential $D^s_a$), and Subsection 3.3 (the
conformally invariant $\mathcal{C}$-connection) of Alfonso García-Parrado,
*The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces* (`arXiv:2409.17949v1`).

1. **Geometric preliminaries**: signature invariance under positive
   conformal rescaling $g = \Theta^2 g_0$, the contravariant inverse metric `inverseMetricBilin`
   and its $\Theta^{-2}$ scaling law, sign bridges `paperCurvatureEndo`, `paperWeylEndo`, and
   `paperWeylTensor` matching $(\nabla_a \nabla_b - \nabla_b \nabla_a) \alpha_c = R_{a b c}{}^d
   \alpha_d$, Ricci/Schouten trace bridges, and connection transition tensors via
   `CovariantDerivative.difference`.
2. **Weyl nondegeneracy and $\Lambda_d$**: `IsWeylNondegenerate` ($C_{a b c d} C^{a b c d} \neq
0$) with
   four-dimensional Lorentzian Einstein and non-Einstein witnesses on
   $\mathrm{AdS}_2 \times \mathbb{H}^2$, the basis-free 3-fold `metricTrace` concomitant 1-form
   `lambdaForm`, and the 4D shift law $\Upsilon_a = \Lambda_a - \tilde{\Lambda}_a$.
3. **Scalar conformal pseudo-differential**:
   `IsConformallyCovariantScalar`, `conformalScalarDiff`, conformal covariance of $D^s_a$ in
   dimension four (`conformalScalarDiff_conformalScale`), and the generalized Leibniz rule.
4. **The $\mathcal{C}$-connection**: the bundled torsion-free Weyl
   connection `cConnection`, its transition tensor and curvature expansion, conformal invariance
   $\tilde{\mathcal{C}} = \mathcal{C}$ in dimension four (`cConnection_conformalScale`), and
   conformal invariance of its curvature and Ricci tensors.

## Main declarations

- `difference_self`, `difference_symm`, `difference_trans`.
- `signature_conformalScale`, `signature_eq_of_areConformallyRelated`,
  `inverseMetricBilin`, `inverseMetricBilin_conformalScale`,
  `paperCurvatureEndo`, `hom_hom_trivial_sub_swap_eq_paperCurvatureEndo`,
  `trace_paperCurvatureEndo_eq_ricciTensor`, `schoutenTensor_four_apply`, `paperWeylEndo`,
  `paperWeylTensor`, `paperWeylEndo_eq_paperCurvatureEndo_sub`, `paperWeylEndo_conformalScale`,
  `paperWeylTensor_conformalScale`, `difference_leviCivitaConnection_conformalScale`.
- `IsWeylNondegenerate`,
  `isWeylNondegenerate_conformalScale_iff`,
  `isWeylNondegenerate_ads2H2Metric_one_one`,
  `isWeylNondegenerate_ads2H2Metric_two_one`, `weylCottonForm`, `lambdaForm`,
  `lambdaForm_eq_paperWeylTensor_sum`, `lambdaForm_eq_cottonTensor_sum`, `contMDiff_lambdaForm`,
  `logDerivForm_eq_lambdaForm_sub`.
- `IsConformallyCovariantScalar`,
  `isConformallyCovariantScalar_weylScalar`, `conformalScalarDiff`,
  `conformalScalarDiff_conformalScale`, `conformalScalarDiff_mul`.
- `cConnection`,
  `difference_cConnection_leviCivitaConnection`, `paperCurvatureEndo_cConnection`,
  `difference_cConnection_conformalScale`, `cConnection_conformalScale`,
  `curvatureTensor_cConnection_conformalScale`, `paperCurvatureEndo_cConnection_conformalScale`,
  `ricciTensor_cConnection_conformalScale`.

## Source correspondence

`main.tex` (`arXiv:2409.17949v1`):
- `\label{sec:preliminaries}`,
  `\label{eq:unphysicaltophysical-upstairs}`: `signature_conformalScale`,
  `signature_eq_of_areConformallyRelated`, `inverseMetricBilin`, `inverseMetricBilin_apply_left`,
  `inverseMetricBilin_conformalScale`.
- `\label{eq:define-riemann}`, `\label{eq:weylunphys-cov-to-weylphys}`: `paperCurvatureEndo`,
  `hom_hom_trivial_sub_swap_eq_paperCurvatureEndo`, `trace_paperCurvatureEndo_eq_ricciTensor`,
  `schoutenTensor_four_apply`, `paperWeylEndo`, `paperWeylTensor`,
  `paperWeylEndo_eq_paperCurvatureEndo_sub`, `paperWeylEndo_conformalScale`,
  `paperWeylTensor_conformalScale`, `weylQuadScalar_paperWeylTensor`.
- `\label{eq:define-connection-tensor}`, `\label{eq:define-upsilon}`:
  `difference_trans`, `difference_symm`,
  `difference_leviCivitaConnection_conformalScale`.
- `\label{def:conf-metric-concomitant}`, `\label{lemm:lambda-upsilon}`:
  `IsWeylNondegenerate`, `lambdaForm`, `lambdaForm_eq_paperWeylTensor_sum`,
  `lambdaForm_eq_cottonTensor_sum`, `logDerivForm_eq_lambdaForm_sub`,
  `IsConformallyCovariantScalar`.
- `\label{subsec:conf-diff-scalars}`,
  `\label{eq:leibnitz}`: `mvfderiv_zpow_mul`, `conformalScalarDiff`,
  `conformalScalarDiff_conformalScale`, `conformalScalarDiff_of_isConformallyCovariantScalar`,
  `conformalScalarDiff_add`, `conformalScalarDiff_smul`, `conformalScalarDiff_mul`.
- `\label{subsec:C-connection}`,
  `\label{theo:c-connection-conf-invariant}`: `cConnection`,
  `difference_cConnection_leviCivitaConnection`, `curvatureTensor_cConnection`,
  `paperCurvatureEndo_cConnection`, `difference_cConnection_conformalScale`,
  `cConnection_conformalScale`, `curvatureTensor_cConnection_conformalScale`,
  `paperCurvatureEndo_cConnection_conformalScale`, `ricciTensor_cConnection_conformalScale`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Lorentzian Manifold
open Riemannian.Tensor Set TauCeti.Manifold ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_17949

noncomputable section

/-! ### 1. Transition Tensor Cocycle and Metric Trace Pairing -/

section DifferenceCocycle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]

/-- The transition tensor between a covariant derivative and itself vanishes. -/
@[simp] theorem difference_self (cov : CovariantDerivative I F V) (x : M) :
    cov.difference cov x = 0 := by
  ext w v; simp

/-- Antisymmetry of `CovariantDerivative.difference`: `Γ[∇₂, ∇₁] = -Γ[∇₁, ∇₂]`. -/
theorem difference_symm (cov₁ cov₂ : CovariantDerivative I F V) (x : M) :
    cov₂.difference cov₁ x = -cov₁.difference cov₂ x := by
  ext w v; simp only [difference_apply_eq_extend, _root_.neg_apply, _root_.sub_apply]; abel

/-- Cocycle identity for `CovariantDerivative.difference`: `Γ[∇₁, ∇₃] = Γ[∇₁, ∇₂] + Γ[∇₂, ∇₃]`. -/
theorem difference_trans (cov₁ cov₂ cov₃ : CovariantDerivative I F V) (x : M) :
    cov₁.difference cov₃ x = cov₁.difference cov₂ x + cov₂.difference cov₃ x := by
  ext w v; simp only [difference_apply_eq_extend, _root_.add_apply, _root_.sub_apply]; abel

end DifferenceCocycle

section MetricTracePair
variable {V M₁ M₂ : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup M₁] [Module ℝ M₁] [AddCommGroup M₂] [Module ℝ M₂]

/-- Basis-free metric trace of two linear maps `L₁ : V →ₗ[ℝ] M₁`, `L₂ : V →ₗ[ℝ] M₂` paired via a
bilinear map `Φ : M₁ →ₗ[ℝ] M₂ →ₗ[ℝ] ℝ` against a nondegenerate bilinear form `B` on `V`. -/
def metricTracePair (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (Φ : M₁ →ₗ[ℝ] M₂ →ₗ[ℝ] ℝ) : (V →ₗ[ℝ] M₁) →ₗ[ℝ] (V →ₗ[ℝ] M₂) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun L₁ L₂ ↦ B.metricTrace hnd (((Φ.comp L₁).flip.comp L₂).flip))
    (fun L₁ L₁' L₂ ↦ by
      have h : (((Φ.comp (L₁ + L₁')).flip.comp L₂).flip) =
          (((Φ.comp L₁).flip.comp L₂).flip) + (((Φ.comp L₁').flip.comp L₂).flip) := by ext; simp
      rw [h, B.metricTrace_add hnd])
    (fun c L₁ L₂ ↦ by
      have h : (((Φ.comp (c • L₁)).flip.comp L₂).flip) =
          c • (((Φ.comp L₁).flip.comp L₂).flip) := by ext; simp
      rw [h, B.metricTrace_smul hnd]; rfl)
    (fun L₁ L₂ L₂' ↦ by
      have h : (((Φ.comp L₁).flip.comp (L₂ + L₂')).flip) =
          (((Φ.comp L₁).flip.comp L₂).flip) + (((Φ.comp L₁).flip.comp L₂').flip) := by ext; simp
      rw [h, B.metricTrace_add hnd])
    (fun c L₁ L₂ ↦ by
      have h : (((Φ.comp L₁).flip.comp (c • L₂)).flip) =
          c • (((Φ.comp L₁).flip.comp L₂).flip) := by ext; simp
      rw [h, B.metricTrace_smul hnd]; rfl)

theorem metricTracePair_def (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (Φ : M₁ →ₗ[ℝ] M₂ →ₗ[ℝ] ℝ) (L₁ : V →ₗ[ℝ] M₁) (L₂ : V →ₗ[ℝ] M₂) :
    metricTracePair B hnd Φ L₁ L₂ = B.metricTrace hnd (((Φ.comp L₁).flip.comp L₂).flip) := by rfl

@[simp, grind =] theorem metricTracePair_apply (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (Φ : M₁ →ₗ[ℝ] M₂ →ₗ[ℝ] ℝ) (L₁ : V →ₗ[ℝ] M₁) (L₂ : V →ₗ[ℝ] M₂) :
    metricTracePair B hnd Φ L₁ L₂ = B.metricTrace hnd (((Φ.comp L₁).flip.comp L₂).flip) := by rfl

/-- Dual-basis expansion of `metricTracePair` in any finite basis `b` of `V`. -/
theorem metricTracePair_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate) (Φ : M₁ →ₗ[ℝ] M₂ →ₗ[ℝ] ℝ)
    (b : Module.Basis ι ℝ V) (L₁ : V →ₗ[ℝ] M₁) (L₂ : V →ₗ[ℝ] M₂) :
    metricTracePair B hnd Φ L₁ L₂ = ∑ i, Φ (L₁ (B.dualBasis hnd b i)) (L₂ (b i)) :=
  B.metricTrace_eq_sum_dualBasis hnd (((Φ.comp L₁).flip.comp L₂).flip) b

end MetricTracePair


/-! ### 2. Geometric Preliminaries: Signature, Inverse Metric, Curvature Signs, and Transition -/

section SignatureAndInverseMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Positive conformal rescaling `g = Θ^2 g₀` preserves the metric signature `(p, q)` at every
point `x ∈ M`. -/
@[simp] theorem signature_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (x : M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).signature x = g₀.signature x := by
  let e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    Units.mk0 (Θ x) (hΘ_pos x).ne' • LinearEquiv.refl ℝ (TangentSpace I x)
  have he (v : TangentSpace I x) : e v = Θ x • v := rfl
  have hequiv : QuadraticMap.Equivalent
      ((g₀.conformalScale Θ hΘ hΘ_pos x).toBilinForm.toQuadraticMap)
      ((g₀ x).toBilinForm.toQuadraticMap) := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun v ↦ ?_ }⟩
    change g₀ x (e v) (e v) = (g₀.conformalScale Θ hΘ hΘ_pos) x v v
    simp only [he, g₀.conformalScale_apply, map_smul, smul_apply, smul_eq_mul]; ring
  exact Prod.ext (by rw [signature_fst, signature_fst, hequiv.sigPos_eq])
    (by rw [signature_snd, signature_snd, hequiv.sigNeg_eq])

/-- Conformally related smooth nondegenerate metrics have identical metric signature everywhere. -/
theorem signature_eq_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (x : M) : g.signature x = g₀.signature x := by
  rcases (areConformallyRelated_iff g g₀).1 h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact (signature_conformalScale g₀) Θ hΘ hΘ_pos x

section InverseMetric
variable [FiniteDimensional ℝ E]

/-- The **contravariant inverse metric** `g^{ab}` on continuous 1-forms `T_x^* M`, sending
`(α, β) ↦ g_x(α^{♯_g}, β^{♯_g})`. -/
def inverseMetricBilin (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  (g x).toBilinForm.comp
    ((g.sharp x).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
    ((g.sharp x).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
theorem inverseMetricBilin_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (inverseMetricBilin g) x =
      (g x).toBilinForm.comp
        ((g.sharp x).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
        ((g.sharp x).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)) := by rfl
@[simp, grind =] theorem inverseMetricBilin_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    (inverseMetricBilin g) x α β = g x (g.sharp x α) (g.sharp x β) := by rfl

/-- Symmetry of `(inverseMetricBilin g) x` in its two covector arguments. -/
theorem inverseMetricBilin_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    (inverseMetricBilin g) x α β = (inverseMetricBilin g) x β α :=
  g.apply_comm x (g.sharp x α) (g.sharp x β)

/-- `(inverseMetricBilin g) x` is a symmetric bilinear form on `TangentSpace I x →L[ℝ] ℝ`. -/
theorem inverseMetricBilin_isSymm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    ((inverseMetricBilin g) x).IsSymm := ⟨(inverseMetricBilin_comm g) x⟩

/-- Contravariant-covariant inverse identity `g^{ac} g_{cb} = δ_b{}^a`. -/
theorem inverseMetricBilin_apply_left (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v : TangentSpace I x) (β : TangentSpace I x →L[ℝ] ℝ) :
    (inverseMetricBilin g) x (g x v) β = β v := by
  have hv : g.sharp x (g x v) = v := ((g.eq_sharp_iff x v (g x v)).2 fun _ ↦ rfl).symm
  rw [inverseMetricBilin_apply, hv, g.apply_comm x v, g.apply_sharp_apply]; rfl

/-- Right-slot contravariant-covariant inverse identity `g^{ca} g_{bc} = δ_b{}^a`. -/
theorem inverseMetricBilin_apply_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x) :
    (inverseMetricBilin g) x α (g x v) = α v := by
  rw [(inverseMetricBilin_comm g), (inverseMetricBilin_apply_left g)]

/-- Linearity of `conformalTransitionTensor` under subtraction of 1-form fields. -/
theorem conformalTransitionTensor_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (η₁ η₂ : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    g.conformalTransitionTensor (η₁ - η₂) x =
      g.conformalTransitionTensor η₁ x - g.conformalTransitionTensor η₂ x := by
  ext y v
  simp only [conformalTransitionTensor_apply, Pi.sub_apply, _root_.sub_apply,
    ContinuousLinearMap.toLinearMap_sub, map_sub]; module

section Rescaling
variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
  (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)

/-- **Conformal scaling of the contravariant inverse metric** (`g^{ab} = Θ^{-2} g₀^{ab}`). -/
theorem inverseMetricBilin_conformalScale (x : M) :
    (inverseMetricBilin (g₀.conformalScale Θ hΘ hΘ_pos)) x =
      (Θ x ^ 2)⁻¹ • (inverseMetricBilin g₀) x := by
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_pos x).ne'
  ext α β
  simp only [inverseMetricBilin_apply, sharp_conformalScale, conformalScale_apply, map_smul,
    smul_apply, LinearMap.smul_apply, smul_eq_mul]; field_simp

/-- Conformal invariance of `conformalTransitionTensor` in its metric argument. -/
@[simp] theorem conformalTransitionTensor_conformalScale
    (η : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).conformalTransitionTensor η x =
      g₀.conformalTransitionTensor η x := by
  have hΘ2 : Θ x ^ 2 ≠ 0 := pow_ne_zero 2 (hΘ_pos x).ne'
  ext y v
  simp only [conformalTransitionTensor_apply, conformalScale_apply, sharp_conformalScale,
    smul_smul, mul_comm (Θ x ^ 2) (g₀ x y v), mul_assoc, mul_inv_cancel₀ hΘ2, mul_one]

/-- **Levi-Civita connection transition tensor under conformal rescaling**: for `g = Θ^2 g₀` and
`Υ = Θ⁻¹ dΘ`, `Γ[∇^g, ∇^{g₀}]^e_{ac} = g.conformalTransitionTensor Υ x c a`. -/
theorem difference_leviCivitaConnection_conformalScale (x : M) (c a : TangentSpace I x) :
    (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection.difference
        g₀.leviCivitaConnection x c a =
      (g₀.conformalScale Θ hΘ hΘ_pos).conformalTransitionTensor
        (logDerivForm (I := I) Θ) x c a := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos
  rw [CovariantDerivative.difference_apply_eq_extend, _root_.sub_apply,
    g₀.leviCivitaConnection_of_conformalScale Θ hΘ hΘ_pos (mdifferentiableAt_extend I E c) a,
    g.weylConnection_apply, extend_apply_self, sub_sub_cancel]

end Rescaling
end InverseMetric
end SignatureAndInverseMetric

section CurvatureSignBridges
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The `(1, 3)` **Riemann curvature endomorphism in the covector commutator sign convention**
`(∇_a ∇_b - ∇_b ∇_a) α_c = R_{abc}{}^d α_d`, equal to `-cov.curvatureTensor x`. -/
def paperCurvatureEndo (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  -cov.curvatureTensor x
theorem paperCurvatureEndo_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    paperCurvatureEndo cov x = -cov.curvatureTensor x := by rfl
@[simp, grind =] theorem paperCurvatureEndo_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b c : TangentSpace I x) :
    paperCurvatureEndo cov x a b c = -cov.curvatureTensor x a b c := by rfl

/-- **Ricci identity on smooth 1-forms**: for any smooth torsion-free connection `cov` and smooth
1-form `α`, `(∇_a ∇_b α - ∇_b ∇_a α)_c = α_d R_{abc}{}^d` with `R = paperCurvatureEndo cov`. -/
theorem hom_hom_trivial_sub_swap_eq_paperCurvatureEndo
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {α : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y (α y)))
    (x : M) (a b c : TangentSpace I x) :
    ((cov.hom (cov.hom (CovariantDerivative.trivial ℝ)))
        (cov.hom (CovariantDerivative.trivial ℝ) α) x a b c) -
      ((cov.hom (cov.hom (CovariantDerivative.trivial ℝ)))
        (cov.hom (CovariantDerivative.trivial ℝ) α) x b a c) =
      α x (paperCurvatureEndo cov x a b c) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let cov1 := cov.hom (CovariantDerivative.trivial ℝ)
  have hcov1_α := cov.contMDiff_hom (CovariantDerivative.trivial ℝ) hα
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  have hαd : ∀ y, MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ) z (α z)) y := fun y ↦ (hα y).mdifferentiableAt (by simp)
  have hd2 (U V : Π y : M, TangentSpace I y) (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
      (cov.hom cov1) (cov1 α) x (U x) (V x) (Z x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ α z (Z z)) y (V y)) x (U x) -
          mvfderiv I (fun y ↦ α y (cov Z y (V y))) x (U x) -
          mvfderiv I (fun y ↦ α y (cov Z y (U y))) x (V x) +
          α x (cov (fun y ↦ cov Z y (U y)) x (V x)) -
          mvfderiv I (fun y ↦ α y (Z y)) x (cov V x (U x)) +
          α x (cov Z x (cov V x (U x))) := by
    have hcov1_V := hcov1_α.clm_bundle_apply hV
    have hUZ := cov.contMDiff_apply hU (by simpa using hZ)
    have hVZ := cov.contMDiff_apply hV (by simpa using hZ)
    have h1 : MDiffAt (fun y ↦ mvfderiv I (fun z ↦ α z (Z z)) y (V y)) x :=
      (((ContMDiff.contMDiff_mvfderiv_apply
        (show ContMDiff I 𝓘(ℝ) (∞ + 1) fun z ↦ α z (Z z) from fun z ↦ by
          simpa using (contMDiffAt_totalSpace_iff.mp ((hα z).clm_bundle_apply (hZ z))).2)
        le_rfl).comp hV) x).mdifferentiableAt (by simp)
    have h2 : MDiffAt (fun y ↦ α y (cov Z y (V y))) x := by
      simpa [mdifferentiableAt_section] using
        (hαd x).clm_bundle_apply ((hVZ x).mdifferentiableAt (by simp))
    rw [cov.hom_apply cov1 ((hcov1_α x).mdifferentiableAt (by simp))
        ((hV x).mdifferentiableAt (by simp)) (U x), _root_.sub_apply,
      cov.hom_apply (CovariantDerivative.trivial ℝ)
        ((hcov1_V x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp)) (U x),
      CovariantDerivative.trivial_apply]
    have hfun : (fun y ↦ cov1 α y (V y) (Z y)) =
        (fun y ↦ mvfderiv I (fun z ↦ α z (Z z)) y (V y)) - fun y ↦ α y (cov Z y (V y)) :=
      funext fun y ↦ by
        simpa only [CovariantDerivative.trivial_apply, Pi.sub_apply] using
          cov.hom_apply (CovariantDerivative.trivial ℝ) (hαd y)
            ((hZ y).mdifferentiableAt (by simp)) (V y)
    have hterm_U := cov.hom_apply (CovariantDerivative.trivial ℝ) (hαd x)
      ((hUZ x).mdifferentiableAt (by simp)) (V x)
    have hterm_VU := cov.hom_apply (CovariantDerivative.trivial ℝ) (hαd x)
      ((hZ x).mdifferentiableAt (by simp)) (cov V x (U x))
    rw [CovariantDerivative.trivial_apply] at hterm_U hterm_VU
    rw [hfun, mvfderiv_sub h1 h2, _root_.sub_apply, hterm_U, hterm_VU]; ring
  rw [hd2 X Y hX hY, hd2 Y X hY hX, paperCurvatureEndo_apply,
    cov.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply]
  have hαZ_smooth : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ α y (Z y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((hα x).clm_bundle_apply (hZ x))).2
  have hcomm := mvfderiv_mlieBracket hαZ_smooth (by simp)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  have htors := (cov.torsion_eq_zero_iff.mp ht) ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp))
  have hbr_f : mvfderiv I (fun y ↦ α y (Z y)) x (cov Y x (X x)) -
      mvfderiv I (fun y ↦ α y (Z y)) x (cov X x (Y x)) =
      mvfderiv I (fun y ↦ α y (Z y)) x (mlieBracket I X Y x) := by rw [← map_sub, htors]
  have hbr_Z : α x (cov Z x (cov Y x (X x))) - α x (cov Z x (cov X x (Y x))) =
      α x (cov Z x (mlieBracket I X Y x)) := by rw [← map_sub, ← map_sub, htors]
  simp only [map_neg, map_sub]; linarith

/-- **Ricci sign preservation**: tracing the second slot `b` of `paperCurvatureEndo cov x a b c`
against the output slot produces `cov.ricciTensor x a c` with the exact same sign. -/
theorem trace_paperCurvatureEndo_eq_ricciTensor
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a c : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) ((paperCurvatureEndo cov x a).flip c) =
      cov.ricciTensor x a c := by
  have heq : (paperCurvatureEndo cov x a).flip c = (((cov.curvatureTensor x).flip a).flip c) := by
    ext b; simp only [LinearMap.flip_apply, paperCurvatureEndo_apply,
      cov.curvatureTensor_antisymm x b a, LinearMap.neg_apply]
  rw [heq, cov.ricciTensor_apply]

section MetricWeylBridges
variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Four-dimensional Schouten tensor formula**: `L_{ab} = (1 / 2) (R_{ab} - (1 / 6) R g_{ab})`. -/
theorem schoutenTensor_four_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (hdim : Module.finrank ℝ E = 4) (x : M)
    (a b : TangentSpace I x) :
    g.schoutenTensor cov x a b =
      (1 / 2 : ℝ) * (cov.ricciTensor x a b - (1 / 6 : ℝ) * g.scalarCurvature cov x * g x a b) := by
  rw [g.schoutenTensor_apply, TauCeti.finrank_tangentSpace, hdim]; ring

/-- The `(1, 3)` **Weyl endomorphism in the covector commutator sign convention** (`-g.weylEndo`).
-/
def paperWeylEndo (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  -g.weylEndo cov x
theorem paperWeylEndo_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    (paperWeylEndo g) cov x = -g.weylEndo cov x := by rfl
@[simp, grind =] theorem paperWeylEndo_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b c : TangentSpace I x) :
    (paperWeylEndo g) cov x a b c = -g.weylEndo cov x a b c := by rfl

/-- The `(0, 4)` **lowered Weyl curvature tensor in the covector commutator sign convention**
(`(-1 : ℝ) • g.weylTensor`). -/
def paperWeylTensor (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (-1 : ℝ) • g.weylTensor cov x
theorem paperWeylTensor_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) :
    (paperWeylTensor g) cov x = (-1 : ℝ) • g.weylTensor cov x := by rfl
@[simp, grind =] theorem paperWeylTensor_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b c d : TangentSpace I x) :
    (paperWeylTensor g) cov x a b c d = -g.weylTensor cov x a b c d := by
  simp [paperWeylTensor_def]

/-- Lowering the output of `paperWeylEndo` with `g` produces `paperWeylTensor`. -/
theorem apply_paperWeylEndo_eq_paperWeylTensor
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b c d : TangentSpace I x) :
    g x ((paperWeylEndo g) cov x a b c) d = (paperWeylTensor g) cov x a b c d := by
  rw [paperWeylEndo_apply, map_neg, _root_.neg_apply, apply_weylEndo_eq_weylTensor,
    paperWeylTensor_apply]

/-- **Explicit decomposition of `paperWeylEndo`** matching
`C_{abc}{}^d = R_{abc}{}^d - 2 L^d{}_{[b} g_{a]c} - 2 δ^d{}_{[b} L_{a]c}`. -/
theorem paperWeylEndo_eq_paperCurvatureEndo_sub
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (a b c : TangentSpace I x) :
    (paperWeylEndo g) cov x a b c =
      paperCurvatureEndo cov x a b c -
        (g x a c • (g x).toBilinForm.metricOp (g.nondegenerate x) (g.schoutenTensor cov x) b -
          g x b c • (g x).toBilinForm.metricOp (g.nondegenerate x) (g.schoutenTensor cov x) a) -
        (g.schoutenTensor cov x a c • b - g.schoutenTensor cov x b c • a) := by
  rw [paperWeylEndo_apply, g.weylEndo_apply cov x a b c, paperCurvatureEndo_apply]; abel

/-- Sign-convention invariance of the quadratic Weyl scalar: `weylQuadScalar` of `paperWeylTensor`
coincides identically with `g.weylScalar`. -/
@[simp] theorem weylQuadScalar_paperWeylTensor (x : M) :
    (g x).toBilinForm.weylQuadScalar (g.nondegenerate x)
        ((paperWeylTensor g) g.leviCivitaConnection x) = g.weylScalar x := by
  rw [paperWeylTensor_def, LinearMap.BilinForm.weylQuadScalar_smul, g.weylScalar_def]; ring

end MetricWeylBridges

section ConformalWeylScaling
variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
  (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)

/-- **Conformal invariance of `paperWeylEndo`** away from dimension `2`. -/
theorem paperWeylEndo_conformalScale (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (paperWeylEndo g₀) g₀.leviCivitaConnection x =
      (paperWeylEndo (g₀.conformalScale Θ hΘ hΘ_pos))
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x := by
  rw [paperWeylEndo_def, paperWeylEndo_def, g₀.weylEndo_conformalScale Θ hΘ hΘ_pos hn x]

/-- **Conformal scaling law of `paperWeylTensor`** (`C_{abcd} = Θ^2 C̃_{abcd}` for `g = Θ^2 g₀`
away from dimension `2`). -/
theorem paperWeylTensor_conformalScale (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (paperWeylTensor (g₀.conformalScale Θ hΘ hΘ_pos))
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x =
      (Θ x ^ 2) • (paperWeylTensor g₀) g₀.leviCivitaConnection x := by
  rw [paperWeylTensor_def, paperWeylTensor_def, g₀.weylTensor_conformalScale Θ hΘ hΘ_pos hn x,
    smul_comm]

/-- Pointwise evaluation of `paperWeylTensor_conformalScale`. -/
theorem paperWeylTensor_conformalScale_apply (hn : Module.finrank ℝ E ≠ 2) (x : M)
    (a b c d : TangentSpace I x) :
    (paperWeylTensor (g₀.conformalScale Θ hΘ hΘ_pos))
        (g₀.conformalScale Θ hΘ hΘ_pos).leviCivitaConnection x a b c d =
      Θ x ^ 2 * (paperWeylTensor g₀) g₀.leviCivitaConnection x a b c d := by
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    congr($((paperWeylTensor_conformalScale g₀) Θ hΘ hΘ_pos hn x) a b c d)

end ConformalWeylScaling
end CurvatureSignBridges

/-! ### 3. Weyl Nondegeneracy, the Concomitant 1-Form $\Lambda_d$, and Lemma 1 -/

section LocalDualFrameHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def lambdaChartCoordCLM (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma lambdaChartCoordCLM_frame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (i j : Fin (Module.finrank ℝ E)) :
    lambdaChartCoordCLM (I := I) a i y (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [lambdaChartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    chartLocalFrame_def, TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      hy j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

private def lambdaMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M)
    (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  g.sharp y (lambdaChartCoordCLM (I := I) a i y)

private lemma dualBasis_eq_lambdaMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ((g y).toBilinForm.dualBasis (g.nondegenerate y)
      ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ lambdaMetricDualFrame g a i y := by
  have hy' : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ _).2 fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ← chartLocalFrame_apply_of_mem_chart_source a hy' j,
    lambdaMetricDualFrame, g.apply_sharp_apply, ContinuousLinearMap.coe_coe,
    lambdaChartCoordCLM_frame a hy i j]; split_ifs <;> simp_all

private lemma contMDiffOn_lambdaMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (lambdaMetricDualFrame g a i y))
      (trivializationAt E (TangentSpace I) a).baseSet := by
  let e := trivializationAt E (TangentSpace I) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  have hbase : MapsTo (id : M → M) e.baseSet (e.baseSet ∩ e'.baseSet) := fun y hy ↦
    ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩
  refine g.contMDiffOn_sharp le_rfl
    (TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
      (Module.finBasis ℝ E) contMDiffOn_id hbase fun j y hy ↦
      contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id,
        (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
          (fun z hz ↦ by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            lambdaChartCoordCLM_frame a hz i j])
          (by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
            lambdaChartCoordCLM_frame a hy i j])⟩)

end LocalDualFrameHelpers

section WeylNondegenerateAndLambda
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A pseudo-Riemannian manifold `(M, g)` is **Weyl-nondegenerate** if its quadratic Weyl scalar
`C_{abcd} C^{abcd}` vanishes nowhere on `M`. -/
def IsWeylNondegenerate (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, g.weylScalar x ≠ 0
theorem isWeylNondegenerate_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsWeylNondegenerate g) ↔ ∀ x : M, g.weylScalar x ≠ 0 := Iff.rfl
@[simp, grind =] theorem isWeylNondegenerate_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsWeylNondegenerate g) ↔ ∀ x : M, g.weylScalar x ≠ 0 := Iff.rfl

/-- Pointwise nonvanishing of `weylScalar` from `IsWeylNondegenerate`. -/
theorem weylScalar_ne_zero_of_isWeylNondegenerate
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : (IsWeylNondegenerate g)) (x : M) :
    g.weylScalar x ≠ 0 := hg x

/-- Pointwise conformal invariance of `weylScalar x ≠ 0` away from dimension `2`. -/
theorem weylScalar_conformalScale_ne_zero_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0 ↔ g₀.weylScalar x ≠ 0 := by
  simp only [g₀.weylScalar_conformalScale Θ hΘ hΘ_pos hn x, ne_eq, mul_eq_zero,
    pow_ne_zero 4 (hΘ_pos x).ne', false_or]

/-- **Conformal invariance of `IsWeylNondegenerate`** away from dimension `2`. -/
theorem isWeylNondegenerate_conformalScale_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hn : Module.finrank ℝ E ≠ 2) :
    (IsWeylNondegenerate (g₀.conformalScale Θ hΘ hΘ_pos)) ↔ (IsWeylNondegenerate g₀) :=
  forall_congr' fun x ↦ weylScalar_conformalScale_ne_zero_iff g₀ Θ hΘ hΘ_pos hn x

/-- Equivalence transfer of `IsWeylNondegenerate` along `AreConformallyRelated` (`dim E ≠ 2`). -/
theorem isWeylNondegenerate_iff_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (hn : Module.finrank ℝ E ≠ 2) :
    (IsWeylNondegenerate g) ↔ (IsWeylNondegenerate g₀) := by
  rcases (areConformallyRelated_iff g g₀).1 h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact isWeylNondegenerate_conformalScale_iff g₀ Θ hΘ hΘ_pos hn

/-- Basis-free 3-fold `metricTrace` contraction `v ↦ W_v{}^{amp} Cot_{amp}` of the Levi-Civita
Weyl and Cotton tensors of `g` at `x`. -/
def weylCottonForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let B := (g x).toBilinForm; let hnd := g.nondegenerate x
  let Φ₃ := metricTracePair B hnd
    (metricTracePair B hnd (metricTracePair B hnd (LinearMap.mul ℝ ℝ)))
  LinearMap.toContinuousLinearMap
    ((Φ₃.flip (g.cottonTensor g.leviCivitaConnection x)).comp
      (g.weylTensor g.leviCivitaConnection x))
theorem weylCottonForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (weylCottonForm g) x =
      let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      let B := (g x).toBilinForm; let hnd := g.nondegenerate x
      LinearMap.toContinuousLinearMap
        (((metricTracePair B hnd
            (metricTracePair B hnd (metricTracePair B hnd (LinearMap.mul ℝ ℝ)))).flip
          (g.cottonTensor g.leviCivitaConnection x)).comp
            (g.weylTensor g.leviCivitaConnection x)) := by rfl
@[simp, grind =] theorem weylCottonForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    (weylCottonForm g) x v =
      metricTracePair ((g x).toBilinForm) (g.nondegenerate x)
        (metricTracePair ((g x).toBilinForm) (g.nondegenerate x)
          (metricTracePair ((g x).toBilinForm) (g.nondegenerate x) (LinearMap.mul ℝ ℝ)))
        (g.weylTensor g.leviCivitaConnection x v)
        (g.cottonTensor g.leviCivitaConnection x) := by rfl

/-- Evaluation of `weylCottonForm` in any finite basis `b` of `T_x M` and its `g`-dual basis. -/
theorem weylCottonForm_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    (weylCottonForm g) x v =
      ∑ a, ∑ m, ∑ p,
        g.weylTensor g.leviCivitaConnection x v
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b a)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b m)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) *
          g.cottonTensor g.leviCivitaConnection x (b a) (b m) (b p) := by
  let B := (g x).toBilinForm; let hnd := g.nondegenerate x
  rw [weylCottonForm_apply, metricTracePair_eq_sum_dualBasis B hnd _ b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [metricTracePair_eq_sum_dualBasis B hnd _ b]
  exact Finset.sum_congr rfl fun m _ ↦
    metricTracePair_eq_sum_dualBasis B hnd (LinearMap.mul ℝ ℝ) b _ _

/-- `weylCottonForm` is globally `C^∞` on `M` (without any nonvanishing Weyl hypothesis). -/
theorem contMDiff_weylCottonForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x ((weylCottonForm g) x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro V hV x
  rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  let F := chartLocalFrame (I := I) x; let D := lambdaMetricDualFrame g x
  have hnhds := (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hF (m) : CMDiffAt ∞ (T% (F m)) x :=
    (contMDiffOn_chartLocalFrame (I := I) (n := ∞) x m).contMDiffAt hnhds
  have hD (m) : CMDiffAt ∞ (T% (D m)) x :=
    (contMDiffOn_lambdaMetricDualFrame g x m).contMDiffAt hnhds
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ a, ∑ m, ∑ p,
        g.weylTensor g.leviCivitaConnection y (V y) (D a y) (D m y) (D p y) *
          g.cottonTensor g.leviCivitaConnection y (F a y) (F m y) (F p y)) x :=
    contMDiffAt_finsetSum fun a _ ↦ contMDiffAt_finsetSum fun m _ ↦
      contMDiffAt_finsetSum fun p _ ↦
        (g.contMDiffAt_weylTensor_apply g.leviCivitaConnection (hV x) (hD a) (hD m) (hD p)).mul
          (g.contMDiffAt_cottonTensor_apply g.leviCivitaConnection (hF a) (hF m) (hF p))
  refine hsum.congr_of_eventuallyEq (eventually_of_mem hnhds fun y hy ↦ ?_)
  have hy' : y ∈ (chartAt H x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  change (weylCottonForm g) y (V y) = _
  rw [(weylCottonForm_eq_sum_dualBasis g) y
    ((trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hy)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  have hd := dualBasis_eq_lambdaMetricDualFrame g x hy; dsimp only [F, D]
  rw [congrFun hd a, congrFun hd m, congrFun hd p,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' a,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' m,
    ← chartLocalFrame_apply_of_mem_chart_source x hy' p]

/-- The **basis-free Weyl-Cotton concomitant 1-form**
`Λ_d = 8 C_d{}^{amp} ∇_{[m} L_{p]a} / (C · C)`, defined without any basis choice via 3-fold
`metricTrace` contraction (`weylCottonForm`) divided by `g.weylScalar`. -/
def lambdaForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] ℝ := (4 / g.weylScalar x) • (weylCottonForm g) x
theorem lambdaForm_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (lambdaForm g) x = (4 / g.weylScalar x) • (weylCottonForm g) x := by rfl
@[simp, grind =] theorem lambdaForm_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (v : TangentSpace I x) :
    (lambdaForm g) x v = (4 / g.weylScalar x) * (weylCottonForm g) x v := by rfl

/-- **Dual-basis Cotton expansion of `lambdaForm`**: in every finite basis `b` of `T_x M` with
`g`-dual basis `d`, `Λ(v) = (4 / (C · C)) ∑_{a, m, p} W(v, d_a, d_m, d_p) Cot(b_a, b_m, b_p)`. -/
theorem lambdaForm_eq_cottonTensor_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    (lambdaForm g) x v =
      (4 / g.weylScalar x) *
        ∑ a, ∑ m, ∑ p,
          g.weylTensor g.leviCivitaConnection x v
              ((g x).toBilinForm.dualBasis (g.nondegenerate x) b a)
              ((g x).toBilinForm.dualBasis (g.nondegenerate x) b m)
              ((g x).toBilinForm.dualBasis (g.nondegenerate x) b p) *
            g.cottonTensor g.leviCivitaConnection x (b a) (b m) (b p) := by
  rw [lambdaForm_apply, (weylCottonForm_eq_sum_dualBasis g) x b v]

/-- **Dual-basis Schouten-derivative expansion of `lambdaForm`** matching the literal formula
`Λ_d = (8 C_d{}^{amp} ∇_{[m} L_{p]a}) / (C · C)` in every finite basis `b` of `T_x M`. -/
theorem lambdaForm_eq_paperWeylTensor_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    (lambdaForm g) x v =
      (8 * ∑ a, ∑ m, ∑ p,
          (paperWeylTensor g) g.leviCivitaConnection x v (d a) (d m) (d p) *
            ((1 / 2 : ℝ) *
              (g.derivSchoutenTensor g.leviCivitaConnection x (b p) (b a) (b m) -
                g.derivSchoutenTensor g.leviCivitaConnection x (b m) (b a) (b p)))) /
        g.weylScalar x := by
  intro d; have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  rw [(lambdaForm_eq_cottonTensor_sum g) x b v, div_mul_eq_mul_div]; congr 1
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpa : g.derivSchoutenTensor g.leviCivitaConnection x (b p) (b a) (b m) =
      g.derivSchoutenTensor g.leviCivitaConnection x (b a) (b p) (b m) := by
    rw [hlc.isMetricCompatible.derivSchoutenTensor_comm hlc.torsion x (b p) (b a)]
  have hma : g.derivSchoutenTensor g.leviCivitaConnection x (b m) (b a) (b p) =
      g.derivSchoutenTensor g.leviCivitaConnection x (b a) (b m) (b p) := by
    rw [hlc.isMetricCompatible.derivSchoutenTensor_comm hlc.torsion x (b m) (b a)]
  rw [paperWeylTensor_apply, cottonTensor_apply, hpa, hma]; dsimp only [d]; ring

/-- On any Weyl-nondegenerate manifold `(M, g)`, `(lambdaForm g)` is globally `C^∞` as a section of
`Hom(TM, ℝ)`. -/
theorem contMDiff_lambdaForm {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : (IsWeylNondegenerate g)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x ((lambdaForm g) x)) := by
  have hcoef : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ 4 / g.weylScalar x) :=
    (contMDiff_const.mul (g.contMDiff_weylScalar.inv₀ hg)).congr fun x ↦
      (div_eq_mul_inv 4 (g.weylScalar x)).symm
  exact hcoef.smul_section (contMDiff_weylCottonForm g)

/-- Local smoothness (`C^∞` at `x`) of `(lambdaForm g)` whenever `g.weylScalar x ≠ 0`. -/
theorem contMDiffAt_lambdaForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (hx : g.weylScalar x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((lambdaForm g) y)) x := by
  have hU : IsOpen {y : M | g.weylScalar y ≠ 0} :=
    isOpen_ne_fun g.continuous_weylScalar continuous_const
  have hinv : ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ 4 / g.weylScalar y) {y : M | g.weylScalar y ≠ 0} :=
    (contMDiffOn_const.mul (g.contMDiff_weylScalar.contMDiffOn.inv₀ fun _ hy ↦ hy)).congr
      fun y _ ↦ (div_eq_mul_inv 4 (g.weylScalar y)).symm
  exact (hinv.smul_section (contMDiff_weylCottonForm g).contMDiffOn).contMDiffAt (hU.mem_nhds hx)

/-- Differentiability at `x` of `(lambdaForm g)` whenever `g.weylScalar x ≠ 0`. -/
theorem mdifferentiableAt_lambdaForm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (hx : g.weylScalar x ≠ 0) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) y ((lambdaForm g) y)) x :=
  ((contMDiffAt_lambdaForm g) hx).mdifferentiableAt (by simp)

/-- Whenever `g.cottonTensor g.leviCivitaConnection x = 0`, `(lambdaForm g) x` vanishes. -/
theorem lambdaForm_eq_zero_of_cottonTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (hcot : g.cottonTensor g.leviCivitaConnection x = 0) : (lambdaForm g) x = 0 := by
  ext v; rw [(lambdaForm_eq_cottonTensor_sum g) x (Module.finBasis ℝ (TangentSpace I x)) v, hcot]
  simp

/-- On every Einstein pseudo-Riemannian manifold `(M, g)`, `(lambdaForm g) x = 0` everywhere. -/
theorem lambdaForm_eq_zero_of_isEinstein {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (x : M) : (lambdaForm g) x = 0 :=
  lambdaForm_eq_zero_of_cottonTensor_eq_zero g x
    (ContMDiffNondegenerateMetric.IsEinstein.cottonTensor_eq_zero hg x)

/-- **Conformal shift identity for `lambdaForm` in dimension four**:
for `g = Θ^2 g₀` on a 4-dimensional pseudo-Riemannian manifold at any point `x` with
`g.weylScalar x ≠ 0`, `Υ_x = Λ_x - Λ̃_x`. -/
theorem logDerivForm_eq_lambdaForm_sub (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0) :
    logDerivForm (I := I) Θ x =
      (lambdaForm (g₀.conformalScale Θ hΘ hΘ_pos)) x - (lambdaForm g₀) x := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hΘne : Θ x ≠ 0 := (hΘ_pos x).ne'
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  let d₀ := (g₀ x).toBilinForm.dualBasis (g₀.nondegenerate x) b
  have hd_rel : (d₀ : Fin (Module.finrank ℝ (TangentSpace I x)) → TangentSpace I x) =
      fun i ↦ (Θ x ^ 2) • d i := by
    refine (LinearMap.BilinForm.dualBasis_eq_iff (g₀.nondegenerate x) b _).2 fun i j ↦ ?_
    have hij := (g x).toBilinForm.apply_dualBasis_left (g.nondegenerate x) b i j
    dsimp only [g] at hij
    simpa only [ContinuousLinearMap.toBilinForm_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, g₀.conformalScale_apply] using hij
  have hW_scale (i j k : Fin (Module.finrank ℝ (TangentSpace I x))) (v : TangentSpace I x) :
      g₀.weylTensor g₀.leviCivitaConnection x v (d₀ i) (d₀ j) (d₀ k) =
        Θ x ^ 4 * g.weylTensor g.leviCivitaConnection x v (d i) (d j) (d k) := by
    have hw := g₀.weylTensor_conformalScale_apply Θ hΘ hΘ_pos (by omega) x v (d i) (d j) (d k)
    change g.weylTensor g.leviCivitaConnection x v (d i) (d j) (d k) = _ at hw
    rw [congrFun hd_rel i, congrFun hd_rel j, congrFun hd_rel k]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw]; ring
  have hcot_law (a m p : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g₀.cottonTensor g₀.leviCivitaConnection x (b a) (b m) (b p) =
        g.cottonTensor g.leviCivitaConnection x (b a) (b m) (b p) -
          g.weylTensor g.leviCivitaConnection x (g.sharp x (Υ x)) (b a) (b m) (b p) := by
    have hc := g₀.cottonTensor_conformalScale Θ hΘ hΘ_pos (by omega) x (b a) (b m) (b p)
    dsimp only [g, Υ] at hc
    rw [hc, g.weylTensor_antisymm_first g.leviCivitaConnection x (b a) (g.sharp x (Υ x)),
      hlc.isMetricCompatible.weylTensor_antisymm_last x (g.sharp x (Υ x)) (b a) (b p) (b m),
      neg_neg]
  ext v
  have hfactor :
      ∑ a, ∑ m, ∑ p,
          g₀.weylTensor g₀.leviCivitaConnection x v (d₀ a) (d₀ m) (d₀ p) *
            g₀.cottonTensor g₀.leviCivitaConnection x (b a) (b m) (b p) =
        Θ x ^ 4 *
          ((∑ a, ∑ m, ∑ p,
              g.weylTensor g.leviCivitaConnection x v (d a) (d m) (d p) *
                g.cottonTensor g.leviCivitaConnection x (b a) (b m) (b p)) -
            g.weylQuadContractBilin x v (g.sharp x (Υ x))) := by
    rw [g.weylQuadContractBilin_eq_sum_dualBasis x b v (g.sharp x (Υ x)),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hW_scale a m p v, hcot_law a m p]; dsimp only [d]; ring
  rw [_root_.sub_apply, (lambdaForm_eq_cottonTensor_sum g) x b v,
    (lambdaForm_eq_cottonTensor_sum g₀) x b v,
    g₀.weylScalar_conformalScale Θ hΘ hΘ_pos (by omega) x]
  change Υ x v =
    (4 / g.weylScalar x) *
        (∑ a, ∑ m, ∑ p,
          g.weylTensor g.leviCivitaConnection x v (d a) (d m) (d p) *
            g.cottonTensor g.leviCivitaConnection x (b a) (b m) (b p)) -
      (4 / (Θ x ^ 4 * g.weylScalar x)) *
        ∑ a, ∑ m, ∑ p,
          g₀.weylTensor g₀.leviCivitaConnection x v (d₀ a) (d₀ m) (d₀ p) *
            g₀.cottonTensor g₀.leviCivitaConnection x (b a) (b m) (b p)
  have hWg : g.weylScalar x ≠ 0 := hW
  rw [hfactor, g.weylQuadContractBilin_apply_eq_quarter_weylScalar_mul hdim x v (g.sharp x (Υ x)),
    g.apply_comm x v (g.sharp x (Υ x)), g.apply_sharp_apply, ContinuousLinearMap.coe_coe]
  field_simp; ring

/-- Convenience wrapper for `logDerivForm_eq_lambdaForm_sub` assuming `g₀.weylScalar x ≠ 0`. -/
theorem logDerivForm_eq_lambdaForm_sub_of_base
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {x : M} (hW₀ : g₀.weylScalar x ≠ 0) :
    logDerivForm (I := I) Θ x =
      (lambdaForm (g₀.conformalScale Θ hΘ hΘ_pos)) x - (lambdaForm g₀) x :=
  (logDerivForm_eq_lambdaForm_sub g₀) Θ hΘ hΘ_pos hdim
    ((weylScalar_conformalScale_ne_zero_iff g₀ Θ hΘ hΘ_pos (by omega) x).2 hW₀)

end WeylNondegenerateAndLambda

/-! ### 3b. Concrete 4D Lorentzian Inhabitation on $\mathrm{AdS}_2 \times \mathbb{H}^2$ -/


/-- Whenever `a ≠ 0` or `b ≠ 0`, `ads2H2Metric a b` on `ℝ⁴` satisfies `IsWeylNondegenerate`. -/
theorem isWeylNondegenerate_ads2H2Metric {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (IsWeylNondegenerate (ads2H2Metric a b)) := fun x ↦ by
  rw [ContMDiffNondegenerateMetric.weylScalar_def]
  exact (weylQuadScalar_ads2H2Metric_pos hab x).ne'

/-- Curved 4D Lorentzian **Einstein** witness `(a, b) = (1, 1)` for `IsWeylNondegenerate`. -/
theorem isWeylNondegenerate_ads2H2Metric_one_one : (IsWeylNondegenerate (ads2H2Metric 1 1)) :=
  isWeylNondegenerate_ads2H2Metric (Or.inl one_ne_zero)

/-- Curved 4D Lorentzian **non-Einstein** witness `(a, b) = (2, 1)` for `IsWeylNondegenerate`. -/
theorem isWeylNondegenerate_ads2H2Metric_two_one : (IsWeylNondegenerate (ads2H2Metric 2 1)) :=
  isWeylNondegenerate_ads2H2Metric (Or.inl two_ne_zero)

/-- `lambdaForm` vanishes identically on `ads2H2Metric a b` for all `a, b ∈ ℝ`. -/
@[simp] theorem lambdaForm_ads2H2Metric_eq_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (lambdaForm (ads2H2Metric a b)) x = 0 :=
  (lambdaForm_eq_zero_of_cottonTensor_eq_zero (ads2H2Metric a b)) x
    (cottonTensor_ads2H2Metric_eq_zero a b x)



/-! ### 4. Subsection 3.1: Scalar Conformal Pseudo-Differential $D^s_a$ -/

section WeightedDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Non-covariance of the ordinary differential on weighted scalars**:
`d(Θ^s w)_x = s Θ(x)^{s - 1} w(x) dΘ_x + Θ(x)^s dw_x`. -/
theorem mvfderiv_zpow_mul (s : ℤ) {Θ w : M → ℝ} {x : M} (hΘ : MDiffAt Θ x) (hΘ₀ : Θ x ≠ 0)
    (hw : MDiffAt w x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ Θ y ^ s * w y) x v =
      (s : ℝ) * Θ x ^ (s - 1) * mvfderiv I Θ x v * w x + Θ x ^ s * mvfderiv I w x v := by
  have hpow_deriv := hasDerivAt_zpow s (Θ x) (Or.inl hΘ₀)
  have hpow_mdiff : MDiffAt (fun y ↦ Θ y ^ s) x :=
    hpow_deriv.differentiableAt.mdifferentiableAt.comp x hΘ
  have hcomp : mvfderiv I (fun y ↦ Θ y ^ s) x v =
      (s : ℝ) * Θ x ^ (s - 1) * mvfderiv I Θ x v := by
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change mfderiv I 𝓘(ℝ) ((fun t : ℝ ↦ t ^ s) ∘ Θ) x v = _
    rw [mfderiv_comp x hpow_deriv.differentiableAt.mdifferentiableAt hΘ,
      hpow_deriv.hasFDerivAt.hasMFDerivAt.mfderiv]
    simp only [Function.comp_apply, mvfderiv_apply_eq_mfderiv_apply]
    exact mul_comm (G := ℝ) _ _
  rw [(show (fun y ↦ Θ y ^ s * w y) = (fun y ↦ Θ y ^ s) * w from rfl),
    mvfderiv_mul hpow_mdiff hw, _root_.add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hcomp]; ring

/-- Logarithmic-derivative form of `mvfderiv_zpow_mul`:
`d(Θ^s w)_x = Θ(x)^s (dw_x + s w(x) Υ_x)`. -/
theorem mvfderiv_zpow_mul_eq_logDerivForm (s : ℤ) {Θ w : M → ℝ} {x : M} (hΘ : MDiffAt Θ x)
    (hΘ₀ : Θ x ≠ 0) (hw : MDiffAt w x) :
    mvfderiv I (fun y ↦ Θ y ^ s * w y) x =
      Θ x ^ s • (mvfderiv I w x + ((s : ℝ) * w x) • logDerivForm (I := I) Θ x) := by
  ext v; rw [mvfderiv_zpow_mul s hΘ hΘ₀ hw v, zpow_sub_one₀ hΘ₀]
  simp only [smul_apply, _root_.add_apply, logDerivForm_apply, smul_eq_mul]; ring

section ScalarCovariantDef
variable [IsManifold I ∞ M]

/-- A scalar metric concomitant `Q : ContMDiffNondegenerateMetric → M → ℝ` is **conformally
covariant of weight `s ∈ ℤ`** if `Q(g₀)(x) = Θ(x)^s Q(Θ^2 g₀)(x)` for every smooth positive `Θ`. -/
def IsConformallyCovariantScalar (s : ℤ)
    (Q : ContMDiffNondegenerateMetric (I := I) (M := M) → M → ℝ) : Prop :=
  ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (x : M),
    Q g₀ x = Θ x ^ s * Q (g₀.conformalScale Θ hΘ hΘ_pos) x
theorem isConformallyCovariantScalar_def (s : ℤ)
    (Q : ContMDiffNondegenerateMetric (I := I) (M := M) → M → ℝ) :
    IsConformallyCovariantScalar (I := I) (M := M) s Q ↔
      ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
        (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (x : M),
        Q g₀ x = Θ x ^ s * Q (g₀.conformalScale Θ hΘ hΘ_pos) x := Iff.rfl
@[simp, grind =] theorem isConformallyCovariantScalar_iff (s : ℤ)
    (Q : ContMDiffNondegenerateMetric (I := I) (M := M) → M → ℝ) :
    IsConformallyCovariantScalar (I := I) (M := M) s Q ↔
      ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
        (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (x : M),
        Q g₀ x = Θ x ^ s * Q (g₀.conformalScale Θ hΘ hΘ_pos) x := Iff.rfl

end ScalarCovariantDef
end WeightedDeriv

section ScalarConformalDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Away from dimension `2`, `g ↦ g.weylScalar` is conformally covariant of weight `4`. -/
theorem isConformallyCovariantScalar_weylScalar (hn : Module.finrank ℝ E ≠ 2) :
    IsConformallyCovariantScalar (I := I) (M := M) 4 (fun g ↦ g.weylScalar) :=
  fun g₀ Θ hΘ hΘ_pos x ↦ by
    simpa only [zpow_ofNat] using g₀.weylScalar_conformalScale Θ hΘ hΘ_pos hn x

/-- The **scalar conformal pseudo-differential** `D^s_a w = ∇_a w + s w Λ_a` of weight `s ∈ ℤ`. -/
def conformalScalarDiff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (s : ℤ)
    (w : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  mvfderiv I w x + ((s : ℝ) * w x) • (lambdaForm g) x
theorem conformalScalarDiff_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (s : ℤ)
    (w : M → ℝ) (x : M) :
    (conformalScalarDiff g) s w x = mvfderiv I w x + ((s : ℝ) * w x) • (lambdaForm g) x := by rfl
@[simp, grind =] theorem conformalScalarDiff_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (s : ℤ) (w : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    conformalScalarDiff g s w x v =
      mvfderiv I w x v + (s : ℝ) * w x * lambdaForm g x v := by rfl

/-- At weight `s = 0`, `conformalScalarDiff` reduces to the ordinary differential `mvfderiv I w`. -/
@[simp] theorem conformalScalarDiff_zero (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (w : M → ℝ) (x : M) : (conformalScalarDiff g) 0 w x = mvfderiv I w x := by
  simp [conformalScalarDiff_def]

/-- **Conformal covariance of `conformalScalarDiff`**: on a
4D pseudo-Riemannian manifold with `(Θ^2 g₀).weylScalar x ≠ 0`, if `w` is differentiable at `x` and
`w₀ =ᶠ[𝓝 x] Θ^s w`, then `D_{g₀}^s w₀(x) = Θ(x)^s D_{Θ^2 g₀}^s w(x)`. -/
theorem conformalScalarDiff_conformalScale (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) (s : ℤ) {w₀ w : M → ℝ} {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (hw : MDiffAt w x) (hw_cov : w₀ =ᶠ[𝓝 x] fun y ↦ Θ y ^ s * w y) :
    (conformalScalarDiff g₀) s w₀ x =
      Θ x ^ s • (conformalScalarDiff (g₀.conformalScale Θ hΘ hΘ_pos)) s w x := by
  have hΘx : MDiffAt Θ x := (hΘ x).mdifferentiableAt (by simp)
  ext v
  rw [conformalScalarDiff_apply, hw_cov.mvfderiv_eq, hw_cov.self_of_nhds,
    mvfderiv_zpow_mul_eq_logDerivForm s hΘx (hΘ_pos x).ne' hw,
    (logDerivForm_eq_lambdaForm_sub g₀) Θ hΘ hΘ_pos hdim hW]
  simp only [smul_apply, _root_.add_apply, _root_.sub_apply, conformalScalarDiff_apply, smul_eq_mul]
  ring

/-- Global concomitant corollary of `conformalScalarDiff_conformalScale` for any conformally
covariant scalar concomitant `Q` of weight `s` in dimension `4`. -/
theorem conformalScalarDiff_of_isConformallyCovariantScalar {s : ℤ}
    {Q : ContMDiffNondegenerateMetric (I := I) (M := M) → M → ℝ}
    (hQ : IsConformallyCovariantScalar (I := I) (M := M) s Q)
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)
    (hdim : Module.finrank ℝ E = 4) {x : M}
    (hW : (g₀.conformalScale Θ hΘ hΘ_pos).weylScalar x ≠ 0)
    (hQw : MDiffAt (Q (g₀.conformalScale Θ hΘ hΘ_pos)) x) :
    (conformalScalarDiff g₀) s (Q g₀) x =
      Θ x ^ s •
        (conformalScalarDiff (g₀.conformalScale Θ hΘ hΘ_pos)) s
          (Q (g₀.conformalScale Θ hΘ hΘ_pos)) x :=
  (conformalScalarDiff_conformalScale g₀) Θ hΘ hΘ_pos hdim s hW hQw
    (Eventually.of_forall fun y ↦ hQ g₀ Θ hΘ hΘ_pos y)

/-- Additivity of `conformalScalarDiff s` on functions differentiable at `x`. -/
theorem conformalScalarDiff_add (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (s : ℤ)
    {w₁ w₂ : M → ℝ} {x : M} (hw₁ : MDiffAt w₁ x) (hw₂ : MDiffAt w₂ x) :
    (conformalScalarDiff g) s (w₁ + w₂) x =
      (conformalScalarDiff g) s w₁ x + (conformalScalarDiff g) s w₂ x := by
  ext v; simp only [conformalScalarDiff_apply, mvfderiv_add hw₁ hw₂, _root_.add_apply, Pi.add_apply]
  ring

/-- Constant scalar linearity of `conformalScalarDiff s` on functions differentiable at `x`. -/
theorem conformalScalarDiff_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (s : ℤ)
    (c : ℝ) {w : M → ℝ} {x : M} (hw : MDiffAt w x) :
    (conformalScalarDiff g) s (c • w) x = c • (conformalScalarDiff g) s w x := by
  have hc : c • w = (fun _ ↦ c) * w := rfl
  ext v; rw [conformalScalarDiff_apply, hc, mvfderiv_mul mdifferentiableAt_const hw]
  simp only [mvfderiv_const, _root_.add_apply, smul_apply, _root_.zero_apply, Pi.mul_apply,
    conformalScalarDiff_apply, smul_eq_mul]; ring

/-- **Generalized Leibniz rule for `conformalScalarDiff`**: when
`s = s₁ + s₂`, `D^s_a(w₁ w₂) = (D^{s₁}_a w₁) w₂ + w₁ (D^{s₂}_a w₂)`. -/
theorem conformalScalarDiff_mul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {s s₁ s₂ : ℤ} (hs : s = s₁ + s₂) {w₁ w₂ : M → ℝ} {x : M}
    (hw₁ : MDiffAt w₁ x) (hw₂ : MDiffAt w₂ x) (a : TangentSpace I x) :
    (conformalScalarDiff g) s (w₁ * w₂) x a =
      (conformalScalarDiff g) s₁ w₁ x a * w₂ x + w₁ x * (conformalScalarDiff g) s₂ w₂ x a := by
  rw [conformalScalarDiff_apply, conformalScalarDiff_apply, conformalScalarDiff_apply,
    mvfderiv_mul hw₁ hw₂, _root_.add_apply, smul_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
    smul_eq_mul, hs, Int.cast_add]; ring

end ScalarConformalDiff

/-! ### 5. Subsection 3.3: The Conformally Invariant $\mathcal{C}$-Connection -/

section CConnection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private def cConnectionFun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x := by
  classical exact if MDiffAt (T% Y) x then g.weylConnection (lambdaForm g) Y x else 0

private lemma isCovariantDerivativeOn_cConnectionFun
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsCovariantDerivativeOn E (cConnectionFun g) Set.univ where
  add {Y Y'} x hY hY' _ := by
    have hsum : MDiffAt (T% (Y + Y')) x := mdifferentiableAt_add_section hY hY'
    simp only [cConnectionFun, ite_eq_left hsum, ite_eq_left hY, ite_eq_left hY']
    exact (g.weylConnection (lambdaForm g)).isCovariantDerivativeOnUniv.add hY hY'
  leibniz {Y f x} hY hf _ := by
    have hsmul : MDiffAt (T% (f • Y)) x := hf.smul_section hY
    simp only [cConnectionFun, ite_eq_left hsmul, ite_eq_left hY]
    exact (g.weylConnection (lambdaForm g)).isCovariantDerivativeOnUniv.leibniz hY hf

/-- The **$\mathcal{C}$-connection** of `(M, g)`: the bundled covariant derivative agreeing with
`g.weylConnection (lambdaForm g)` on vector fields differentiable at the evaluation point and
vanishing on vector fields not differentiable there. -/
def cConnection (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  ⟨cConnectionFun g, isCovariantDerivativeOn_cConnectionFun g⟩
theorem cConnection_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Y : Π x : M, TangentSpace I x) (x : M) :
    (cConnection g) Y x =
      let _ := Classical.propDecidable (MDiffAt (T% Y) x)
      if MDiffAt (T% Y) x then g.weylConnection (lambdaForm g) Y x else 0 := by
  classical change cConnectionFun g Y x = _; simp [cConnectionFun]

/-- On every vector field `Y` differentiable at `x`, `(cConnection g) Y x` coincides with
`g.weylConnection (lambdaForm g) Y x`. -/
theorem cConnection_apply_of_mdiffAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    (cConnection g) Y x = g.weylConnection (lambdaForm g) Y x := by
  change cConnectionFun g Y x = _; simp [cConnectionFun, hY]

/-- On a vector field `Y` not differentiable at `x`, `(cConnection g) Y x = 0`. -/
@[simp] theorem cConnection_eq_zero_of_not_mdiffAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : ¬ MDiffAt (T% Y) x) :
    (cConnection g) Y x = 0 := by
  change cConnectionFun g Y x = 0; simp [cConnectionFun, hY]

/-- Whenever `(lambdaForm g) = 0` everywhere on `M`, `(cConnection g) = g.leviCivitaConnection`. -/
theorem cConnection_eq_leviCivitaConnection_of_lambdaForm_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (hΛ : ∀ x, (lambdaForm g) x = 0) :
    (cConnection g) = g.leviCivitaConnection := by
  ext Y x v; by_cases hY : MDiffAt (T% Y) x
  · rw [(cConnection_apply_of_mdiffAt g) hY, g.weylConnection_apply,
      conformalTransitionTensor_apply, hΛ x]; simp
  · rw [(cConnection_eq_zero_of_not_mdiffAt g) hY,
      g.leviCivitaConnection_eq_zero_of_not_mdifferentiableAt hY]

/-- On any Einstein pseudo-Riemannian manifold `(M, g)`,
`cConnection g = g.leviCivitaConnection`. -/
theorem cConnection_eq_leviCivitaConnection_of_isEinstein
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : g.IsEinstein) :
    cConnection g = g.leviCivitaConnection :=
  cConnection_eq_leviCivitaConnection_of_lambdaForm_eq_zero g (lambdaForm_eq_zero_of_isEinstein hg)

/-- The transition tensor between `cConnection g` and `g.weylConnection (lambdaForm g)` vanishes. -/
@[simp] theorem difference_cConnection_weylConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (cConnection g).difference (g.weylConnection (lambdaForm g)) x = 0 := by
  ext w v
  rw [CovariantDerivative.difference_apply_eq_extend,
    cConnection_apply_of_mdiffAt g (mdifferentiableAt_extend I E w), sub_self]; rfl

/-- The $\mathcal{C}$-connection is torsion-free (`(cConnection g).torsion = 0`). -/
@[simp] theorem torsion_cConnection_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : (cConnection g).torsion = 0 := by
  rw [← CovariantDerivative.isTorsionFree_iff_torsion_eq_zero,
    CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  rw [cConnection_apply_of_mdiffAt g hY, cConnection_apply_of_mdiffAt g hX]
  exact ((CovariantDerivative.isTorsionFree_iff _).1
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (g.torsion_weylConnection_eq_zero (lambdaForm g)))) hX hY

/-- On any Weyl-nondegenerate manifold `(M, g)`, `cConnection g` is `C^∞`. -/
theorem contMDiffCovariantDerivative_cConnection
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsWeylNondegenerate g) :
    ContMDiffCovariantDerivative (cConnection g) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    have hσ' : CMDiff ∞ (T% σ) := (contMDiffOn_univ.mp hσ).of_le (by simp)
    refine ((g.contMDiffCovariantDerivative_weylConnection
      (contMDiff_lambdaForm hg)).contMDiff.contMDiff hσ).congr fun x _ ↦
        congrArg _ (cConnection_apply_of_mdiffAt g ((hσ' x).mdifferentiableAt (by simp)))

/-- The induced 1-form connection of `cConnection g` coincides unconditionally with that of
`g.weylConnection (lambdaForm g)`. -/
@[simp] theorem hom_trivial_cConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (x : M) :
    (cConnection g).hom (CovariantDerivative.trivial ℝ) α x =
      (g.weylConnection (lambdaForm g)).hom (CovariantDerivative.trivial ℝ) α x := by
  by_cases hα : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (α y)) x
  · ext v u
    rw [(cConnection g).hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα v u,
      (g.weylConnection (lambdaForm g)).hom_apply_eq_extend (CovariantDerivative.trivial ℝ) hα v u,
      cConnection_apply_of_mdiffAt g (mdifferentiableAt_extend I E u)]
  · rw [(cConnection g).hom_eq_zero_of_not_mdifferentiableAt (CovariantDerivative.trivial ℝ) hα,
      (g.weylConnection (lambdaForm g)).hom_eq_zero_of_not_mdifferentiableAt
        (CovariantDerivative.trivial ℝ) hα]

/-- **Transition tensor of the $\mathcal{C}$-connection**:
`Γ[𝒞, ∇]^c_{ab} = g^{cd} g_{ab} Λ_d - δ_b^c Λ_a - δ_a^c Λ_b`. -/
theorem difference_cConnection_leviCivitaConnection
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (b a : TangentSpace I x) :
    (cConnection g).difference g.leviCivitaConnection x b a =
      g x a b • g.sharp x (lambdaForm g x) - lambdaForm g x a • b - lambdaForm g x b • a := by
  rw [CovariantDerivative.difference_apply_eq_extend, _root_.sub_apply,
    cConnection_apply_of_mdiffAt g (mdifferentiableAt_extend I E b), g.weylConnection_apply,
    extend_apply_self, conformalTransitionTensor_apply, g.apply_comm x b a]; abel

section CConnectionCurvature
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : IsWeylNondegenerate g)
include hg

/-- Curvature tensor transfer between `cConnection g` and `g.weylConnection (lambdaForm g)`. -/
theorem curvatureTensor_cConnection_eq_weylConnection (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
    (cConnection g).curvatureTensor x = (g.weylConnection (lambdaForm g)).curvatureTensor x := by
  intro _ _
  exact CovariantDerivative.curvatureTensor_congr (cConnection g)
    (fun σ hσ y ↦ cConnection_apply_of_mdiffAt g ((hσ y).mdifferentiableAt (by simp))) x

/-- `paperCurvatureEndo` transfer between `cConnection g` and `g.weylConnection (lambdaForm g)`. -/
theorem paperCurvatureEndo_cConnection_eq_weylConnection (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
    paperCurvatureEndo (cConnection g) x =
      paperCurvatureEndo (g.weylConnection (lambdaForm g)) x := by
  intro _ _
  rw [paperCurvatureEndo_def, paperCurvatureEndo_def,
    curvatureTensor_cConnection_eq_weylConnection hg x]

/-- Ricci tensor transfer between `cConnection g` and `g.weylConnection (lambdaForm g)`. -/
theorem ricciTensor_cConnection_eq_weylConnection (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
    (cConnection g).ricciTensor x = (g.weylConnection (lambdaForm g)).ricciTensor x := by
  intro _ _; ext u v
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
    curvatureTensor_cConnection_eq_weylConnection hg x]

/-- Scalar curvature transfer between `cConnection g` and `g.weylConnection (lambdaForm g)`. -/
theorem scalarCurvature_cConnection_eq_weylConnection (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
    g.scalarCurvature (cConnection g) x =
      g.scalarCurvature (g.weylConnection (lambdaForm g)) x := by
  intro _ _
  rw [g.scalarCurvature_def, g.scalarCurvature_def,
    ricciTensor_cConnection_eq_weylConnection hg x]

/-- **Curvature expansion of `(cConnection g).curvatureTensor`** in terms of
`g.leviCivitaConnection` and `(𝒞_a Λ)_b`. -/
theorem curvatureTensor_cConnection (x : M) (a b c : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (cConnection g).curvatureTensor x a b c =
      g.leviCivitaConnection.curvatureTensor x a b c -
        (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a c • b +
        (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b c • a -
        ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b -
          (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a) • c +
        g x b c • g.sharp x
          ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a) -
        g x a c • g.sharp x
          ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b) +
        (lambdaForm g x a * lambdaForm g x c -
          g x (g.sharp x (lambdaForm g x)) (g.sharp x (lambdaForm g x)) * g x a c) • b -
        (lambdaForm g x b * lambdaForm g x c -
          g x (g.sharp x (lambdaForm g x)) (g.sharp x (lambdaForm g x)) * g x b c) • a -
        (lambdaForm g x a * g x b c - lambdaForm g x b * g x a c) •
          g.sharp x (lambdaForm g x) := by
  intro _
  let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
  rw [curvatureTensor_cConnection_eq_weylConnection hg x,
    g.curvatureTensor_weylConnection (contMDiff_lambdaForm hg) x a b c]
  simp only [hom_trivial_cConnection g]

/-- **Curvature expansion of `paperCurvatureEndo (cConnection g)`**:
`ℛ_{abc}{}^d = R_{abc}{}^d - 2 Λ^d Λ_{[b} g_{a]c}`
`+ 2 δ_{[a}{}^d (Λ_{b]} Λ_c - g_{b]c} |Λ|^2 - 𝒞_{b]} Λ_c) + 2 δ_c{}^d 𝒞_{[a} Λ_{b]}`
`- 2 g^{de} g_{c[b} 𝒞_{a]} Λ_e`. -/
theorem paperCurvatureEndo_cConnection (x : M) (a b c : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    paperCurvatureEndo (cConnection g) x a b c =
      paperCurvatureEndo g.leviCivitaConnection x a b c -
        (lambdaForm g x b * g x a c - lambdaForm g x a * g x b c) •
          g.sharp x (lambdaForm g x) +
        (lambdaForm g x b * lambdaForm g x c -
          g x b c * g x (g.sharp x (lambdaForm g x)) (g.sharp x (lambdaForm g x)) -
          (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b c) • a -
        (lambdaForm g x a * lambdaForm g x c -
          g x a c * g x (g.sharp x (lambdaForm g x)) (g.sharp x (lambdaForm g x)) -
          (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a c) • b +
        ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b -
          (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a) • c -
        (g x c b • g.sharp x
            ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a) -
          g x c a • g.sharp x
            ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b)) := by
  intro _
  rw [paperCurvatureEndo_apply, curvatureTensor_cConnection hg x a b c,
    paperCurvatureEndo_apply, g.apply_comm x c b, g.apply_comm x c a]; module

end CConnectionCurvature

section CConnectionConformalInvariance
variable (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
  (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ y, 0 < Θ y)

/-- **Pointwise conformal invariance of the $\mathcal{C}$-connection via transition tensors**:
in dimension `4`, at every point `x` where
`g₀.weylScalar x ≠ 0`, `Γ[𝒞_g, 𝒞_{g₀}]_x = 0`. -/
theorem difference_cConnection_conformalScale (hdim : Module.finrank ℝ E = 4) {x : M}
    (hx : g₀.weylScalar x ≠ 0) :
    (cConnection (g₀.conformalScale Θ hΘ hΘ_pos)).difference (cConnection g₀) x = 0 := by
  let g := g₀.conformalScale Θ hΘ hΘ_pos; let Υ := logDerivForm (I := I) Θ
  rw [difference_trans (cConnection g) g.leviCivitaConnection (cConnection g₀) x,
    difference_trans g.leviCivitaConnection g₀.leviCivitaConnection
      (cConnection g₀) x,
    difference_symm (cConnection g₀) g₀.leviCivitaConnection x]
  ext c b; simp only [_root_.add_apply, _root_.neg_apply, _root_.zero_apply]
  have h1 : (cConnection g).difference g.leviCivitaConnection x c b =
      -g₀.conformalTransitionTensor (lambdaForm g) x c b := by
    rw [difference_cConnection_leviCivitaConnection g x c b,
      ← (conformalTransitionTensor_conformalScale g₀) Θ hΘ hΘ_pos (lambdaForm g) x]
    change _ = -g.conformalTransitionTensor (lambdaForm g) x c b
    rw [conformalTransitionTensor_apply, g.apply_comm x c b]; abel
  have h2 : g.leviCivitaConnection.difference g₀.leviCivitaConnection x c b =
      g₀.conformalTransitionTensor Υ x c b := by
    rw [difference_leviCivitaConnection_conformalScale g₀ Θ hΘ hΘ_pos x c b,
      (conformalTransitionTensor_conformalScale g₀) Θ hΘ hΘ_pos Υ x]
  have h3 : -((cConnection g₀).difference g₀.leviCivitaConnection x c b) =
      g₀.conformalTransitionTensor (lambdaForm g₀) x c b := by
    rw [difference_cConnection_leviCivitaConnection g₀ x c b, conformalTransitionTensor_apply,
      g₀.apply_comm x c b]; abel
  have hΥ : Υ x = (lambdaForm g - lambdaForm g₀) x :=
    logDerivForm_eq_lambdaForm_sub_of_base g₀ Θ hΘ hΘ_pos hdim hx
  have hΥ_ct : g₀.conformalTransitionTensor Υ x c b =
      g₀.conformalTransitionTensor (lambdaForm g - lambdaForm g₀) x c b := by
    simp only [conformalTransitionTensor_apply, hΥ]
  rw [h1, h2, h3, hΥ_ct, (conformalTransitionTensor_sub g₀)]; simp only [_root_.sub_apply]; abel

/-- Pointwise section evaluation of `difference_cConnection_conformalScale`: in dimension `4`, at
any point `x` with `g₀.weylScalar x ≠ 0`, `cConnection (Θ^2 g₀) Y x = cConnection g₀ Y x`. -/
theorem cConnection_conformalScale_apply (hdim : Module.finrank ℝ E = 4) {x : M}
    (hx : g₀.weylScalar x ≠ 0) (Y : Π y : M, TangentSpace I y) :
    cConnection (g₀.conformalScale Θ hΘ hΘ_pos) Y x = cConnection g₀ Y x := by
  by_cases hY : MDiffAt (T% Y) x
  · have hdiff := (cConnection (g₀.conformalScale Θ hΘ hΘ_pos)).difference_apply (cConnection g₀) hY
    rw [difference_cConnection_conformalScale g₀ Θ hΘ hΘ_pos hdim hx, _root_.zero_apply] at hdiff
    exact sub_eq_zero.mp hdiff.symm
  · rw [cConnection_eq_zero_of_not_mdiffAt (g₀.conformalScale Θ hΘ hΘ_pos) hY,
      cConnection_eq_zero_of_not_mdiffAt g₀ hY]

/-- **Global conformal invariance of the $\mathcal{C}$-connection**: on any 4-dimensional
Weyl-nondegenerate
pseudo-Riemannian manifold `(M, g₀)`, `cConnection (Θ^2 g₀) = cConnection g₀`. -/
theorem cConnection_conformalScale (hdim : Module.finrank ℝ E = 4)
    (hg₀ : IsWeylNondegenerate g₀) :
    cConnection (g₀.conformalScale Θ hΘ hΘ_pos) = cConnection g₀ := by
  ext Y x v; rw [cConnection_conformalScale_apply g₀ Θ hΘ hΘ_pos hdim (hg₀ x) Y]

/-- **Conformal invariance of `(cConnection g).curvatureTensor` (Remark 1)** in dimension `4`. -/
theorem curvatureTensor_cConnection_conformalScale (hdim : Module.finrank ℝ E = 4)
    (hg₀ : IsWeylNondegenerate g₀) :
    let _ := contMDiffCovariantDerivative_cConnection hg₀
    let _ := contMDiffCovariantDerivative_cConnection
      ((isWeylNondegenerate_conformalScale_iff g₀ Θ hΘ hΘ_pos (by omega)).2 hg₀)
    (cConnection (g₀.conformalScale Θ hΘ hΘ_pos)).curvatureTensor =
      (cConnection g₀).curvatureTensor := by
  intro _ _; funext x
  exact CovariantDerivative.curvatureTensor_congr
    (cConnection (g₀.conformalScale Θ hΘ hΘ_pos))
    (fun σ _ y ↦ cConnection_conformalScale_apply g₀ Θ hΘ hΘ_pos hdim (hg₀ y) σ) x

/-- **Conformal invariance of `paperCurvatureEndo` of `cConnection` (Remark 1)** (`ℛ̃ = ℛ`). -/
theorem paperCurvatureEndo_cConnection_conformalScale (hdim : Module.finrank ℝ E = 4)
    (hg₀ : IsWeylNondegenerate g₀) :
    let _ := contMDiffCovariantDerivative_cConnection hg₀
    let _ := contMDiffCovariantDerivative_cConnection
      ((isWeylNondegenerate_conformalScale_iff g₀ Θ hΘ hΘ_pos (by omega)).2 hg₀)
    paperCurvatureEndo (cConnection (g₀.conformalScale Θ hΘ hΘ_pos)) =
      paperCurvatureEndo (cConnection g₀) := by
  intro _ _; funext x
  rw [paperCurvatureEndo_def, paperCurvatureEndo_def,
    congrFun (curvatureTensor_cConnection_conformalScale g₀ Θ hΘ hΘ_pos hdim hg₀) x]

/-- **Conformal invariance of `(cConnection g).ricciTensor` (Remark 1)** (`ℛ̃_{ab} = ℛ_{ab}`). -/
theorem ricciTensor_cConnection_conformalScale (hdim : Module.finrank ℝ E = 4)
    (hg₀ : IsWeylNondegenerate g₀) :
    let _ := contMDiffCovariantDerivative_cConnection hg₀
    let _ := contMDiffCovariantDerivative_cConnection
      ((isWeylNondegenerate_conformalScale_iff g₀ Θ hΘ hΘ_pos (by omega)).2 hg₀)
    (cConnection (g₀.conformalScale Θ hΘ hΘ_pos)).ricciTensor =
      (cConnection g₀).ricciTensor := by
  intro _ _; funext x; ext u v
  rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
    congrFun (curvatureTensor_cConnection_conformalScale g₀ Θ hΘ hΘ_pos hdim hg₀) x]

end CConnectionConformalInvariance

/-- Equivalence-relation form of `cConnection_conformalScale`: conformally related 4-dimensional
Weyl-nondegenerate metrics share the exact same bundled `cConnection`. -/
theorem cConnection_eq_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (hdim : Module.finrank ℝ E = 4)
    (hg₀ : IsWeylNondegenerate g₀) : cConnection g = cConnection g₀ := by
  rcases (areConformallyRelated_iff g g₀).1 h with ⟨Θ, hΘ, hΘ_pos, rfl⟩
  exact cConnection_conformalScale g₀ Θ hΘ hΘ_pos hdim hg₀

end CConnection

end

end Papers.arxiv_2409_17949
