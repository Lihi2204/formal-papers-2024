module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu De, Uday Chand De, and Aydin Gezer, "Investigations on a Riemannian manifold with a
semi-symmetric non-metric connection and gradient solitons", arXiv:2402.15846,
https://arxiv.org/abs/2402.15846 (Kragujevac J. Math. 49(3) (2025), 387–400). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_15846.Preliminaries
public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gradient Ricci and Yamabe Solitons with a Semi-Symmetric Non-Metric Connection

This module formalizes gradient Ricci solitons and gradient Yamabe solitons on a three-dimensional
smooth Riemannian manifold `(M, g)` equipped with a unit parallel vector field `ξ` (with respect to
the Levi-Civita connection `∇`) and its associated Agashe–Chafle semi-symmetric non-metric
connection `∇̂_U V = ∇_U V + ⟪V, ξ⟫ U`.

## Main declarations

* `Papers.arxiv_2402_15846.mvfderiv_mvfderiv_xi_of_linear_hessian`,
  `Papers.arxiv_2402_15846.curvatureTensor_mgradient_of_linear_hessian`,
  `Papers.arxiv_2402_15846.mvfderiv_coeff_xi_eq_zero_of_linear_hessian`,
  `Papers.arxiv_2402_15846.mvfderiv_coeff_add_eq_zero_of_linear_hessian`.
* `Papers.arxiv_2402_15846.IsGradientRicciSolitonOp`,
  `Papers.arxiv_2402_15846.isGradientRicciSolitonOp_iff`,
  `Papers.arxiv_2402_15846.IsGradientRicciSolitonTensor`,
  `Papers.arxiv_2402_15846.isGradientRicciSolitonTensor_iff`,
  `Papers.arxiv_2402_15846.gradientRicciSolitonOp_mvfderiv_xi`,
  `Papers.arxiv_2402_15846.gradientRicciSolitonOp_leviCivita_mgradient`,
  `Papers.arxiv_2402_15846.gradientRicciSolitonOp_mvfderiv_scalarCurvature`,
  `Papers.arxiv_2402_15846.repaired_theorem_4_1_gradientRicciSolitonOp_of_const_scalarCurvature`,
  `Papers.arxiv_2402_15846.repaired_theorem_4_1_gradientRicciSolitonOp_of_const_potential`,
  `Papers.arxiv_2402_15846.gradientRicciSolitonTensor_mgradient_parallel_xi`,
  `Papers.arxiv_2402_15846.gradientRicciSolitonTensor_scalarCurvature_eq`.
* `Papers.arxiv_2402_15846.IsGradientYamabeSolitonOp`,
  `Papers.arxiv_2402_15846.isGradientYamabeSolitonOp_iff`,
  `Papers.arxiv_2402_15846.IsGradientYamabeSolitonTensor`,
  `Papers.arxiv_2402_15846.isGradientYamabeSolitonTensor_iff`,
  `Papers.arxiv_2402_15846.gradientYamabeSolitonOp_mvfderiv_xi_and_parallel_mgradient`,
  `Papers.arxiv_2402_15846.theorem_5_1_gradientYamabeSolitonOp`,
  `Papers.arxiv_2402_15846.theorem_5_1_gradientYamabeSolitonOp_and`,
  `Papers.arxiv_2402_15846.theorem_5_1_gradientYamabeSolitonTensor`,
  `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_killing`,
  `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_repaired`,
  `Papers.arxiv_2402_15846.corollary_5_1_gradientYamabeSolitonOp_const_potential`.

## Source correspondence

- `main.tex` lines 87–115, 400–530: `a4`, `c1`, `a6`, `4.1`, Theorem 4.1 (`tc1`), Theorem 5.1
  (`thm4.1`), and Corollary 5.1 (`tccc1`). See `README.md#formalization-notes` for full notes on
  the operator vs. tensor formulations and amended classifications.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2402_15846

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section LinearHessianCurvature

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma inner_orthoProj_right {ξ : Π x : M, TangentSpace I x} (x : M)
    {u : TangentSpace I x} (hu : ⟪u, ξ x⟫_ℝ = 0) (w : TangentSpace I x) :
    ⟪u, orthoProj I ξ x w⟫_ℝ = ⟪u, w⟫_ℝ := by
  rw [orthoProj_apply, inner_sub_right, real_inner_smul_right, hu, mul_zero, sub_zero]

omit [T2Space M] in
private lemma exists_unit_ortho_xi_and (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) (u : TangentSpace I x) :
    ∃ v : TangentSpace I x, ⟪v, ξ x⟫_ℝ = 0 ∧ ⟪u, v⟫_ℝ = 0 ∧ ⟪v, v⟫_ℝ = 1 := by
  by_cases hu : u = 0
  · obtain ⟨e₁, _, he₁ξ, _, he₁e₁, _, _⟩ := exists_unit_ortho_xi hdim hξ x
    exact ⟨e₁, he₁ξ, by simp [hu], he₁e₁⟩
  · have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := by
      rw [TauCeti.finrank_tangentSpace, hdim]
    let S : Submodule ℝ (TangentSpace I x) := (ℝ ∙ u) ⊔ (ℝ ∙ ξ x)
    have hS : Module.finrank ℝ S ≤ 2 := by
      have hd : Module.finrank ℝ S + Module.finrank ℝ ↥((ℝ ∙ u) ⊓ (ℝ ∙ ξ x)) =
          Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ ξ x) :=
        Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ u) (ℝ ∙ ξ x)
      rw [finrank_span_singleton hu, finrank_span_singleton (hξ.ne_zero x)] at hd; omega
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    let b := stdOrthonormalBasis ℝ Sᗮ
    let i₀ : Fin (Module.finrank ℝ Sᗮ) := ⟨0, by omega⟩
    refine ⟨(b i₀ : TangentSpace I x), ?_, ?_, b.inner_eq_one i₀⟩
    · rw [real_inner_comm]
      exact (b i₀).2 (ξ x) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (ξ x)))
    · exact (b i₀).2 u (Submodule.mem_sup_left (Submodule.mem_span_singleton_self u))

omit [T2Space M] in
/-- If `∇_v (grad f) = α v + β ⟪v, ξ⟫ ξ` for unit parallel `ξ`, then
`d (df(ξ))_x v = (α x + β x) ⟪v, ξ x⟫`. -/
theorem mvfderiv_mvfderiv_xi_of_linear_hessian
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α β : M → ℝ}
    (hgrad : ∀ y (v : TangentSpace I y),
      leviCivitaConnection I M (mgradient I f) y v = α y • v + β y • (⟪v, ξ y⟫_ℝ • ξ y))
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ mvfderiv I f y (ξ y)) x v = (α x + β x) * ⟪v, ξ x⟫_ℝ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hfun : (fun y ↦ mvfderiv I f y (ξ y)) = fun y ↦ ⟪mgradient I f y, ξ y⟫_ℝ :=
    funext fun y ↦ (inner_mgradient (I := I) (f := f) (x := y) (ξ y)).symm
  have hcov := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) (hG.mdifferentiable (by simp) x)
    (hξ.contMDiff.mdifferentiable (by simp) x)
  simp only [FiberBundle.extend_apply_self] at hcov
  rw [hfun, hcov, hgrad x v, hξ.leviCivita_eq_zero x, zero_apply, inner_zero_right, add_zero,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    hξ.inner_self x]
  ring

/-- For smooth `f` satisfying `∇_v (grad f) = α v + β ⟪v, ξ⟫ ξ` with `α, β` differentiable at `x`
and `ξ` unit parallel, `R(u, v) (grad f) = (u α) v - (v α) u + ((u β) ⟪v, ξ⟫ - (v β) ⟪u, ξ⟫) ξ`. -/
theorem curvatureTensor_mgradient_of_linear_hessian
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α β : M → ℝ} {x : M} (hα : MDiffAt α x) (hβ : MDiffAt β x)
    (hgrad : ∀ y (v : TangentSpace I y),
      leviCivitaConnection I M (mgradient I f) y v = α y • v + β y • (⟪v, ξ y⟫_ℝ • ξ y))
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I α x u • v - mvfderiv I α x v • u +
        (mvfderiv I β x u * ⟪v, ξ x⟫_ℝ - mvfderiv I β x v * ⟪u, ξ x⟫_ℝ) • ξ x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  have hG : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hstep (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ cov (mgradient I f) y (B y)) x (A x) = α x • cov B x (A x) +
        mvfderiv I α x (A x) • B x +
          (β x * ⟪cov B x (A x), ξ x⟫_ℝ + ⟪B x, ξ x⟫_ℝ * mvfderiv I β x (A x)) • ξ x := by
    let φ : M → ℝ := fun y ↦ β y * ⟪B y, ξ y⟫_ℝ
    have hBξ_sm : CMDiff ∞ (fun y ↦ ⟪B y, ξ y⟫_ℝ) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (b := id) hB hξ.contMDiff
    have hBξd : MDiffAt (fun y ↦ ⟪B y, ξ y⟫_ℝ) x := hBξ_sm.mdifferentiableAt (by simp)
    have hφd : MDiffAt φ x := hβ.mul hBξd
    have hBd := hB.mdifferentiable (by simp) x
    have hξd := hξ.contMDiff.mdifferentiable (by simp) x
    have hsec : (fun y ↦ cov (mgradient I f) y (B y)) = α • B + φ • ξ :=
      funext fun y ↦ (hgrad y (B y)).trans (by rw [smul_smul]; rfl)
    have hinner := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq A hBd hξd
    have hdφ : mvfderiv I φ x (A x) =
        β x * ⟪cov B x (A x), ξ x⟫_ℝ + ⟪B x, ξ x⟫_ℝ * mvfderiv I β x (A x) := by
      have hm := congrArg (fun L ↦ L (A x)) (mvfderiv_mul hβ hBξd)
      simp only [add_apply, smul_apply, smul_eq_mul] at hm
      change mvfderiv I φ x (A x) = β x * mvfderiv I (fun y ↦ ⟪B y, ξ y⟫_ℝ) x (A x) +
        ⟪B x, ξ x⟫_ℝ * mvfderiv I β x (A x) at hm
      rw [hinner] at hm; dsimp only at hm
      rwa [hξ.leviCivita_eq_zero x, zero_apply, inner_zero_right, add_zero] at hm
    rw [hsec, cov.isCovariantDerivativeOnUniv.add (hα.smul_section hBd) (hφd.smul_section hξd),
      add_apply, cov.covariantDerivative_smul_section_apply hα hBd (A x),
      cov.covariantDerivative_smul_section_apply hφd hξd (A x),
      hξ.leviCivita_eq_zero x, zero_apply, smul_zero, zero_add, hdφ]
  have htor : cov V x (U x) - cov U x (V x) - VectorField.mlieBracket I U V x = 0 := by
    have ht := congrArg (fun T ↦ T x (U x) (V x)) (torsion_leviCivitaConnection_eq_zero I (M := M))
    rw [cov.torsion_apply (hU.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))] at ht
    simpa only [Pi.zero_apply, LinearMap.zero_apply, zero_apply] using ht
  rw [cov.curvatureTensor_apply x hU hV hG, cov.curvatureOperator_apply, hstep U V hU hV,
    hstep V U hV hU, hgrad x (VectorField.mlieBracket I U V x), (sub_eq_zero.mp htor).symm]
  simp only [inner_sub_left, sub_smul, smul_sub]; module

/-- Under `∇_v (grad f) = α v + β ⟪v, ξ⟫ ξ` in dimension `3`, `d α_x (ξ x) = 0`. -/
theorem mvfderiv_coeff_xi_eq_zero_of_linear_hessian (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α β : M → ℝ} {x : M} (hα : MDiffAt α x) (hβ : MDiffAt β x)
    (hgrad : ∀ y (v : TangentSpace I y),
      leviCivitaConnection I M (mgradient I f) y v = α y • v + β y • (⟪v, ξ y⟫_ℝ • ξ y)) :
    mvfderiv I α x (ξ x) = 0 := by
  obtain ⟨e₁, _, he₁ξ, _, he₁e₁, _, _⟩ := exists_unit_ortho_xi hdim hξ x
  have hR := curvatureTensor_leviCivita_parallel_right hξ.contMDiff hξ.leviCivita_eq_zero
    x e₁ (mgradient I f x)
  rw [curvatureTensor_mgradient_of_linear_hessian hξ hf hα hβ hgrad e₁ (ξ x)] at hR
  have hinner := congrArg (fun w ↦ ⟪w, e₁⟫_ℝ) hR
  simp only [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left,
    he₁ξ, he₁e₁, real_inner_comm e₁ (ξ x)] at hinner; linarith

/-- Under `∇_v (grad f) = α v + β ⟪v, ξ⟫ ξ`, `u α + u β = 0` whenever `⟪u, ξ x⟫ = 0`. -/
theorem mvfderiv_coeff_add_eq_zero_of_linear_hessian
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α β : M → ℝ} {x : M} (hα : MDiffAt α x) (hβ : MDiffAt β x)
    (hgrad : ∀ y (v : TangentSpace I y),
      leviCivitaConnection I M (mgradient I f) y v = α y • v + β y • (⟪v, ξ y⟫_ℝ • ξ y))
    {u : TangentSpace I x} (hu : ⟪u, ξ x⟫_ℝ = 0) :
    mvfderiv I α x u + mvfderiv I β x u = 0 := by
  have hR := curvatureTensor_leviCivita_parallel_right hξ.contMDiff hξ.leviCivita_eq_zero
    x u (mgradient I f x)
  rw [curvatureTensor_mgradient_of_linear_hessian hξ hf hα hβ hgrad u (ξ x)] at hR
  have hinner := congrArg (fun w ↦ ⟪w, ξ x⟫_ℝ) hR
  rw [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, hξ.inner_self x, hu] at hinner; linarith

end LinearHessianCurvature

/-! ### Section 4: Gradient Ricci solitons -/

section GradientRicciSolitons

section
variable (I)

/-- Operator form of a **gradient Ricci soliton** with respect to the Agashe–Chafle
semi-symmetric non-metric connection `∇̂`: `∇̂_u (grad f) = -Q̂ u - λ u` for all `x` and `u`. -/
def IsGradientRicciSolitonOp (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x),
    semiSymmetricNonMetricConnection I M ξ (mgradient I f) x u =
      -((semiSymmetricNonMetricConnection I M ξ).ricciOperator x u) - lam • u

/-- Tensor form of a **gradient Ricci soliton** with respect to `∇̂`:
`(∇̂² f)(u, v) + Riĉ(u, v) + λ ⟪u, v⟫ = 0` for all `x`, `u`, and `v`. -/
def IsGradientRicciSolitonTensor (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    ssnmcHessian I ξ f x u v +
      (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v + lam * ⟪u, v⟫_ℝ = 0

/-- Pointwise unfolding characterization of `Papers.arxiv_2402_15846.IsGradientRicciSolitonOp`. -/
@[simp, grind =]
theorem isGradientRicciSolitonOp_iff (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) :
    IsGradientRicciSolitonOp I ξ f lam ↔
      ∀ (x : M) (u : TangentSpace I x),
        semiSymmetricNonMetricConnection I M ξ (mgradient I f) x u =
          -((semiSymmetricNonMetricConnection I M ξ).ricciOperator x u) - lam • u := Iff.rfl

/-- Pointwise unfolding characterization of `IsGradientRicciSolitonTensor`. -/
@[simp, grind =]
theorem isGradientRicciSolitonTensor_iff (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) :
    IsGradientRicciSolitonTensor I ξ f lam ↔
      ∀ (x : M) (u v : TangentSpace I x), ssnmcHessian I ξ f x u v +
        (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v + lam * ⟪u, v⟫_ℝ = 0 := Iff.rfl

end

omit [T2Space M] in
private lemma mvfderiv_apply_xi_mdifferentiableAt
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    MDiffAt (fun y ↦ mvfderiv I f y (ξ y)) x := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  exact TauCeti.mdifferentiableAt_mvfderiv_apply (hf x) (by simp)
    (hξ.contMDiff.mdifferentiableAt (by simp))

omit [T2Space M] in
private lemma mgradient_parallel_xi_of_ssnmcHessian_symm
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hsymm : ∀ u v : TangentSpace I x, ssnmcHessian I ξ f x u v = ssnmcHessian I ξ f x v u) :
    mgradient I f x = mvfderiv I f x (ξ x) • ξ x := by
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hf.of_le (by simp)).contMDiffAt
  refine ext_inner_right ℝ fun u ↦ ?_
  have h := hsymm u (ξ x)
  rw [ssnmcHessian_apply, ssnmcHessian_apply, hessian_symm x hf2 u (ξ x), hξ.inner_self x,
    one_mul] at h
  have hu : mvfderiv I f x u = ⟪u, ξ x⟫_ℝ * mvfderiv I f x (ξ x) := by linarith
  rw [inner_mgradient, real_inner_smul_left, real_inner_comm u (ξ x), mul_comm, ← hu]

omit [T2Space M] in
private lemma ssnmcHessian_eq_of_mgradient_parallel_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hpar : ∀ y, mgradient I f y = mvfderiv I f y (ξ y) • ξ y)
    (x : M) (u v : TangentSpace I x) :
    ssnmcHessian I ξ f x u v =
      (mvfderiv I (fun y ↦ mvfderiv I f y (ξ y)) x u - mvfderiv I f x u) * ⟪v, ξ x⟫_ℝ := by
  let cov := leviCivitaConnection I M
  let φ : M → ℝ := fun y ↦ mvfderiv I f y (ξ y)
  have hφd : MDiffAt φ x := mvfderiv_apply_xi_mdifferentiableAt hξ hf x
  have hmgrad : mgradient I f = φ • ξ := funext hpar
  rw [ssnmcHessian_apply, hessian_def, hmgrad,
    cov.covariantDerivative_smul_section_apply hφd (hξ.contMDiff.mdifferentiableAt (by simp)) u,
    hξ.leviCivita_eq_zero x, zero_apply, smul_zero, zero_add,
    real_inner_smul_left, real_inner_comm (ξ x) v]
  ring

/-- For an operator-form gradient Ricci soliton in dimension `3` with unit parallel `ξ`,
`df_x (ξ x) = -(2 + λ)`. -/
theorem gradientRicciSolitonOp_mvfderiv_xi (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam) (x : M) :
    mvfderiv I f x (ξ x) = -(2 + lam) := by
  let r : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let φ : M → ℝ := fun y ↦ mvfderiv I f y (ξ y)
  let α : M → ℝ := -((2 : ℝ)⁻¹ • r) - (fun _ ↦ lam) - φ
  let β : M → ℝ := (2 : ℝ)⁻¹ • r - fun _ ↦ 2
  have hgrad (y : M) (v : TangentSpace I y) :
      leviCivitaConnection I M (mgradient I f) y v = α y • v + β y • (⟪v, ξ y⟫_ℝ • ξ y) := by
    have hs := hsol y v
    rw [ssnmc_mgradient_apply, ricciOperator_ssnmc_dim_three_eq hdim hξ y v] at hs
    rw [eq_sub_of_add_eq hs]
    simp only [α, β, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, sub_smul, neg_smul]
    module
  have hr2_d : MDiffAt ((2 : ℝ)⁻¹ • r) x :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiableAt (by simp)).const_smul _
  have hφd : MDiffAt φ x := mvfderiv_apply_xi_mdifferentiableAt hξ hf x
  have hdφ := mvfderiv_mvfderiv_xi_of_linear_hessian hξ hf hgrad x (ξ x)
  rw [hξ.inner_self x, mul_one] at hdφ
  have hdα := mvfderiv_coeff_xi_eq_zero_of_linear_hessian hdim hξ hf
    (hr2_d.neg.sub mdifferentiableAt_const |>.sub hφd) (hr2_d.sub mdifferentiableAt_const) hgrad
  have hsub2 : mvfderiv I (-((2 : ℝ)⁻¹ • r) - fun _ ↦ lam) x (ξ x) = 0 := by
    rw [mvfderiv_sub hr2_d.neg mdifferentiableAt_const, mvfderiv_const, sub_zero, mvfderiv_neg,
      neg_apply, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
      mvfderiv_scalarCurvature_leviCivita_apply_xi hξ x, mul_zero, neg_zero]
  rw [mvfderiv_sub (hr2_d.neg.sub mdifferentiableAt_const) hφd, sub_apply, hsub2, zero_sub,
    neg_eq_zero] at hdα
  change mvfderiv I φ x (ξ x) = 0 at hdα; rw [hdα] at hdφ
  have hsum : α x + β x = -(2 + lam) - φ x := by
    simp only [α, β, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  linarith

/-- For an operator-form gradient Ricci soliton in dimension `3` with unit parallel `ξ`,
`∇_u (grad f) = (2 - r / 2) • orthoProj I ξ x u`. -/
theorem gradientRicciSolitonOp_leviCivita_mgradient (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I f) x u =
      (2 - (leviCivitaConnection I M).scalarCurvature x / 2) • orthoProj I ξ x u := by
  have hs := hsol x u
  rw [ssnmc_mgradient_apply, ricciOperator_ssnmc_dim_three_eq hdim hξ x u,
    gradientRicciSolitonOp_mvfderiv_xi hdim hξ hf hsol x] at hs
  rw [eq_sub_of_add_eq hs, orthoProj_apply]; module

/-- For an operator-form gradient Ricci soliton in dimension `3` with unit parallel `ξ`,
directions orthogonal to `ξ` satisfy `u r = r * (u f)`. -/
theorem gradientRicciSolitonOp_mvfderiv_scalarCurvature (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam)
    (x : M) {u : TangentSpace I x} (hu : ⟪u, ξ x⟫_ℝ = 0) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x u =
      (leviCivitaConnection I M).scalarCurvature x * mvfderiv I f x u := by
  let r : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let α : M → ℝ := (fun _ ↦ (2 : ℝ)) - (2 : ℝ)⁻¹ • r
  let β : M → ℝ := (2 : ℝ)⁻¹ • r - fun _ ↦ 2
  have hgrad (y : M) (w : TangentSpace I y) :
      leviCivitaConnection I M (mgradient I f) y w = α y • w + β y • (⟪w, ξ y⟫_ℝ • ξ y) := by
    rw [gradientRicciSolitonOp_leviCivita_mgradient hdim hξ hf hsol y w, orthoProj_apply]
    simp only [α, β, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; module
  have hr2_d : MDiffAt ((2 : ℝ)⁻¹ • r) x :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiableAt (by simp)).const_smul _
  obtain ⟨v, hvξ, huv, hvv⟩ := exists_unit_ortho_xi_and hdim hξ x u
  have hR1 := curvatureTensor_mgradient_of_linear_hessian hξ hf
    (mdifferentiableAt_const.sub hr2_d) (hr2_d.sub mdifferentiableAt_const) hgrad u v
  have hR2 :=
    curvatureTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u v (mgradient I f x)
  rw [hR1] at hR2
  have hinner := congrArg (fun z ↦ ⟪z, v⟫_ℝ) hR2
  have hα_deriv : mvfderiv I α x u = -(mvfderiv I r x u / 2) := by
    rw [mvfderiv_sub mdifferentiableAt_const hr2_d, mvfderiv_const, zero_sub, neg_apply,
      TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]; ring
  rw [orthoProj_eq_self_of_inner_eq_zero I ξ x hu, orthoProj_eq_self_of_inner_eq_zero I ξ x hvξ,
    inner_orthoProj_right x hu, inner_orthoProj_right x hvξ,
    inner_mgradient_right, inner_mgradient_right] at hinner
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hvv, huv, hvξ, hu] at hinner
  rw [hα_deriv] at hinner; linarith

private lemma scalarCurvature_eq_four_of_leviCivita_mgradient_zero (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam) (x : M)
    (hzero : leviCivitaConnection I M (mgradient I f) x = 0) :
    (leviCivitaConnection I M).scalarCurvature x = 4 := by
  obtain ⟨e₁, _, he₁ξ, _, he₁e₁, _, _⟩ := exists_unit_ortho_xi hdim hξ x
  have hlc := gradientRicciSolitonOp_leviCivita_mgradient hdim hξ hf hsol x e₁
  rw [hzero, zero_apply, orthoProj_eq_self_of_inner_eq_zero I ξ x he₁ξ] at hlc
  have hinner := congrArg (fun w ↦ ⟪w, e₁⟫_ℝ) hlc
  rw [inner_zero_left, real_inner_smul_left, he₁e₁, mul_one] at hinner; linarith

/-- On a connected three-dimensional manifold with unit parallel `ξ`, an operator-form gradient
Ricci soliton of constant Levi-Civita scalar curvature is either Levi-Civita flat (`R = 0`) or has
Einstein SSNMC `∇̂` with `r = 4` and `grad f = -(2 + λ) ξ`. -/
theorem repaired_theorem_4_1_gradientRicciSolitonOp_of_const_scalarCurvature
    [ConnectedSpace M] (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x}
    (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam)
    (hr_const : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨
      ((semiSymmetricNonMetricConnection I M ξ).IsEinstein ∧
        (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 4) ∧
        (∀ x : M, mgradient I f x = -(2 + lam) • ξ x)) := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  by_cases hr0 : (leviCivitaConnection I M).scalarCurvature x₀ = 0
  · refine Or.inl fun x ↦ ?_
    rw [curvatureTensor_leviCivita_eq_zero_iff_scalarCurvature_eq_zero hdim hξ x,
      hr_const x x₀, hr0]
  · refine Or.inr ?_
    have hr_ne (x : M) : (leviCivitaConnection I M).scalarCurvature x ≠ 0 := by
      rw [hr_const x x₀]; exact hr0
    have hgrad (x : M) : mgradient I f x = -(2 + lam) • ξ x := by
      refine ext_inner_right ℝ fun u ↦ ?_
      have hortho : mvfderiv I f x (orthoProj I ξ x u) = 0 := by
        have hsc := gradientRicciSolitonOp_mvfderiv_scalarCurvature hdim hξ hf hsol x
          (inner_orthoProj_xi hξ x u)
        have hrfun : (leviCivitaConnection I M).scalarCurvature =
            fun _ ↦ (leviCivitaConnection I M).scalarCurvature x := funext fun y ↦ hr_const y x
        rw [hrfun, mvfderiv_const, zero_apply] at hsc
        exact (mul_eq_zero.mp hsc.symm).resolve_left (hr_ne x)
      have hv_split : u = orthoProj I ξ x u + ⟪u, ξ x⟫_ℝ • ξ x := by rw [orthoProj_apply]; abel
      rw [inner_mgradient]; conv_lhs => rw [hv_split]
      rw [map_add, map_smul, smul_eq_mul, hortho, zero_add,
        gradientRicciSolitonOp_mvfderiv_xi hdim hξ hf hsol x, real_inner_smul_left,
        real_inner_comm (ξ x) u]; ring
    have hmgrad_fun : mgradient I f = (fun _ : M ↦ -(2 + lam)) • ξ := funext hgrad
    have hr_four (x : M) : (leviCivitaConnection I M).scalarCurvature x = 4 := by
      refine scalarCurvature_eq_four_of_leviCivita_mgradient_zero hdim hξ hf hsol x ?_; ext u
      rw [hmgrad_fun, (leviCivitaConnection I M).covariantDerivative_smul_section_apply
          mdifferentiableAt_const (hξ.contMDiff.mdifferentiableAt (by simp)) u,
        hξ.leviCivita_eq_zero x, zero_apply, mvfderiv_const, zero_apply, smul_zero, zero_smul,
        add_zero]
    exact ⟨(isEinstein_iff _).mpr fun x ↦
      (isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four hdim hξ x).mpr (hr_four x), hr_four, hgrad⟩

/-- For an operator-form gradient Ricci soliton in dimension `3` with unit parallel `ξ` and
constant potential `f` on a nonempty manifold, `λ = -2`, `r = 4`, and `∇̂` is Einstein. -/
theorem repaired_theorem_4_1_gradientRicciSolitonOp_of_const_potential
    [Nonempty M] (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x}
    (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    {f : M → ℝ} {lam : ℝ} (hsol : IsGradientRicciSolitonOp I ξ f lam)
    (hf_const : ∀ x y : M, f x = f y) :
    lam = -2 ∧ (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 4) ∧
      (semiSymmetricNonMetricConnection I M ξ).IsEinstein := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hf_eq : f = fun _ ↦ f x₀ := funext fun y ↦ hf_const y x₀
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := hf_eq ▸ contMDiff_const
  have hxi := gradientRicciSolitonOp_mvfderiv_xi hdim hξ hf_sm hsol x₀
  rw [hf_eq, mvfderiv_const, zero_apply] at hxi
  have hr_four (x : M) : (leviCivitaConnection I M).scalarCurvature x = 4 :=
    scalarCurvature_eq_four_of_leviCivita_mgradient_zero hdim hξ hf_sm hsol x
      (by rw [hf_eq, mgradient_const, (leviCivitaConnection I M).zero, Pi.zero_apply])
  exact ⟨by linarith, hr_four, (isEinstein_iff _).mpr fun x ↦
    (isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four hdim hξ x).mpr (hr_four x)⟩

/-- For a tensor-form gradient Ricci soliton with unit parallel `ξ`, symmetry of the Hessian and
`Riĉ` forces `grad f = df(ξ) • ξ`. -/
theorem gradientRicciSolitonTensor_mgradient_parallel_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonTensor I ξ f lam) (x : M) :
    mgradient I f x = mvfderiv I f x (ξ x) • ξ x := by
  refine mgradient_parallel_xi_of_ssnmcHessian_symm hξ hf fun u v ↦ ?_
  have h1 := hsol x u v; have h2 := hsol x v u
  rw [ricciTensor_ssnmc_comm hξ x v u, real_inner_comm u v] at h2; linarith

/-- For a tensor-form gradient Ricci soliton in dimension `3` with unit parallel `ξ`, `r = -2 λ`,
`r̂ = 2 - 2 λ`, and `ξ (ξ f) - ξ f + 2 + λ = 0`. -/
theorem gradientRicciSolitonTensor_scalarCurvature_eq (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientRicciSolitonTensor I ξ f lam) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = -2 * lam ∧
      (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = 2 - 2 * lam ∧
      mvfderiv I (fun y ↦ mvfderiv I f y (ξ y)) x (ξ x) - mvfderiv I f x (ξ x) + 2 + lam = 0 := by
  have hpar : ∀ y, mgradient I f y = mvfderiv I f y (ξ y) • ξ y :=
    gradientRicciSolitonTensor_mgradient_parallel_xi hξ hf hsol
  obtain ⟨e₁, _, he₁ξ, _, he₁e₁, _, _⟩ := exists_unit_ortho_xi hdim hξ x
  have heq_e₁ := hsol x e₁ e₁
  rw [ssnmcHessian_eq_of_mgradient_parallel_xi hξ hf hpar x e₁ e₁, he₁ξ, mul_zero, zero_add,
    ricciTensor_ssnmc_dim_three_explicit hdim hξ x e₁ e₁, he₁ξ, he₁e₁, mul_zero, mul_zero,
    mul_one, add_zero] at heq_e₁
  have hr : (leviCivitaConnection I M).scalarCurvature x = -2 * lam := by linarith
  have hrhat : (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = 2 - 2 * lam := by
    rw [scalarCurvature_ssnmc_dim_three hdim hξ x, hr]; ring
  have heq_xi := hsol x (ξ x) (ξ x)
  rw [ssnmcHessian_eq_of_mgradient_parallel_xi hξ hf hpar x (ξ x) (ξ x),
    ricciTensor_ssnmc_apply_xi hdim hξ x (ξ x), hξ.inner_self x, mul_one, mul_one] at heq_xi
  exact ⟨hr, hrhat, by linarith⟩

end GradientRicciSolitons

/-! ### Section 5: Gradient Yamabe solitons -/

section GradientYamabeSolitons

section
variable (I)

/-- Operator form of a **gradient Yamabe soliton** with respect to the Agashe–Chafle
semi-symmetric non-metric connection `∇̂`: `∇̂_u (grad f) = (r̂ - λ) u` for all `x` and `u`. -/
def IsGradientYamabeSolitonOp (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I x),
    semiSymmetricNonMetricConnection I M ξ (mgradient I f) x u =
      ((semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) • u

/-- Tensor form of a **gradient Yamabe soliton** with respect to `∇̂`:
`(∇̂² f)(u, v) - (r̂ - λ) ⟪u, v⟫ = 0` for all `x`, `u`, and `v`. -/
def IsGradientYamabeSolitonTensor (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    ssnmcHessian I ξ f x u v -
      ((semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) * ⟪u, v⟫_ℝ = 0

/-- Pointwise unfolding characterization of `Papers.arxiv_2402_15846.IsGradientYamabeSolitonOp`. -/
@[simp, grind =]
theorem isGradientYamabeSolitonOp_iff (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) :
    IsGradientYamabeSolitonOp I ξ f lam ↔
      ∀ (x : M) (u : TangentSpace I x),
        semiSymmetricNonMetricConnection I M ξ (mgradient I f) x u =
          ((semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) • u := Iff.rfl

/-- Pointwise unfolding characterization of `IsGradientYamabeSolitonTensor`. -/
@[simp, grind =]
theorem isGradientYamabeSolitonTensor_iff (ξ : Π x : M, TangentSpace I x)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (f : M → ℝ) (lam : ℝ) :
    IsGradientYamabeSolitonTensor I ξ f lam ↔
      ∀ (x : M) (u v : TangentSpace I x), ssnmcHessian I ξ f x u v -
        ((semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) * ⟪u, v⟫_ℝ = 0 :=
  Iff.rfl

end

/-- For an operator-form gradient Yamabe soliton in dimension `3` with unit parallel `ξ`,
`df(ξ) = r̂ - λ`, `grad f` is Levi-Civita parallel (and hence a Killing vector field), and both
`r̂` and `r` have vanishing differential everywhere. -/
theorem gradientYamabeSolitonOp_mvfderiv_xi_and_parallel_mgradient
    (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam) :
    (∀ x : M, mvfderiv I f x (ξ x) =
        (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) ∧
      (∀ x : M, leviCivitaConnection I M (mgradient I f) x = 0) ∧
      TauCeti.Manifold.IsKillingField I (mgradient I f) ∧
      (∀ x : M, mvfderiv I (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = 0) ∧
      (∀ x : M, mvfderiv I (leviCivitaConnection I M).scalarCurvature x = 0) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let rHat : M → ℝ := (semiSymmetricNonMetricConnection I M ξ).scalarCurvature
  let φ : M → ℝ := fun y ↦ mvfderiv I f y (ξ y)
  let α : M → ℝ := (rHat - fun _ ↦ lam) - φ
  have hgrad (y : M) (v : TangentSpace I y) :
      leviCivitaConnection I M (mgradient I f) y v = α y • v + (0 : ℝ) • (⟪v, ξ y⟫_ℝ • ξ y) := by
    have hs := hsol y v; rw [ssnmc_mgradient_apply] at hs
    rw [eq_sub_of_add_eq hs, zero_smul, add_zero]
    simp only [α, rHat, φ, Pi.sub_apply, sub_smul]
  have hrHat_d (y : M) : MDiffAt rHat y :=
    (semiSymmetricNonMetricConnection I M ξ).contMDiff_scalarCurvature.mdifferentiableAt (by simp)
  have hφd (y : M) : MDiffAt φ y := mvfderiv_apply_xi_mdifferentiableAt hξ hf y
  have hα_zero (x : M) : α x = 0 := by
    have hdφ := mvfderiv_mvfderiv_xi_of_linear_hessian hξ hf hgrad x (ξ x)
    rw [add_zero, hξ.inner_self x, mul_one] at hdφ
    have hdα := mvfderiv_coeff_xi_eq_zero_of_linear_hessian hdim hξ hf
      (((hrHat_d x).sub mdifferentiableAt_const).sub (hφd x)) mdifferentiableAt_const hgrad
    have hsub2 : mvfderiv I (rHat - fun _ ↦ lam) x (ξ x) = 0 := by
      rw [mvfderiv_sub (hrHat_d x) mdifferentiableAt_const, mvfderiv_const, sub_zero,
        mvfderiv_scalarCurvature_ssnmc_apply_xi hξ x]
    rw [mvfderiv_sub ((hrHat_d x).sub mdifferentiableAt_const) (hφd x), sub_apply, hsub2,
      zero_sub, neg_eq_zero] at hdα
    change mvfderiv I φ x (ξ x) = 0 at hdα; linarith
  have hφ_eq (x : M) : φ x = rHat x - lam := by
    have h0 := hα_zero x; simp only [α, Pi.sub_apply] at h0; linarith
  have hpar (x : M) : leviCivitaConnection I M (mgradient I f) x = 0 := by
    ext v; rw [hgrad x v, hα_zero x, zero_smul, zero_smul, add_zero, zero_apply]
  have hkill : TauCeti.Manifold.IsKillingField I (mgradient I f) := by
    rw [(isMetricCompatible_leviCivitaConnection I).isKillingField_iff
      (torsion_leviCivitaConnection_eq_zero I)]
    exact ⟨contMDiff_mgradient hf, fun x u v ↦ by simp [hpar x]⟩
  have hdrHat (x : M) : mvfderiv I rHat x = 0 := by
    ext v
    have hfun : rHat = (fun _ ↦ lam) + φ :=
      funext fun y ↦ by simp only [Pi.add_apply, hφ_eq y]; ring
    have hdφ := mvfderiv_mvfderiv_xi_of_linear_hessian hξ hf hgrad x v
    rw [hα_zero x, zero_add, zero_mul] at hdφ
    rw [hfun, mvfderiv_add mdifferentiableAt_const (hφd x), mvfderiv_const, zero_add]; exact hdφ
  have hdr (x : M) : mvfderiv I (leviCivitaConnection I M).scalarCurvature x = 0 := by
    have hfun : (leviCivitaConnection I M).scalarCurvature = rHat - fun _ ↦ (2 : ℝ) :=
      funext fun y ↦ by
        simp only [Pi.sub_apply, rHat, scalarCurvature_ssnmc_dim_three hdim hξ y]; ring
    rw [hfun, mvfderiv_sub (hrHat_d x) mdifferentiableAt_const, mvfderiv_const, sub_zero, hdrHat x]
  exact ⟨hφ_eq, hpar, hkill, hdrHat, hdr⟩

/-- Strong form of the gradient Yamabe soliton classification for the operator equation: on a
connected three-dimensional manifold with unit parallel `ξ`, both `r̂` is constant and `grad f` is
a Killing vector field. -/
theorem theorem_5_1_gradientYamabeSolitonOp_and [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam) :
    (∀ x y : M, (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x =
        (semiSymmetricNonMetricConnection I M ξ).scalarCurvature y) ∧
      TauCeti.Manifold.IsKillingField I (mgradient I f) := by
  obtain ⟨_, _, hkill, hdrHat, _⟩ :=
    gradientYamabeSolitonOp_mvfderiv_xi_and_parallel_mgradient hdim hξ hf hsol
  exact ⟨isConst_of_mvfderiv_eq_zero
    ((semiSymmetricNonMetricConnection I M ξ).contMDiff_scalarCurvature.mdifferentiable (by simp))
    hdrHat, hkill⟩

/-- On a connected three-dimensional manifold with unit parallel `ξ`, an operator-form gradient
Yamabe soliton has constant SSNMC scalar curvature or a Killing gradient field. -/
theorem theorem_5_1_gradientYamabeSolitonOp [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam) :
    (∀ x y : M, (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x =
        (semiSymmetricNonMetricConnection I M ξ).scalarCurvature y) ∨
      TauCeti.Manifold.IsKillingField I (mgradient I f) :=
  Or.inl (theorem_5_1_gradientYamabeSolitonOp_and hdim hξ hf hsol).1

/-- For a tensor-form gradient Yamabe soliton in dimension `3` with unit parallel `ξ`, the SSNMC
scalar curvature is identically equal to `λ` (and hence constant). -/
theorem theorem_5_1_gradientYamabeSolitonTensor (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ}
    (hsol : IsGradientYamabeSolitonTensor I ξ f lam) (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = lam := by
  have hpar (y : M) : mgradient I f y = mvfderiv I f y (ξ y) • ξ y := by
    refine mgradient_parallel_xi_of_ssnmcHessian_symm hξ hf fun u v ↦ ?_
    have h1 := hsol y u v; have h2 := hsol y v u
    rw [real_inner_comm u v] at h2; linarith
  obtain ⟨e₁, _, he₁ξ, _, he₁e₁, _, _⟩ := exists_unit_ortho_xi hdim hξ x
  have heq := hsol x e₁ e₁
  rw [ssnmcHessian_eq_of_mgradient_parallel_xi hξ hf hpar x e₁ e₁, he₁ξ, mul_zero,
    he₁e₁, mul_one, zero_sub, neg_eq_zero, sub_eq_zero] at heq
  exact heq

/-- For an operator-form gradient Yamabe soliton in dimension `3` with unit parallel `ξ`, either
the manifold is Levi-Civita flat or `grad f` is a Killing vector field. -/
theorem corollary_5_1_gradientYamabeSolitonOp_killing (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨
      TauCeti.Manifold.IsKillingField I (mgradient I f) :=
  Or.inr (gradientYamabeSolitonOp_mvfderiv_xi_and_parallel_mgradient hdim hξ hf hsol).2.2.1

/-- On a connected three-dimensional manifold with unit parallel `ξ`, an operator-form gradient
Yamabe soliton is either Levi-Civita flat (`R = 0`) or satisfies `grad f = (r̂ - λ) ξ`. -/
theorem corollary_5_1_gradientYamabeSolitonOp_repaired [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨
      (∀ x : M, mgradient I f x =
        ((semiSymmetricNonMetricConnection I M ξ).scalarCurvature x - lam) • ξ x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨hφ, hpar, _, _, hdr⟩ :=
    gradientYamabeSolitonOp_mvfderiv_xi_and_parallel_mgradient hdim hξ hf hsol
  have hr_const : ∀ x y : M, (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature y :=
    isConst_of_mvfderiv_eq_zero
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiable (by simp)) hdr
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  by_cases hr0 : (leviCivitaConnection I M).scalarCurvature x₀ = 0
  · refine Or.inl fun x ↦ ?_
    rw [curvatureTensor_leviCivita_eq_zero_iff_scalarCurvature_eq_zero hdim hξ x,
      hr_const x x₀, hr0]
  · refine Or.inr fun x ↦ ?_
    have hr_ne : (leviCivitaConnection I M).scalarCurvature x ≠ 0 := by
      rw [hr_const x x₀]; exact hr0
    have hortho (u : TangentSpace I x) (hu : ⟪u, ξ x⟫_ℝ = 0) : ⟪u, mgradient I f x⟫_ℝ = 0 := by
      obtain ⟨v, hvξ, huv, hvv⟩ := exists_unit_ortho_xi_and hdim hξ x u
      have hR := curvatureTensor_leviCivita_apply_parallel (contMDiff_mgradient hf) hpar x u v
      rw [curvatureTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u v (mgradient I f x),
        orthoProj_eq_self_of_inner_eq_zero I ξ x hu,
        orthoProj_eq_self_of_inner_eq_zero I ξ x hvξ] at hR
      have hinner := congrArg (fun z ↦ ⟪z, v⟫_ℝ) hR
      rw [inner_orthoProj_right x hu, inner_orthoProj_right x hvξ, real_inner_smul_left,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left, huv, hvv, inner_zero_left]
        at hinner
      have hmul : (leviCivitaConnection I M).scalarCurvature x * ⟪u, mgradient I f x⟫_ℝ = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left hr_ne
    have hproj_zero : orthoProj I ξ x (mgradient I f x) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      have h1 := hortho (orthoProj I ξ x (mgradient I f x)) (inner_orthoProj_xi hξ x _)
      rwa [← inner_orthoProj_right x (inner_orthoProj_xi hξ x _)] at h1
    rw [orthoProj_apply, sub_eq_zero] at hproj_zero
    rw [hproj_zero, inner_mgradient, hφ x]

/-- On a connected three-dimensional manifold with unit parallel `ξ`, an operator-form gradient
Yamabe soliton satisfying `r̂ = λ` everywhere is either Levi-Civita flat or has constant potential
function `f`. -/
theorem corollary_5_1_gradientYamabeSolitonOp_const_potential [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam : ℝ} (hsol : IsGradientYamabeSolitonOp I ξ f lam)
    (hrhat : ∀ x : M, (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = lam) :
    (∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) ∨ (∀ x y : M, f x = f y) := by
  rcases corollary_5_1_gradientYamabeSolitonOp_repaired hdim hξ hf hsol with hflat | hmgrad
  · exact Or.inl hflat
  · refine Or.inr (isConst_of_mvfderiv_eq_zero (hf.mdifferentiable (by simp)) fun x ↦ ?_)
    have h0 := hmgrad x; rw [hrhat x, sub_self, zero_smul] at h0
    exact mgradient_eq_zero_iff.mp h0

end GradientYamabeSolitons

end Papers.arxiv_2402_15846
