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

public import PaperLib.Geometry.Riemannian.NonMetricConnection

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Semi-Symmetric Non-Metric Connections in Dimension Three

Preliminary geometry of a three-dimensional Riemannian manifold `(M, g)` equipped with a smooth unit
parallel vector field `ξ` (with respect to the Levi-Civita connection `∇`) and its associated
Agashe–Chafle semi-symmetric non-metric connection `∇̂_U V = ∇_U V + ⟪V, ξ⟫ U`.

## Main declarations

* `Papers.arxiv_2402_15846.IsUnitParallel`, `Papers.arxiv_2402_15846.isUnitParallel_iff`,
  `Papers.arxiv_2402_15846.IsUnitParallel.contMDiff`,
  `Papers.arxiv_2402_15846.IsUnitParallel.inner_self`,
  `Papers.arxiv_2402_15846.IsUnitParallel.norm_eq_one`,
  `Papers.arxiv_2402_15846.IsUnitParallel.ne_zero`,
  `Papers.arxiv_2402_15846.IsUnitParallel.leviCivita_eq_zero`,
  `Papers.arxiv_2402_15846.IsUnitParallel.contMDiffCovariantDerivative_ssnmc`.
* `Papers.arxiv_2402_15846.assocOneForm`, `Papers.arxiv_2402_15846.assocOneForm_def`,
  `Papers.arxiv_2402_15846.assocOneForm_apply`, `Papers.arxiv_2402_15846.assocOneForm_xi`.
* `Papers.arxiv_2402_15846.orthoProj`, `Papers.arxiv_2402_15846.orthoProj_def`,
  `Papers.arxiv_2402_15846.orthoProj_apply`, `Papers.arxiv_2402_15846.inner_orthoProj_xi`,
  `Papers.arxiv_2402_15846.orthoProj_xi`, `Papers.arxiv_2402_15846.orthoProj_add`,
  `Papers.arxiv_2402_15846.orthoProj_smul`,
  `Papers.arxiv_2402_15846.orthoProj_eq_self_of_inner_eq_zero`,
  `Papers.arxiv_2402_15846.exists_unit_ortho_xi`.
* `Papers.arxiv_2402_15846.ssnmcHessian`, `Papers.arxiv_2402_15846.ssnmcHessian_def`,
  `Papers.arxiv_2402_15846.ssnmcHessian_apply`, `Papers.arxiv_2402_15846.ssnmcHessian_const`,
  `Papers.arxiv_2402_15846.ssnmcHessian_eq_mvfderiv_sub`,
  `Papers.arxiv_2402_15846.ssnmc_mgradient_apply`.
* `Papers.arxiv_2402_15846.curvatureTensor_leviCivita_finrank_three`,
  `Papers.arxiv_2402_15846.ricciOperator_leviCivita_eq_of_unitParallel_dim_three`,
  `Papers.arxiv_2402_15846.ricciTensor_leviCivita_eq_of_unitParallel_dim_three`,
  `Papers.arxiv_2402_15846.curvatureTensor_leviCivita_eq_of_unitParallel_dim_three`.
* `Papers.arxiv_2402_15846.curvatureTensor_ssnmc_dim_three`,
  `Papers.arxiv_2402_15846.curvatureTensor_ssnmc_apply_xi`,
  `Papers.arxiv_2402_15846.inner_curvatureTensor_ssnmc_xi`,
  `Papers.arxiv_2402_15846.ricciTensor_ssnmc_comm`,
  `Papers.arxiv_2402_15846.inner_ricciOperator_ssnmc_left`,
  `Papers.arxiv_2402_15846.ricciTensor_ssnmc_dim_three`,
  `Papers.arxiv_2402_15846.ricciTensor_ssnmc_apply_xi`,
  `Papers.arxiv_2402_15846.ricciOperator_ssnmc_apply_xi`,
  `Papers.arxiv_2402_15846.scalarCurvature_ssnmc_dim_three`,
  `Papers.arxiv_2402_15846.ricciOperator_ssnmc_dim_three`,
  `Papers.arxiv_2402_15846.ricciOperator_ssnmc_dim_three_eq`,
  `Papers.arxiv_2402_15846.ricciTensor_ssnmc_dim_three_explicit`.
* `Papers.arxiv_2402_15846.mvfderiv_scalarCurvature_leviCivita_apply_xi`,
  `Papers.arxiv_2402_15846.mvfderiv_scalarCurvature_ssnmc_apply_xi`.
* `Papers.arxiv_2402_15846.theorem_2_1_projectiveCurvature_ssnmc_eq`,
  `Papers.arxiv_2402_15846.conformalCurvature_ssnmc_dim_three`,
  `Papers.arxiv_2402_15846.theorem_2_2_conformalCurvature_ssnmc_apply_xi`,
  `Papers.arxiv_2402_15846.conformalCurvature_ssnmc_apply_xi_eq_zero`.
* `Papers.arxiv_2402_15846.isEinsteinAt_leviCivita_iff_scalarCurvature_eq_zero`,
  `Papers.arxiv_2402_15846.curvatureTensor_leviCivita_eq_zero_iff_scalarCurvature_eq_zero`,
  `Papers.arxiv_2402_15846.isEinsteinAt_leviCivita_iff_curvatureTensor_eq_zero`,
  `Papers.arxiv_2402_15846.isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four`,
  `Papers.arxiv_2402_15846.isEinsteinAt_ssnmc_iff_ssnmc_scalarCurvature_eq_six`,
  `Papers.arxiv_2402_15846.ricciTensor_ssnmc_eq_two_mul_inner_of_isEinsteinAt`,
  `Papers.arxiv_2402_15846.isConst_of_mvfderiv_eq_zero`.

## Source correspondence

- `main.tex`, Section 2 (lines 131–263):
  equations `b8`–`b15`, Lemma 2.1 (`b14`), repaired `b10` and `b17`, Theorem 2.1 (`tb1`,
  `b19`–`b20`),
  repaired `b22`, and Theorem 2.2 (`tb2`, `b23`). See `README.md#formalization-notes` for full
  notes on the amended formulas.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2402_15846

/-! ### Section 1: Unit parallel vector fields, 1-form, orthogonal projection, and SSNMC Hessian -/

section UnitParallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A vector field `ξ` on a smooth Riemannian manifold is **unit parallel** if it is `C^∞`,
satisfies `⟪ξ x, ξ x⟫ = 1` everywhere, and is parallel for the Levi-Civita connection `∇`. -/
def IsUnitParallel (ξ : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% ξ) ∧ (∀ x, ⟪ξ x, ξ x⟫_ℝ = 1) ∧
    ∀ x, leviCivitaConnection I M ξ x = 0

/-- Definitional characterization of `IsUnitParallel`. -/
theorem isUnitParallel_iff (ξ : Π x : M, TangentSpace I x) :
    IsUnitParallel I ξ ↔
      CMDiff ∞ (T% ξ) ∧ (∀ x, ⟪ξ x, ξ x⟫_ℝ = 1) ∧
        ∀ x, leviCivitaConnection I M ξ x = 0 :=
  Iff.rfl

variable {I} {ξ : Π x : M, TangentSpace I x}

/-- Smoothness of a unit parallel vector field. -/
theorem IsUnitParallel.contMDiff (hξ : IsUnitParallel I ξ) : CMDiff ∞ (T% ξ) :=
  hξ.1

/-- Pointwise unit inner-product normalization `⟪ξ x, ξ x⟫ = 1` of a unit parallel field. -/
theorem IsUnitParallel.inner_self (hξ : IsUnitParallel I ξ) (x : M) : ⟪ξ x, ξ x⟫_ℝ = 1 :=
  hξ.2.1 x

/-- Pointwise unit norm `‖ξ x‖ = 1` of a unit parallel vector field. -/
theorem IsUnitParallel.norm_eq_one (hξ : IsUnitParallel I ξ) (x : M) : ‖ξ x‖ = 1 := by
  have hsq : ‖ξ x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hξ.inner_self x]
  nlinarith [norm_nonneg (ξ x)]

/-- A unit parallel vector field is nowhere vanishing. -/
theorem IsUnitParallel.ne_zero (hξ : IsUnitParallel I ξ) (x : M) : ξ x ≠ 0 := by
  intro h0
  have h1 := hξ.inner_self x
  rw [h0, inner_zero_left] at h1
  norm_num at h1

/-- Parallelism `∇ξ = 0` of a unit parallel vector field with respect to Levi-Civita. -/
theorem IsUnitParallel.leviCivita_eq_zero (hξ : IsUnitParallel I ξ) (x : M) :
    leviCivitaConnection I M ξ x = 0 :=
  hξ.2.2 x

/-- The Agashe–Chafle semi-symmetric non-metric connection generated by a unit parallel vector
field is a `C^∞` covariant derivative. -/
theorem IsUnitParallel.contMDiffCovariantDerivative_ssnmc [T2Space M]
    (hξ : IsUnitParallel I ξ) :
    ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞ :=
  contMDiffCovariantDerivative_semiSymmetricNonMetricConnection hξ.contMDiff

end UnitParallel

section OneFormAndProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The metric-dual 1-form `ψ_x(u) = ⟪u, ξ x⟫` associated to a vector field `ξ`. -/
def assocOneForm (ξ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) : ℝ :=
  ⟪u, ξ x⟫_ℝ

/-- Unfolding identity for `Papers.arxiv_2402_15846.assocOneForm`. -/
theorem assocOneForm_def (ξ : Π x : M, TangentSpace I x) (x : M) :
    assocOneForm I ξ x = fun u ↦ ⟪u, ξ x⟫_ℝ :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2402_15846.assocOneForm`. -/
@[simp, grind =]
theorem assocOneForm_apply (ξ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    assocOneForm I ξ x u = ⟪u, ξ x⟫_ℝ :=
  (rfl)

/-- Orthogonal projection `u ↦ u - ⟪u, ξ x⟫ ξ x` onto the orthogonal complement of `ξ x`. -/
def orthoProj (ξ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  u - ⟪u, ξ x⟫_ℝ • ξ x

/-- Unfolding identity for `Papers.arxiv_2402_15846.orthoProj`. -/
theorem orthoProj_def (ξ : Π x : M, TangentSpace I x) (x : M) :
    orthoProj I ξ x = fun u ↦ u - ⟪u, ξ x⟫_ℝ • ξ x :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2402_15846.orthoProj`. -/
@[simp, grind =]
theorem orthoProj_apply (ξ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    orthoProj I ξ x u = u - ⟪u, ξ x⟫_ℝ • ξ x :=
  (rfl)

/-- Additivity of `Papers.arxiv_2402_15846.orthoProj`. -/
theorem orthoProj_add (ξ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    orthoProj I ξ x (u + v) = orthoProj I ξ x u + orthoProj I ξ x v := by
  simp only [orthoProj_apply, inner_add_left, add_smul]
  abel

/-- Scalar homogeneity of `Papers.arxiv_2402_15846.orthoProj`. -/
theorem orthoProj_smul (ξ : Π x : M, TangentSpace I x) (x : M) (c : ℝ)
    (u : TangentSpace I x) :
    orthoProj I ξ x (c • u) = c • orthoProj I ξ x u := by
  simp only [orthoProj_apply, real_inner_smul_left, smul_sub, smul_smul]

/-- Orthogonal projection onto `(ξ x)⊥` fixes vectors already orthogonal to `ξ x`. -/
theorem orthoProj_eq_self_of_inner_eq_zero (ξ : Π x : M, TangentSpace I x) (x : M)
    {u : TangentSpace I x} (hu : ⟪u, ξ x⟫_ℝ = 0) :
    orthoProj I ξ x u = u := by
  simp only [orthoProj_apply, hu, zero_smul, sub_zero]

end OneFormAndProjection

section UnitProjectionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Evaluating the associated 1-form `ψ` on a unit parallel vector field gives `1`. -/
theorem assocOneForm_xi {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    assocOneForm I ξ x (ξ x) = 1 := by
  rw [assocOneForm_apply, hξ.inner_self x]

/-- For a unit parallel field `ξ`, `orthoProj I ξ x u` is orthogonal to `ξ x`. -/
theorem inner_orthoProj_xi {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    (x : M) (u : TangentSpace I x) :
    ⟪orthoProj I ξ x u, ξ x⟫_ℝ = 0 := by
  rw [orthoProj_apply, inner_sub_left, real_inner_smul_left, hξ.inner_self x, mul_one, sub_self]

/-- For a unit parallel field `ξ`, `orthoProj I ξ x (ξ x) = 0`. -/
theorem orthoProj_xi {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    orthoProj I ξ x (ξ x) = 0 := by
  rw [orthoProj_apply, hξ.inner_self x, one_smul, sub_self]

/-- Inner product of two orthogonal projections onto `(ξ x)⊥`. -/
theorem inner_orthoProj {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    (x : M) (u v : TangentSpace I x) :
    ⟪orthoProj I ξ x u, orthoProj I ξ x v⟫_ℝ = ⟪u, v⟫_ℝ - ⟪u, ξ x⟫_ℝ * ⟪v, ξ x⟫_ℝ := by
  rw [orthoProj_apply, orthoProj_apply, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    hξ.inner_self x, real_inner_comm (ξ x) v]
  ring

/-- In dimension `3`, at every point `x` there exists an orthonormal pair `(e₁, e₂)` in
`(ξ x)⊥`. -/
theorem exists_unit_ortho_xi (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    ∃ e₁ e₂ : TangentSpace I x,
      ⟪e₁, ξ x⟫_ℝ = 0 ∧ ⟪e₂, ξ x⟫_ℝ = 0 ∧
      ⟪e₁, e₁⟫_ℝ = 1 ∧ ⟪e₂, e₂⟫_ℝ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 3 := by
    rw [TauCeti.finrank_tangentSpace, hdim]
  let K : Submodule ℝ (TangentSpace I x) := ℝ ∙ ξ x
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton (hξ.ne_zero x)
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hKort : Module.finrank ℝ Kᗮ = 2 := by omega
  let b := stdOrthonormalBasis ℝ Kᗮ
  let i₀ : Fin (Module.finrank ℝ Kᗮ) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ Kᗮ) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨(b i₀ : TangentSpace I x), (b i₁ : TangentSpace I x), ?_, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (b i₀).2
  · rw [real_inner_comm]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (b i₁).2
  · exact b.inner_eq_one i₀
  · exact b.inner_eq_one i₁
  · change ⟪b i₀, b i₁⟫_ℝ = 0
    simp [orthonormal_iff_ite.mp b.orthonormal, hne]

end UnitProjectionHelpers

section SSNMCHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The covariant Hessian `(∇̂² f)(u, v) = (∇̂_u df)(v)` with respect to the Agashe–Chafle
semi-symmetric non-metric connection `∇̂` generated by `ξ`, given explicitly by
`Hess(f)(u, v) - ⟪v, ξ x⟫ df_x(u)`. -/
def ssnmcHessian (ξ : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  TauCeti.Manifold.hessian I f x u v - ⟪v, ξ x⟫_ℝ * mvfderiv I f x u

/-- Unfolding identity for `Papers.arxiv_2402_15846.ssnmcHessian`. -/
theorem ssnmcHessian_def (ξ : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M) :
    ssnmcHessian I ξ f x = fun u v ↦
      TauCeti.Manifold.hessian I f x u v - ⟪v, ξ x⟫_ℝ * mvfderiv I f x u :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2402_15846.ssnmcHessian`. -/
@[simp, grind =]
theorem ssnmcHessian_apply (ξ : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    ssnmcHessian I ξ f x u v =
      TauCeti.Manifold.hessian I f x u v - ⟪v, ξ x⟫_ℝ * mvfderiv I f x u :=
  (rfl)

/-- The SSNMC Hessian of a constant function vanishes identically. -/
theorem ssnmcHessian_const (ξ : Π x : M, TangentSpace I x) (c : ℝ) (x : M)
    (u v : TangentSpace I x) :
    ssnmcHessian I ξ (fun _ ↦ c) x u v = 0 := by
  simp only [ssnmcHessian_apply, hessian_const, mvfderiv_const, zero_apply, mul_zero, sub_self]

/-- The SSNMC Hessian satisfies `(∇̂² f)(U, V) = U (df(V)) - df(∇̂_U V)` for smooth `f` and
smooth vector fields `U, V`. -/
theorem ssnmcHessian_eq_mvfderiv_sub (ξ : Π x : M, TangentSpace I x)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    {U V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    ssnmcHessian I ξ f x (U x) (V x) =
      mvfderiv I (fun y ↦ mvfderiv I f y (V y)) x (U x) -
        mvfderiv I f x (semiSymmetricNonMetricConnection I M ξ V x (U x)) := by
  have hf2 : ContMDiffAt I 𝓘(ℝ) 2 f x := (hf.of_le (by simp)).contMDiffAt
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  rw [ssnmcHessian_apply, hessian_apply_eq_mvfderiv_sub x hf2 U V hVd,
    semiSymmetricNonMetricConnection_apply, map_add, map_smul, smul_eq_mul]
  ring

/-- Evaluation of the SSNMC covariant derivative of the Riemannian gradient:
`∇̂_u (grad f) = ∇_u (grad f) + df_x(ξ x) u`. -/
theorem ssnmc_mgradient_apply (ξ : Π x : M, TangentSpace I x) (f : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    semiSymmetricNonMetricConnection I M ξ (mgradient I f) x u =
      leviCivitaConnection I M (mgradient I f) x u + mvfderiv I f x (ξ x) • u := by
  rw [semiSymmetricNonMetricConnection_apply, inner_mgradient]

end SSNMCHessian

/-! ### Section 2: Dimension-three curvature and Ricci-operator identities -/

section DimThreeCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension `3`, the Levi-Civita curvature tensor is determined by its Ricci tensor, Ricci
operator, and scalar curvature through vanishing of the Weyl conformal curvature tensor. -/
theorem curvatureTensor_leviCivita_finrank_three (hdim : Module.finrank ℝ E = 3) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      ⟪v, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x u -
        ⟪u, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x v +
        (leviCivitaConnection I M).ricciTensor x v w • u -
        (leviCivitaConnection I M).ricciTensor x u w • v -
        ((leviCivitaConnection I M).scalarCurvature x / 2) •
          (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
  have hC := congrArg (fun T ↦ T u v w)
    (conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three (I := I) (M := M) hdim x)
  rw [conformalCurvature_apply, hdim] at hC
  simp only [LinearMap.zero_apply] at hC
  have hc1 : (((3 : ℕ) : ℝ) - 2)⁻¹ = 1 := by norm_num
  have hc2 : (((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
  rw [hc1, hc2, one_smul] at hC
  rw [← sub_eq_zero]
  calc
    (leviCivitaConnection I M).curvatureTensor x u v w -
        (⟪v, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x u -
          ⟪u, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x v +
          (leviCivitaConnection I M).ricciTensor x v w • u -
          (leviCivitaConnection I M).ricciTensor x u w • v -
          ((leviCivitaConnection I M).scalarCurvature x / 2) •
            (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v))
      = (leviCivitaConnection I M).curvatureTensor x u v w -
          ((leviCivitaConnection I M).ricciTensor x v w • u -
            (leviCivitaConnection I M).ricciTensor x u w • v +
            ⟪v, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x u -
            ⟪u, w⟫_ℝ • (leviCivitaConnection I M).ricciOperator x v) +
          ((leviCivitaConnection I M).scalarCurvature x / 2) •
            (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v) := by
          module
    _ = 0 := hC

private theorem ricciOperator_leviCivita_apply_parallel
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    (leviCivitaConnection I M).ricciOperator x (ξ x) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, inner_zero_left,
    IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x]
  exact ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x v

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita Ricci operator equals
`Q u = (r / 2) • (u - ⟪u, ξ x⟫ ξ x)`. -/
theorem ricciOperator_leviCivita_eq_of_unitParallel_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M)
    (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciOperator x u =
      ((leviCivitaConnection I M).scalarCurvature x / 2) • (u - ⟪u, ξ x⟫_ℝ • ξ x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hR := curvatureTensor_leviCivita_finrank_three hdim x u (ξ x) (ξ x)
  have hRicXi : (leviCivitaConnection I M).ricciTensor x (ξ x) (ξ x) = 0 :=
    ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x (ξ x)
  have hRicU : (leviCivitaConnection I M).ricciTensor x u (ξ x) = 0 :=
    ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x u
  rw [curvatureTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x u (ξ x),
    hξ.inner_self x, ricciOperator_leviCivita_apply_parallel hξ x, hRicXi, hRicU] at hR
  simp only [one_smul, smul_zero, sub_zero, zero_smul, add_zero] at hR
  exact eq_of_sub_eq_zero hR.symm

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita Ricci tensor equals
`Ric(u, v) = (r / 2) * (⟪u, v⟫ - ⟪u, ξ x⟫ * ⟪v, ξ x⟫)`. -/
theorem ricciTensor_leviCivita_eq_of_unitParallel_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2) *
        (⟪u, v⟫_ℝ - ⟪u, ξ x⟫_ℝ * ⟪v, ξ x⟫_ℝ) := by
  rw [← inner_ricciOperator, ricciOperator_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u,
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm (ξ x) v]

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita curvature tensor is
determined by the scalar curvature and orthogonal projection onto `ξ⊥`. -/
theorem curvatureTensor_leviCivita_eq_of_unitParallel_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M)
    (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      ((leviCivitaConnection I M).scalarCurvature x / 2) •
        (⟪orthoProj I ξ x v, orthoProj I ξ x w⟫_ℝ • orthoProj I ξ x u -
          ⟪orthoProj I ξ x u, orthoProj I ξ x w⟫_ℝ • orthoProj I ξ x v) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [curvatureTensor_leviCivita_finrank_three hdim x u v w,
    inner_orthoProj hξ, inner_orthoProj hξ]
  simp only [ricciOperator_leviCivita_eq_of_unitParallel_dim_three hdim hξ,
    ricciTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ,
    orthoProj_apply, inner_sub_left, inner_add_left, real_inner_smul_left]
  ring

/-- Curvature relation of the Agashe–Chafle semi-symmetric non-metric connection generated by a unit
parallel vector field `ξ`. -/
theorem curvatureTensor_ssnmc_dim_three
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        ⟪w, ξ x⟫_ℝ • (⟪v, ξ x⟫_ℝ • u - ⟪u, ξ x⟫_ℝ • v) := by
  rw [curvatureTensor_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
    hξ.leviCivita_eq_zero x u v w]
  module

/-- Evaluating the SSNMC curvature tensor at `ξ x` gives `R̂(u, v) ξ = ⟪v, ξ⟫ u - ⟪u, ξ⟫ v`. -/
theorem curvatureTensor_ssnmc_apply_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).curvatureTensor x u v (ξ x) =
      ⟪v, ξ x⟫_ℝ • u - ⟪u, ξ x⟫_ℝ • v := by
  rw [curvatureTensor_ssnmc_dim_three hξ x u v (ξ x),
    curvatureTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x u v,
    hξ.inner_self x, one_smul, zero_add]

/-- Every SSNMC curvature value is orthogonal to the unit parallel generator `ξ`. -/
theorem inner_curvatureTensor_ssnmc_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v w : TangentSpace I x) :
    ⟪(semiSymmetricNonMetricConnection I M ξ).curvatureTensor x u v w, ξ x⟫_ℝ = 0 :=
  inner_curvatureTensor_semiSymmetricNonMetricConnection_parallel hξ.contMDiff
    hξ.leviCivita_eq_zero x u v w

/-- Symmetry of the SSNMC Ricci tensor when the generator `ξ` is parallel. -/
theorem ricciTensor_ssnmc_comm
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v =
      (semiSymmetricNonMetricConnection I M ξ).ricciTensor x v u := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [ricciTensor_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x u v,
    ricciTensor_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x v u,
    IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v]
  ring

/-- Self-adjointness of the SSNMC Ricci operator when `ξ` is parallel: `⟪u, Q̂ v⟫ = Riĉ(u, v)`. -/
theorem inner_ricciOperator_ssnmc_left
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    ⟪u, (semiSymmetricNonMetricConnection I M ξ).ricciOperator x v⟫_ℝ =
      (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v :=
  inner_ricciOperator_left _ x (ricciTensor_ssnmc_comm hξ x) u v

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC Ricci tensor satisfies
`Riĉ(u, v) = Ric(u, v) + 2 ⟪u, ξ x⟫ ⟪v, ξ x⟫`. -/
theorem ricciTensor_ssnmc_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v =
      (leviCivitaConnection I M).ricciTensor x u v + 2 * (⟪u, ξ x⟫_ℝ * ⟪v, ξ x⟫_ℝ) := by
  rw [ricciTensor_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
    hξ.leviCivita_eq_zero x u v, hdim]
  norm_num

/-- In dimension `3` with a unit parallel vector field `ξ`, `Riĉ(u, ξ x) = 2 ⟪u, ξ x⟫`. -/
theorem ricciTensor_ssnmc_apply_xi (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u (ξ x) = 2 * ⟪u, ξ x⟫_ℝ := by
  rw [ricciTensor_ssnmc_dim_three hdim hξ x u (ξ x),
    ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x u,
    hξ.inner_self x, mul_one, zero_add]

/-- In dimension `3` with a unit parallel vector field `ξ`, `Q̂(ξ x) = 2 • ξ x`. -/
theorem ricciOperator_ssnmc_apply_xi (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).ricciOperator x (ξ x) = (2 : ℝ) • ξ x := by
  rw [ricciOperator_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x (ξ x),
    ricciOperator_leviCivita_apply_parallel hξ x, hdim, hξ.inner_self x, zero_add]
  norm_num

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC scalar curvature is
`r̂(x) = r(x) + 2`. -/
theorem scalarCurvature_ssnmc_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x =
      (leviCivitaConnection I M).scalarCurvature x + 2 := by
  rw [scalarCurvature_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x,
    hdim, hξ.norm_eq_one x]
  norm_num

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC Ricci operator satisfies
`Q̂ u = (r̂ / 2 - 1) • u - (r̂ / 2 - 3) • (⟪u, ξ x⟫ ξ x)`. -/
theorem ricciOperator_ssnmc_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u : TangentSpace I x) :
    let rHat := (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x
    (semiSymmetricNonMetricConnection I M ξ).ricciOperator x u =
      (rHat / 2 - 1) • u - (rHat / 2 - 3) • (⟪u, ξ x⟫_ℝ • ξ x) := by
  intro rHat
  have hr : rHat = (leviCivitaConnection I M).scalarCurvature x + 2 :=
    scalarCurvature_ssnmc_dim_three hdim hξ x
  rw [ricciOperator_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x u,
    ricciOperator_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u, hdim]
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hr]
  ring

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC Ricci operator expressed in
terms of the Levi-Civita scalar curvature `r`:
`Q̂ u = (r / 2) • u + (2 - r / 2) • (⟪u, ξ x⟫ ξ x)`. -/
theorem ricciOperator_ssnmc_dim_three_eq (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u : TangentSpace I x) :
    let r := (leviCivitaConnection I M).scalarCurvature x
    (semiSymmetricNonMetricConnection I M ξ).ricciOperator x u =
      (r / 2) • u + (2 - r / 2) • (⟪u, ξ x⟫_ℝ • ξ x) := by
  intro r
  rw [ricciOperator_ssnmc_dim_three hdim hξ x u, scalarCurvature_ssnmc_dim_three hdim hξ x]
  refine ext_inner_right ℝ fun v ↦ ?_
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  ring

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC Ricci tensor is explicitly
`Riĉ(u, v) = (r / 2) * ⟪u, v⟫ + (2 - r / 2) * (⟪u, ξ x⟫ * ⟪v, ξ x⟫)`. -/
theorem ricciTensor_ssnmc_dim_three_explicit (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    let r := (leviCivitaConnection I M).scalarCurvature x
    (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v =
      (r / 2) * ⟪u, v⟫_ℝ + (2 - r / 2) * (⟪u, ξ x⟫_ℝ * ⟪v, ξ x⟫_ℝ) := by
  intro r
  rw [ricciTensor_ssnmc_dim_three hdim hξ x u v,
    ricciTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u v]
  ring

end DimThreeCurvature

/-! ### Section 3: Constancy of scalar curvature along the parallel generator -/

section ScalarDerivativeXi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a unit parallel vector field `ξ`, the directional derivative of the Levi-Civita scalar
curvature along `ξ` vanishes everywhere: `d r_x (ξ x) = 0`. -/
theorem mvfderiv_scalarCurvature_leviCivita_apply_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    mvfderiv I (leviCivitaConnection I M).scalarCurvature x (ξ x) = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hderiv (u w : TangentSpace I x) :
      (leviCivitaConnection I M).derivRicciTensor x u (ξ x) w = 0 := by
    obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    rw [(leviCivitaConnection I M).derivRicciTensor_apply (hU.mdifferentiableAt (by simp))
      (hξ.contMDiff.mdifferentiableAt (by simp)) w]
    have hfun : (fun y ↦ (leviCivitaConnection I M).ricciTensor y (U y) (ξ y)) = fun _ ↦ 0 :=
      funext fun y ↦ ricciTensor_leviCivita_apply_parallel hξ.contMDiff
        hξ.leviCivita_eq_zero y (U y)
    rw [hfun, mvfderiv_const, zero_apply,
      ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x
        ((leviCivitaConnection I M) U x w),
      hξ.leviCivita_eq_zero x, zero_apply, map_zero, sub_zero, sub_zero]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hBianchi := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
    (torsion_leviCivitaConnection_eq_zero I) x b (ξ x)
  simp only [hderiv, Finset.sum_const_zero, mul_zero] at hBianchi
  exact hBianchi.symm

/-- For a unit parallel vector field `ξ`, the directional derivative of the SSNMC scalar curvature
along `ξ` vanishes everywhere: `d r̂_x (ξ x) = 0`. -/
theorem mvfderiv_scalarCurvature_ssnmc_apply_xi
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] (x : M) :
    mvfderiv I (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x (ξ x) = 0 := by
  have hfun : (semiSymmetricNonMetricConnection I M ξ).scalarCurvature =
      fun y ↦ (leviCivitaConnection I M).scalarCurvature y +
        ((Module.finrank ℝ E : ℝ) - 1) := by
    funext y
    rw [scalarCurvature_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero y, hξ.norm_eq_one y, one_pow, mul_one]
  have hdiff : MDifferentiableAt I 𝓘(ℝ) (leviCivitaConnection I M).scalarCurvature x :=
    (leviCivitaConnection I M).contMDiff_scalarCurvature.mdifferentiableAt (by simp)
  rw [hfun, mvfderiv_fun_add hdiff mdifferentiableAt_const, mvfderiv_const, add_zero]
  exact mvfderiv_scalarCurvature_leviCivita_apply_xi hξ x

end ScalarDerivativeXi

/-! ### Section 4: Projective invariance and conformal curvature identities -/

section ProjectiveAndConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension `3`, the projective curvature tensor of the Agashe–Chafle semi-symmetric
non-metric connection `∇̂` coincides everywhere with that of the Levi-Civita connection `∇`. -/
theorem theorem_2_1_projectiveCurvature_ssnmc_eq (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).projectiveCurvature x =
      (leviCivitaConnection I M).projectiveCurvature x :=
  projectiveCurvature_semiSymmetricNonMetricConnection hξ.contMDiff (by omega) x

/-- In dimension `3` with a unit parallel vector field `ξ`, the `(1, 3)` conformal curvature
tensor of `∇̂` differs from that of `∇` by explicit `ξ`- and metric-wedge terms. -/
theorem conformalCurvature_ssnmc_dim_three (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).conformalCurvature x u v w =
      (leviCivitaConnection I M).conformalCurvature x u v w -
        (⟪v, ξ x⟫_ℝ * ⟪w, ξ x⟫_ℝ) • u + (⟪u, ξ x⟫_ℝ * ⟪w, ξ x⟫_ℝ) • v -
        (2 * ⟪v, w⟫_ℝ * ⟪u, ξ x⟫_ℝ) • ξ x + (2 * ⟪u, w⟫_ℝ * ⟪v, ξ x⟫_ℝ) • ξ x +
        ⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v := by
  have hc1 : ((Module.finrank ℝ E : ℝ) - 2)⁻¹ = 1 := by rw [hdim]; norm_num
  have hc2 : ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) = 2 := by
    rw [hdim]; norm_num
  rw [conformalCurvature_apply, conformalCurvature_apply, hc1, hc2, one_smul, one_smul,
    curvatureTensor_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x u v w,
    ricciTensor_ssnmc_dim_three hdim hξ x v w, ricciTensor_ssnmc_dim_three hdim hξ x u w,
    ricciOperator_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x u,
    ricciOperator_semiSymmetricNonMetricConnection_of_parallel hξ.contMDiff
      hξ.leviCivita_eq_zero x v,
    scalarCurvature_ssnmc_dim_three hdim hξ x, hdim]
  have hr2 : (((3 : ℕ) : ℝ) - 1) = 2 := by norm_num
  rw [hr2]
  have hdiv : ((leviCivitaConnection I M).scalarCurvature x + 2) / 2 =
      (leviCivitaConnection I M).scalarCurvature x / 2 + 1 := by ring
  rw [hdiv]
  module

/-- In dimension `3` with a unit parallel vector field `ξ`, the conformal curvature tensors of `∇̂`
and `∇` agree when evaluated in the direction `ξ x`: `Ĉ(u, v)(ξ x) = C(u, v)(ξ x)`. -/
theorem theorem_2_2_conformalCurvature_ssnmc_apply_xi (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).conformalCurvature x u v (ξ x) =
      (leviCivitaConnection I M).conformalCurvature x u v (ξ x) := by
  rw [conformalCurvature_ssnmc_dim_three hdim hξ x u v (ξ x), hξ.inner_self x]
  module

/-- In dimension `3` with a unit parallel vector field `ξ`, `Ĉ(u, v)(ξ x) = 0`. -/
theorem conformalCurvature_ssnmc_apply_xi_eq_zero (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞]
    (x : M) (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).conformalCurvature x u v (ξ x) = 0 := by
  rw [theorem_2_2_conformalCurvature_ssnmc_apply_xi hdim hξ x u v,
    conformalCurvature_leviCivita_eq_zero_of_finrank_eq_three hdim x]
  simp

end ProjectiveAndConformal

/-! ### Section 5: Einstein, flatness, and constancy helpers -/

section EinsteinAndConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita connection is Einstein
at `x` if and only if its scalar curvature vanishes at `x`. -/
theorem isEinsteinAt_leviCivita_iff_scalarCurvature_eq_zero (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    (leviCivitaConnection I M).IsEinsteinAt x ↔
      (leviCivitaConnection I M).scalarCurvature x = 0 := by
  rw [isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul,
    TauCeti.finrank_tangentSpace, hdim]
  constructor
  · intro h
    have hxi := congrArg (fun B ↦ B (ξ x) (ξ x)) h
    rw [ricciTensor_leviCivita_apply_parallel hξ.contMDiff hξ.leviCivita_eq_zero x (ξ x)] at hxi
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hξ.inner_self x,
      mul_one] at hxi
    linarith
  · intro hr
    ext u v
    rw [ricciTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u v, hr]
    simp

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita curvature tensor
vanishes at `x` if and only if the scalar curvature vanishes at `x`. -/
theorem curvatureTensor_leviCivita_eq_zero_iff_scalarCurvature_eq_zero
    (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 ↔
      (leviCivitaConnection I M).scalarCurvature x = 0 := by
  constructor
  · exact (leviCivitaConnection I M).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero x
  · intro hr
    ext u v w
    rw [curvatureTensor_leviCivita_eq_of_unitParallel_dim_three hdim hξ x u v w, hr]
    simp

/-- In dimension `3` with a unit parallel vector field `ξ`, the Levi-Civita connection is Einstein
at `x` if and only if its curvature tensor vanishes at `x`. -/
theorem isEinsteinAt_leviCivita_iff_curvatureTensor_eq_zero (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ) (x : M) :
    (leviCivitaConnection I M).IsEinsteinAt x ↔
      (leviCivitaConnection I M).curvatureTensor x = 0 :=
  (isEinsteinAt_leviCivita_iff_scalarCurvature_eq_zero hdim hξ x).trans
    (curvatureTensor_leviCivita_eq_zero_iff_scalarCurvature_eq_zero hdim hξ x).symm

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC `∇̂` is Einstein at `x` if
and only if the Levi-Civita scalar curvature satisfies `r(x) = 4`. -/
theorem isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).IsEinsteinAt x ↔
      (leviCivitaConnection I M).scalarCurvature x = 4 := by
  rw [isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul,
    TauCeti.finrank_tangentSpace, hdim, scalarCurvature_ssnmc_dim_three hdim hξ x]
  constructor
  · intro h
    have hxi := congrArg (fun B ↦ B (ξ x) (ξ x)) h
    rw [ricciTensor_ssnmc_apply_xi hdim hξ x (ξ x), hξ.inner_self x, mul_one] at hxi
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, hξ.inner_self x,
      mul_one] at hxi
    linarith
  · intro hr
    ext u v
    rw [ricciTensor_ssnmc_dim_three_explicit hdim hξ x u v, hr]
    simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
    norm_num

/-- In dimension `3` with a unit parallel vector field `ξ`, the SSNMC `∇̂` is Einstein at `x` if
and only if its scalar curvature satisfies `r̂(x) = 6`. -/
theorem isEinsteinAt_ssnmc_iff_ssnmc_scalarCurvature_eq_six (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] (x : M) :
    (semiSymmetricNonMetricConnection I M ξ).IsEinsteinAt x ↔
      (semiSymmetricNonMetricConnection I M ξ).scalarCurvature x = 6 := by
  rw [isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four hdim hξ x,
    scalarCurvature_ssnmc_dim_three hdim hξ x]
  constructor <;> intro h <;> linarith

/-- In dimension `3` with a unit parallel vector field `ξ`, if the SSNMC `∇̂` is Einstein at `x`,
then `Riĉ_x(u, v) = 2 ⟪u, v⟫` for all tangent vectors `u, v`. -/
theorem ricciTensor_ssnmc_eq_two_mul_inner_of_isEinsteinAt (hdim : Module.finrank ℝ E = 3)
    {ξ : Π x : M, TangentSpace I x} (hξ : IsUnitParallel I ξ)
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection I M ξ) ∞] {x : M}
    (heinst : (semiSymmetricNonMetricConnection I M ξ).IsEinsteinAt x)
    (u v : TangentSpace I x) :
    (semiSymmetricNonMetricConnection I M ξ).ricciTensor x u v = 2 * ⟪u, v⟫_ℝ := by
  have hr : (leviCivitaConnection I M).scalarCurvature x = 4 :=
    (isEinsteinAt_ssnmc_iff_scalarCurvature_eq_four hdim hξ x).mp heinst
  rw [ricciTensor_ssnmc_dim_three_explicit hdim hξ x u v, hr]
  norm_num

end EinsteinAndConstancy

section Constancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a connected real manifold, a differentiable function whose vector-valued manifold
differential `mvfderiv` vanishes everywhere is globally constant. -/
theorem isConst_of_mvfderiv_eq_zero [ConnectedSpace M] {φ : M → ℝ}
    (hφ : MDifferentiable I 𝓘(ℝ) φ) (hzero : ∀ x, mvfderiv I φ x = 0) (x y : M) :
    φ x = φ y :=
  hφ.apply_eq_of_mfderiv_eq_zero (fun z ↦ TauCeti.mvfderiv_eq_zero_iff.mp (hzero z)) x y

end Constancy

end Papers.arxiv_2402_15846
