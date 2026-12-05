module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López, Adela
   Mihai, "Constant sectional curvature surfaces with a semi-symmetric non-metric connection",
   arXiv:2405.12831, https://arxiv.org/abs/2405.12831, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128795. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Intrinsic Sectional Curvature of Smooth Immersed Surfaces in $\mathbb{R}^3$

Abstract-submanifold curvature foundations for smooth isometric immersions of $2$-dimensional
Riemannian manifolds into `EuclideanSpace ℝ (Fin 3)` endowed with a semi-symmetric non-metric
connection under standard Lean axioms:

1. **Immersed mean curvature**: `immersedMeanCurvature`, orthonormal-basis invariance, and
   $2$-dimensional average formula.
2. **Principal-frame curvature identities**: codimension-one factorization of the vector-valued
   second fundamental form, existence of orthonormal principal bases diagonalizing the scalar
   second fundamental form, and the principal-frame curvature contractions.
3. **Intrinsic surface sectional curvature formula**:
   $K = \widetilde{K} + G - \langle P(f x), \nu \rangle H$.

## Main declarations

* `immersedMeanCurvature`, `immersedMeanCurvature_def`,
  `immersedMeanCurvature_eq_sum_orthonormalBasis`,
  `immersedMeanCurvature_eq_average_of_orthonormal`.
* `secondFundamentalForm_eq_inner_smul_unit_normal_dim_two`,
  `exists_orthonormal_principal_basis_dim_two`.
* `inner_curvatureTensor_snm_principal_first`, `inner_curvatureTensor_snm_principal_second`,
  `symmPlaneSectionalCurvature_leviCivita_top_eq_sectionalCurvature`,
  `symmPlaneSectionalCurvature_snm_surface_eq`.

## Source correspondence

- `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`):
  - Sec. 2 (`\label{s2}`, Prop. 2.3):
    `immersedMeanCurvature`, `secondFundamentalForm_eq_inner_smul_unit_normal_dim_two`,
    `exists_orthonormal_principal_basis_dim_two`, `inner_curvatureTensor_snm_principal_first`,
    `inner_curvatureTensor_snm_principal_second`,
    `symmPlaneSectionalCurvature_leviCivita_top_eq_sectionalCurvature`,
    `symmPlaneSectionalCurvature_snm_surface_eq`.
-/

public section

namespace Papers.arxiv_2405_12831

open Bundle CovariantDerivative Function Manifold Module PaperLib.Geometry.Riemannian Set TauCeti
  TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti

noncomputable section

section ImmersedMeanCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The scalar **immersed mean curvature** `H_M` of `f : M → F` at `x : M` with respect to an
ambient vector `ν : F`, defined as half the trace of `⟪secondFundamentalForm I f x · ·, ν⟫_ℝ` over
`stdOrthonormalBasis ℝ (TangentSpace I x)`. -/
def immersedMeanCurvature [IsManifold I 1 M] (f : M → F) (x : M) (ν : F) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ⟪secondFundamentalForm I f x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (stdOrthonormalBasis ℝ (TangentSpace I x) i), ν⟫_ℝ

/-- Unfolding identity for `immersedMeanCurvature`. -/
theorem immersedMeanCurvature_def [IsManifold I 1 M] (f : M → F) (x : M) (ν : F) :
    immersedMeanCurvature I f x ν = (1 / 2 : ℝ) * ∑ i, ⟪secondFundamentalForm I f x
      (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (stdOrthonormalBasis ℝ (TangentSpace I x) i), ν⟫_ℝ := by rfl

variable {I} in
/-- **Orthonormal-basis invariance of `immersedMeanCurvature`**: when `f` is `C²` at `x`,
`immersedMeanCurvature I f x ν` equals half the diagonal sum of
`⟪secondFundamentalForm I f x · ·, ν⟫_ℝ` in any orthonormal basis of `TangentSpace I x`. -/
theorem immersedMeanCurvature_eq_sum_orthonormalBasis [IsManifold I 2 M]
    {f : M → F} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (ν : F)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    immersedMeanCurvature I f x ν =
      (1 / 2 : ℝ) * ∑ i, ⟪secondFundamentalForm I f x (b i) (b i), ν⟫_ℝ := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by norm_num)
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u v ↦ ⟪secondFundamentalForm I f x u v, ν⟫_ℝ)
      (fun u₁ u₂ v ↦ by simp [inner_add_left]) (fun c u v ↦ by simp [real_inner_smul_left])
      (fun u v₁ v₂ ↦ by simp [secondFundamentalForm_add_right I hf, inner_add_left])
      (fun c u v ↦ by simp [secondFundamentalForm_smul_right I hf, real_inner_smul_left])
  rw [immersedMeanCurvature_def]
  exact congrArg ((1 / 2 : ℝ) * ·)
    ((TauCeti.bilinFormTrace_eq_sum B (stdOrthonormalBasis ℝ (TangentSpace I x))).symm.trans
      (TauCeti.bilinFormTrace_eq_sum B b))

variable {I} in
/-- On a `2`-dimensional manifold `M` with `f` `C²` at `x`, `immersedMeanCurvature I f x ν` equals
`(⟪II(e₁, e₁), ν⟫ + ⟪II(e₂, e₂), ν⟫) / 2` for any orthonormal pair `(e₁, e₂)` in
`TangentSpace I x`. -/
theorem immersedMeanCurvature_eq_average_of_orthonormal [IsManifold I 2 M]
    (hdim : Module.finrank ℝ E = 2) {f : M → F} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f x) (ν : F)
    {e₁ e₂ : TangentSpace I x} (he : Orthonormal ℝ ![e₁, e₂]) :
    immersedMeanCurvature I f x ν =
      (⟪secondFundamentalForm I f x e₁ e₁, ν⟫_ℝ +
        ⟪secondFundamentalForm I f x e₂ e₂, ν⟫_ℝ) / 2 := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hdim]
  have hspan : Submodule.span ℝ (Set.range ![e₁, e₂]) = ⊤ :=
    he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdimT])
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (Module.Basis.mk he.linearIndependent hspan.ge).toOrthonormalBasis (by simpa using he)
  rw [immersedMeanCurvature_eq_sum_orthonormalBasis hf ν b, Fin.sum_univ_two]
  simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.mk_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

end ImmersedMeanCurvature

section SurfaceGaussEquation

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section SecondFundamentalFactorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Along a smooth isometric immersion `f : M → ℝ³` of a `2`-manifold with unit normal `ν` at `x`,
the vector-valued second fundamental form factors through `ν` as `II(u, v) = ⟪II(u, v), ν⟫ • ν`.
-/
theorem secondFundamentalForm_eq_inner_smul_unit_normal_dim_two
    (hdim : Module.finrank ℝ E = 2) {f : M → E3} (hf : IsIsometricImmersion I 𝓘(ℝ, E3) ∞ f)
    (x : M) {ν : E3} (hν_orth : ν ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) (u v : TangentSpace I x) :
    secondFundamentalForm I f x u v = ⟪secondFundamentalForm I f x u v, ν⟫_ℝ • ν := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let K := LinearMap.range (mvfderiv I f x).toLinearMap
  have hKorth_dim : Module.finrank ℝ Kᗮ = 1 := by
    have hinj : Function.Injective (mvfderiv I f x).toLinearMap := fun a b hab ↦ by
      have hab' : mvfderiv I f x a = mvfderiv I f x b := hab
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hab'
      exact hf.mfderiv_injective x ((NormedSpace.fromTangentSpace (f x)).injective hab')
    have hK_dim : Module.finrank ℝ K = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace, hdim]
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [finrank_euclideanSpace_fin] at hsum; omega
  have hν_ne : (⟨ν, hν_orth⟩ : Kᗮ) ≠ 0 := fun h0 ↦ by
    have hv0 : ν = 0 := congrArg Subtype.val h0
    rw [hv0, norm_zero] at hν_norm; norm_num at hν_norm
  have htop : (ℝ ∙ (⟨ν, hν_orth⟩ : Kᗮ)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hν_ne, hKorth_dim])
  have hmem : (⟨secondFundamentalForm I f x u v,
      secondFundamentalForm_mem_orthogonal_range I f x u v⟩ : Kᗮ) ∈
        (ℝ ∙ (⟨ν, hν_orth⟩ : Kᗮ)) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hqc : c • ν = secondFundamentalForm I f x u v := congrArg Subtype.val hc
  have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  rw [← hqc, real_inner_smul_left, hν_inner, mul_one]

/-- **Existence of an orthonormal principal basis**: at every point `x` of a smooth immersed
surface `f : M → ℝ³` with ambient vector `ν`, there exists an orthonormal basis `(e₁, e₂)` of
`TangentSpace I x` diagonalizing the scalar second fundamental form (`⟪II(e₁, e₂), ν⟫ = 0`). -/
theorem exists_orthonormal_principal_basis_dim_two
    (hdim : Module.finrank ℝ E = 2) {f : M → E3} (hf : IsIsometricImmersion I 𝓘(ℝ, E3) ∞ f)
    (x : M) (ν : E3) :
    ∃ e₁ e₂ : TangentSpace I x, Orthonormal ℝ ![e₁, e₂] ∧
      Submodule.span ℝ {e₁, e₂} = ⊤ ∧ ⟪secondFundamentalForm I f x e₁ e₂, ν⟫_ℝ = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have _ : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hf2 : ContMDiffAt I 𝓘(ℝ, E3) 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 2 := by rw [TauCeti.finrank_tangentSpace, hdim]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let b₀ : TangentSpace I x := b ⟨0, by omega⟩; let b₁ : TangentSpace I x := b ⟨1, by omega⟩
  have hb00 : ⟪b₀, b₀⟫_ℝ = 1 := by simp [b₀]
  have hb11 : ⟪b₁, b₁⟫_ℝ = 1 := by simp [b₁]
  have hb01 : ⟪b₀, b₁⟫_ℝ = 0 := by
    simp [b₀, b₁, orthonormal_iff_ite.mp b.orthonormal ⟨0, by omega⟩ ⟨1, by omega⟩]
  have hb10 : ⟪b₁, b₀⟫_ℝ = 0 := by rw [real_inner_comm, hb01]
  let h₀₀ : ℝ := ⟪secondFundamentalForm I f x b₀ b₀, ν⟫_ℝ
  let h₀₁ : ℝ := ⟪secondFundamentalForm I f x b₀ b₁, ν⟫_ℝ
  let h₁₁ : ℝ := ⟪secondFundamentalForm I f x b₁ b₁, ν⟫_ℝ
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, (h₁₁ - h₀₀) * Real.sin (2 * θ) + 2 * h₀₁ * Real.cos (2 * θ) = 0 := by
    by_cases hdiff : h₁₁ - h₀₀ = 0
    · refine ⟨Real.pi / 4, ?_⟩
      rw [hdiff, zero_mul, zero_add, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, mul_zero]
    · let t : ℝ := -2 * h₀₁ / (h₁₁ - h₀₀)
      refine ⟨Real.arctan t / 2, ?_⟩
      have hcos_pos : 0 < Real.cos (Real.arctan t) :=
        Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
      have htan := Real.tan_arctan t
      rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_pos.ne'] at htan
      rw [show 2 * (Real.arctan t / 2) = Real.arctan t by ring, htan]
      dsimp only [t]; field_simp [hdiff]; ring
  let e₁ : TangentSpace I x := Real.cos θ • b₀ + Real.sin θ • b₁
  let e₂ : TangentSpace I x := (-Real.sin θ) • b₀ + Real.cos θ • b₁
  have horth : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · change ⟪e₁, e₁⟫_ℝ = 1
      simp only [e₁, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hb00, hb11, hb01, hb10]; linear_combination Real.cos_sq_add_sin_sq θ
    · change ⟪e₁, e₂⟫_ℝ = 0
      simp only [e₁, e₂, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hb00, hb11, hb01, hb10]; ring
    · change ⟪e₂, e₁⟫_ℝ = 0
      simp only [e₁, e₂, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hb00, hb11, hb01, hb10]; ring
    · change ⟪e₂, e₂⟫_ℝ = 1
      simp only [e₂, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hb00, hb11, hb01, hb10]; linear_combination Real.cos_sq_add_sin_sq θ
  have hspan : Submodule.span ℝ {e₁, e₂} = ⊤ := by
    rw [← show Set.range ![e₁, e₂] = ({e₁, e₂} : Set (TangentSpace I x)) by ext z; simp; tauto]
    exact horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hdimT])
  refine ⟨e₁, e₂, horth, hspan, ?_⟩
  have hexp : 2 * ⟪secondFundamentalForm I f x e₁ e₂, ν⟫_ℝ =
      (h₁₁ - h₀₀) * Real.sin (2 * θ) + 2 * h₀₁ * Real.cos (2 * θ) := by
    simp only [e₁, e₂, secondFundamentalForm_add_left, secondFundamentalForm_smul_left,
      secondFundamentalForm_add_right I hf2, secondFundamentalForm_smul_right I hf2,
      inner_add_left, real_inner_smul_left]
    rw [secondFundamentalForm_symm I hf2 b₁ b₀]; dsimp only [h₀₀, h₀₁, h₁₁]
    rw [Real.sin_two_mul, Real.cos_two_mul']; ring
  linarith

end SecondFundamentalFactorization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **First principal-frame curvature identity**: along a smooth isometric immersion `f : M → ℝ³`
of a `2`-manifold with unit normal `ν`, for any orthogonal pair `(e₁, e₂)` with
`⟪II(e₁, e₂), ν⟫ = 0`,
`⟪R̂(e₁, e₂) e₂, e₁⟫ = ⟪R̃(df e₁, df e₂) df e₂, df e₁⟫ + h₁₁ h₂₂ - g₁₁ h₂₂ ⟪P(f x), ν⟫`. -/
theorem inner_curvatureTensor_snm_principal_first
    (hdim : Module.finrank ℝ E = 2) {f : M → E3} (hf : IsIsometricImmersion I 𝓘(ℝ, E3) ∞ f)
    {P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I M (tangentialPart I f P)) ∞]
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (x : M) {ν : E3} (hν_orth : ν ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) {e₁ e₂ : TangentSpace I x}
    (he_orth : ⟪e₁, e₂⟫_ℝ = 0) (hh_orth : ⟪secondFundamentalForm I f x e₁ e₂, ν⟫_ℝ = 0) :
    ⟪(semiSymmetricNonMetricConnection I M (tangentialPart I f P)).curvatureTensor
        x e₁ e₂ e₂, e₁⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).curvatureTensor (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₁))
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₂))
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₂)),
        (tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₁)⟫_ℝ +
        ⟪secondFundamentalForm I f x e₁ e₁, ν⟫_ℝ * ⟪secondFundamentalForm I f x e₂ e₂, ν⟫_ℝ -
        ⟪e₁, e₁⟫_ℝ * ⟪secondFundamentalForm I f x e₂ e₂, ν⟫_ℝ *
          ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (f x) (P (f x)), ν⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, E3) 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  have hII_dot (a b c d : TangentSpace I x) :
      ⟪secondFundamentalForm I f x a b, secondFundamentalForm I f x c d⟫_ℝ =
        ⟪secondFundamentalForm I f x a b, ν⟫_ℝ * ⟪secondFundamentalForm I f x c d, ν⟫_ℝ := by
    have hab :=
      secondFundamentalForm_eq_inner_smul_unit_normal_dim_two hdim hf x hν_orth hν_norm a b
    have hcd :=
      secondFundamentalForm_eq_inner_smul_unit_normal_dim_two hdim hf x hν_orth hν_norm c d
    conv_lhs => rw [hab, hcd]
    rw [real_inner_smul_left, real_inner_smul_right, hν_inner, mul_one]
  have hh21 : ⟪secondFundamentalForm I f x e₂ e₁, ν⟫_ℝ = 0 := by
    rw [secondFundamentalForm_symm I hf2 e₂ e₁, hh_orth]
  have he21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he_orth]
  rw [inner_curvatureTensor_semiSymmetricNonMetricConnection_codim_one I
    (by rw [finrank_euclideanSpace_fin, hdim]) hf hP x hν_orth hν_norm e₁ e₂ e₂ e₁,
    hII_dot, hII_dot]
  simp only [hh_orth, hh21, he21, mul_zero, sub_zero, add_zero]; ring

/-- **Second principal-frame curvature identity**: along a smooth isometric immersion `f : M → ℝ³`
of a `2`-manifold with unit normal `ν`, for any orthogonal pair `(e₁, e₂)` with
`⟪II(e₁, e₂), ν⟫ = 0`,
`⟪R̂(e₂, e₁) e₁, e₂⟫ = ⟪R̃(df e₂, df e₁) df e₁, df e₂⟫ + h₁₁ h₂₂ - g₂₂ h₁₁ ⟪P(f x), ν⟫`. -/
theorem inner_curvatureTensor_snm_principal_second
    (hdim : Module.finrank ℝ E = 2) {f : M → E3} (hf : IsIsometricImmersion I 𝓘(ℝ, E3) ∞ f)
    {P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I M (tangentialPart I f P)) ∞]
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (x : M) {ν : E3} (hν_orth : ν ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) {e₁ e₂ : TangentSpace I x}
    (he_orth : ⟪e₁, e₂⟫_ℝ = 0) (hh_orth : ⟪secondFundamentalForm I f x e₁ e₂, ν⟫_ℝ = 0) :
    ⟪(semiSymmetricNonMetricConnection I M (tangentialPart I f P)).curvatureTensor
        x e₂ e₁ e₁, e₂⟫_ℝ =
      ⟪(semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).curvatureTensor (f x)
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₂))
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₁))
          ((tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₁)),
        (tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x e₂)⟫_ℝ +
        ⟪secondFundamentalForm I f x e₁ e₁, ν⟫_ℝ * ⟪secondFundamentalForm I f x e₂ e₂, ν⟫_ℝ -
        ⟪e₂, e₂⟫_ℝ * ⟪secondFundamentalForm I f x e₁ e₁, ν⟫_ℝ *
          ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (f x) (P (f x)), ν⟫_ℝ := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, E3) 2 f x := (hf.contMDiff.of_le (by simp)) x
  have h := inner_curvatureTensor_snm_principal_first hdim hf hP x hν_orth hν_norm
    (by rw [real_inner_comm, he_orth]) (by rw [secondFundamentalForm_symm I hf2 e₂ e₁, hh_orth])
  linarith

/-- On a `2`-dimensional Riemannian manifold `M`, the Levi-Civita `symmPlaneSectionalCurvature` on
`⊤` agrees with `sectionalCurvature` on every linearly independent tangent pair. -/
theorem symmPlaneSectionalCurvature_leviCivita_top_eq_sectionalCurvature
    (hdim : Module.finrank ℝ E = 2) (x : M) {u v : TangentSpace I x}
    (hli : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I M).symmPlaneSectionalCurvature x ⊤ =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v := by
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (TangentSpace I x)) = 2 := by
    rw [finrank_top, TauCeti.finrank_tangentSpace, hdim]
  rw [(leviCivitaConnection I M).symmPlaneSectionalCurvature_eq_symmSectionalCurvature x htop
      Submodule.mem_top Submodule.mem_top hli,
    (leviCivitaConnection I M).symmSectionalCurvature_eq_sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u v]

/-- **Intrinsic semi-symmetric non-metric sectional curvature formula (`K = K̃ + G - ⟨C, N⟩ H`)**:
for any smooth isometric immersion `f : M → ℝ³` of a `2`-dimensional Riemannian manifold with unit
normal `ν` at `x` and any smooth ambient vector field `P` on `ℝ³`, the intrinsic sectional
curvature of `M` equals the ambient sectional curvature of its tangent plane plus the Levi-Civita
Gaussian curvature minus `⟪P(f x), ν⟫` times the immersed mean curvature. -/
theorem symmPlaneSectionalCurvature_snm_surface_eq
    (hdim : Module.finrank ℝ E = 2) {f : M → E3} (hf : IsIsometricImmersion I 𝓘(ℝ, E3) ∞ f)
    {P : Π y : E3, TangentSpace 𝓘(ℝ, E3) y} (hP : CMDiff ∞ (T% P))
    [ContMDiffCovariantDerivative
      (semiSymmetricNonMetricConnection I M (tangentialPart I f P)) ∞]
    [ContMDiffCovariantDerivative (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P) ∞]
    (x : M) {ν : E3} (hν_orth : ν ∈ (LinearMap.range (mvfderiv I f x).toLinearMap)ᗮ)
    (hν_norm : ‖ν‖ = 1) :
    (semiSymmetricNonMetricConnection I M (tangentialPart I f P)).symmPlaneSectionalCurvature x ⊤ =
      (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3 P).symmPlaneSectionalCurvature (f x)
          (Submodule.map (tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm.toLinearMap
            (LinearMap.range (mvfderiv I f x).toLinearMap)) +
        (leviCivitaConnection I M).symmPlaneSectionalCurvature x ⊤ -
        ⟪tangentSpaceCastModel 𝓘(ℝ, E3) (f x) (P (f x)), ν⟫_ℝ *
          immersedMeanCurvature I f x ν := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf2 : ContMDiffAt I 𝓘(ℝ, E3) 2 f x := (hf.contMDiff.of_le (by simp)) x
  obtain ⟨e₁, e₂, horth, -, hh_orth⟩ := exists_orthonormal_principal_basis_dim_two hdim hf x ν
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    simpa only [Matrix.cons_val_zero, ↓reduceIte] using orthonormal_iff_ite.mp horth 0 0
  have he22 : ⟪e₂, e₂⟫_ℝ = 1 := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte] using
      orthonormal_iff_ite.mp horth 1 1
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_ne_one, ↓reduceIte] using
      orthonormal_iff_ite.mp horth 0 1
  have hK_M := (semiSymmetricNonMetricConnection I M
    (tangentialPart I f P)).symmPlaneSectionalCurvature_eq_of_orthonormal x
      (by rw [finrank_top, TauCeti.finrank_tangentSpace, hdim])
      Submodule.mem_top Submodule.mem_top horth
  let castSymm := (tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm
  have hinj : Function.Injective (mvfderiv I f x).toLinearMap := fun a b hab ↦ by
    have hab' : mvfderiv I f x a = mvfderiv I f x b := hab
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hab'
    exact hf.mfderiv_injective x ((NormedSpace.fromTangentSpace (f x)).injective hab')
  have hP_dim : Module.finrank ℝ (Submodule.map castSymm.toLinearMap
      (LinearMap.range (mvfderiv I f x).toLinearMap)) = 2 := by
    rw [LinearEquiv.finrank_map_eq castSymm.toLinearEquiv, LinearMap.finrank_range_of_inj hinj,
      TauCeti.finrank_tangentSpace, hdim]
  have hiso (a b : TangentSpace I x) :
      ⟪castSymm (mvfderiv I f x a), castSymm (mvfderiv I f x b)⟫_ℝ = ⟪a, b⟫_ℝ := by
    change ⟪mvfderiv I f x a, mvfderiv I f x b⟫_ℝ = ⟪a, b⟫_ℝ
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  have horth_amb :
      Orthonormal ℝ ![castSymm (mvfderiv I f x e₁), castSymm (mvfderiv I f x e₂)] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · change ⟪castSymm (mvfderiv I f x e₁), castSymm (mvfderiv I f x e₁)⟫_ℝ = 1; rw [hiso, he11]
    · change ⟪castSymm (mvfderiv I f x e₁), castSymm (mvfderiv I f x e₂)⟫_ℝ = 0; rw [hiso, he12]
    · change ⟪castSymm (mvfderiv I f x e₂), castSymm (mvfderiv I f x e₁)⟫_ℝ = 0
      rw [hiso, real_inner_comm, he12]
    · change ⟪castSymm (mvfderiv I f x e₂), castSymm (mvfderiv I f x e₂)⟫_ℝ = 1; rw [hiso, he22]
  have hK_amb := (semiSymmetricNonMetricConnection 𝓘(ℝ, E3) E3
    P).symmPlaneSectionalCurvature_eq_of_orthonormal (f x) hP_dim
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ e₁))
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ e₂)) horth_amb
  simp only [show ∀ a : TangentSpace I x,
      ((castSymm.toLinearMap) ((mvfderiv I f x).toLinearMap a)) =
        (tangentSpaceCastModel 𝓘(ℝ, E3) (f x)).symm (mvfderiv I f x a) from fun _ ↦ rfl] at hK_amb
  have hG : (leviCivitaConnection I M).symmPlaneSectionalCurvature x ⊤ =
      ⟪secondFundamentalForm I f x e₁ e₁, ν⟫_ℝ * ⟪secondFundamentalForm I f x e₂ e₂, ν⟫_ℝ := by
    have hν_inner : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
    have hII := secondFundamentalForm_eq_inner_smul_unit_normal_dim_two hdim hf x hν_orth hν_norm
    have hh21 : ⟪secondFundamentalForm I f x e₂ e₁, ν⟫_ℝ = 0 := by
      rw [secondFundamentalForm_symm I hf2 e₂ e₁, hh_orth]
    rw [symmPlaneSectionalCurvature_leviCivita_top_eq_sectionalCurvature hdim x
        horth.linearIndependent,
      (leviCivitaConnection I M).sectionalCurvature_eq_of_orthonormal _ x e₁ e₂ horth,
      inner_curvatureTensor_eq_secondFundamentalForm I (hf.of_le (by simp)) x e₁ e₂ e₂ e₁,
      hII e₂ e₂, hII e₁ e₁, hII e₁ e₂, hII e₂ e₁]
    simp only [real_inner_smul_left, real_inner_smul_right, hν_inner, mul_one, hh_orth, hh21]; ring
  have hH := immersedMeanCurvature_eq_average_of_orthonormal hdim hf2 ν horth
  have h1 := inner_curvatureTensor_snm_principal_first hdim hf hP x hν_orth hν_norm he12 hh_orth
  have h2 := inner_curvatureTensor_snm_principal_second hdim hf hP x hν_orth hν_norm he12 hh_orth
  rw [he11] at h1; rw [he22] at h2
  rw [hK_M, h1, h2, hK_amb, hG, hH]; ring

end SurfaceGaussEquation

end

end Papers.arxiv_2405_12831

end
