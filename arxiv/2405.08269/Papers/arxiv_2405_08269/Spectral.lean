module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2405_08269.Defs
public import Papers.arxiv_2405_08269.Linearized
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace

/-!
# Spectral Band Projections, Linearized Lower Bounds, and Compact Infinite-Rank Spectra

This module formalizes the spectral-family localization `G_{λ_k} = F_{3λ_k/2} - F_{λ_k/2}` on a
real Hilbert space via complexification and Tau Ceti's Borel functional calculus, derives the
worst-case linearized lower bound
`‖xHat_{α_k}^{δ_k} - xDag‖² ≥ δ_k² (λ_k / 2) / (α_k + 3λ_k/2)²` yielding `α_k / δ_k → ∞`, and
establishes positive spectral accumulation at `0` for `A A*` whenever `A` is compact with
infinite rank (`arXiv:2405.08269`).

## Main declarations

* `Papers.arxiv_2405_08269.exists_spectralBandProjection`: existence of a nonzero orthogonal
  projection `G : Y →L[ℝ] Y` commuting with a self-adjoint operator `T` and localizing its
  quadratic form to `[lam / 2, 3 * lam / 2]` for any `0 < lam` in `spectrum ℝ T`.
* `Papers.arxiv_2405_08269.linearized_resolvent_lower_bound_of_band`: construction of the
  adversarial perturbation `yDelta = y - lam • G z` achieving the lower bound
  `lam ^ 3 / (2 * (alpha + 3 * lam / 2) ^ 2) ≤
    ‖linearizedMinimizer A xStar xDag y yDelta alpha - xDag‖ ^ 2`.
* `Papers.arxiv_2405_08269.tendsto_alpha_div_delta_atTop_of_linearized_rate`: divergence
  `alpha (lam k) (ySeq k) / lam k → ∞` under an `o(delta^(1/2))` linearized convergence rate.
* `Papers.arxiv_2405_08269.exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator`:
  existence of a sequence of positive points in `spectrum ℝ (A.comp A.adjoint)` tending to `0`
  when `A` is compact with infinite rank.

## Source correspondence

* Spectral band projection `G_{λ_k}` (`main.tex`, lines 286–291):
  `exists_spectralBandProjection`.
* Adversarial perturbation and lower bound `\eqref{MDPS2}` (`main.tex`, lines 292–347):
  `linearized_resolvent_lower_bound_of_band`,
  `tendsto_alpha_div_delta_atTop_of_linearized_rate`.
* Compact infinite-rank spectral accumulation (`main.tex`, lines 168–170):
  `exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ComplexConjugate

section ComplexConjugationHelpers

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private noncomputable def conjL2 :
    WithLp 2 (TauCeti.Complexification Y) ≃ₗᵢ[ℝ] WithLp 2 (TauCeti.Complexification Y) where
  toFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  invFun z := WithLp.toLp 2 ⟨z.ofLp.re, -z.ofLp.im⟩
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [add_comm]
  map_smul' r _ := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  left_inv z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    ext <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq,
      WithLp.complexification_norm_sq_eq]
    simp

@[simp]
private theorem conjL2_apply_re (z : WithLp 2 (TauCeti.Complexification Y)) :
    (conjL2 z).ofLp.re = z.ofLp.re := rfl

@[simp]
private theorem conjL2_apply_im (z : WithLp 2 (TauCeti.Complexification Y)) :
    (conjL2 z).ofLp.im = -z.ofLp.im := rfl

@[simp]
private theorem conjL2_conjL2 (z : WithLp 2 (TauCeti.Complexification Y)) :
    conjL2 (conjL2 z) = z := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

@[simp]
private theorem conjL2_toLp_ofReal (x : Y) :
    conjL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

private theorem conjL2_smul_complex (c : ℂ) (z : WithLp 2 (TauCeti.Complexification Y)) :
    conjL2 (c • z) = star c • conjL2 z := by
  apply WithLp.ofLp_injective 2
  ext <;> simp [sub_eq_add_neg, add_comm]

private theorem inner_conjL2_conjL2 (z w : WithLp 2 (TauCeti.Complexification Y)) :
    ⟪conjL2 z, conjL2 w⟫_ℂ = star ⟪z, w⟫_ℂ := by
  apply Complex.ext <;> simp [real_inner_comm]
  ring

private noncomputable def conjOp
    (B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y) :=
  { toFun := fun z ↦ conjL2 (B (conjL2 z))
    map_add' := fun z w ↦ by simp
    map_smul' := fun c z ↦ by
      simp only [RingHom.id_apply, conjL2_smul_complex, map_smul, star_star]
    cont := conjL2.continuous.comp (B.continuous.comp conjL2.continuous) }

@[simp]
private theorem conjOp_apply
    (B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y))
    (z : WithLp 2 (TauCeti.Complexification Y)) :
    conjOp B z = conjL2 (B (conjL2 z)) := rfl

private theorem conjOp_one :
    conjOp (1 : WithLp 2 (TauCeti.Complexification Y) →L[ℂ]
      WithLp 2 (TauCeti.Complexification Y)) = 1 := by
  ext z
  simp

private theorem conjOp_mul
    (B₁ B₂ : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    conjOp (B₁ * B₂) = conjOp B₁ * conjOp B₂ := by
  ext z
  simp

private theorem conjOp_add
    (B₁ B₂ : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    conjOp (B₁ + B₂) = conjOp B₁ + conjOp B₂ := by
  ext z
  simp

private theorem conjOp_smul (c : ℂ)
    (B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    conjOp (c • B) = star c • conjOp B := by
  ext z
  simp [conjL2_smul_complex]

private theorem conjOp_sum {ι : Type*} (s : Finset ι)
    (f : ι → WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    conjOp (∑ i ∈ s, f i) = ∑ i ∈ s, conjOp (f i) := by
  ext z
  simp

private theorem norm_conjOp
    (B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    ‖conjOp B‖ = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun z ↦ ?_
    simp only [conjOp_apply, conjL2.norm_map]
    simpa [conjL2.norm_map] using B.le_opNorm (conjL2 z)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjOp B)) fun z ↦ ?_
    have h1 := (conjOp B).le_opNorm (conjL2 z)
    simp only [conjOp_apply, conjL2_conjL2, conjL2.norm_map] at h1
    exact h1

private theorem continuous_conjOp :
    Continuous (conjOp :
      (WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) →
        (WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y))) := by
  let conjOpLin :
      (WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) →ₗ[ℝ]
        (WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :=
    { toFun := conjOp
      map_add' := conjOp_add
      map_smul' := fun (r : ℝ) B ↦ by
        ext z
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, conjOp_apply]
        have hr : r • B (conjL2 z) = (r : ℂ) • B (conjL2 z) := by
          apply WithLp.ofLp_injective 2
          ext <;> simp
        rw [hr, conjL2_smul_complex, Complex.star_def, Complex.conj_ofReal]
        apply WithLp.ofLp_injective 2
        ext <;> simp }
  exact (conjOpLin.mkContinuous 1 fun B ↦ by rw [one_mul]; exact (norm_conjOp B).le).continuous

private theorem conjOp_complexifyL2 (T : Y →L[ℝ] Y) :
    conjOp T.complexifyL2 = T.complexifyL2 := by
  ext1 z
  apply WithLp.ofLp_injective 2
  ext <;> simp

end ComplexConjugationHelpers

section ComplexConjugationSpectral

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem conjOp_star
    (B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :
    conjOp (star B) = star (conjOp B) := by
  refine (ContinuousLinearMap.eq_adjoint_iff (conjOp (star B)) (conjOp B)).2 fun z w ↦ ?_
  calc ⟪conjOp (star B) z, w⟫_ℂ
      = ⟪conjL2 ((star B) (conjL2 z)), conjL2 (conjL2 w)⟫_ℂ := by simp
    _ = star ⟪(star B) (conjL2 z), conjL2 w⟫_ℂ := inner_conjL2_conjL2 _ _
    _ = star ⟪conjL2 z, B (conjL2 w)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪conjL2 (conjL2 z), conjL2 (B (conjL2 w))⟫_ℂ :=
        (inner_conjL2_conjL2 _ _).symm
    _ = ⟪z, conjOp B w⟫_ℂ := by simp

private noncomputable def starContinuousMap {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) :
    C(K, ℂ) where
  toFun x := star (f x)
  continuous_toFun := continuous_star.comp f.continuous

@[simp]
private theorem starContinuousMap_apply {K : Type*} [TopologicalSpace K] (f : C(K, ℂ)) (x : K) :
    starContinuousMap f x = star (f x) := rfl

private theorem continuous_starContinuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K] :
    Continuous (starContinuousMap : C(K, ℂ) → C(K, ℂ)) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hfg ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε] at hfg ⊢
  intro x
  rw [dist_eq_norm, starContinuousMap_apply, starContinuousMap_apply, ← star_sub, norm_star]
  simpa [dist_eq_norm] using hfg x

private theorem conjOp_cfcHom_eq_cfcHom_star_of_conjOp
    {B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)}
    (hB_sa : IsSelfAdjoint B) (hB_norm : IsStarNormal B) (hB_conj : conjOp B = B)
    (f : C(spectrum ℂ B, ℂ)) :
    conjOp (cfcHom hB_norm f) = cfcHom hB_norm (starContinuousMap f) := by
  let φ : C(spectrum ℂ B, ℂ) →⋆ₐ[ℂ]
      (WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)) :=
    { toFun := fun g ↦ conjOp (cfcHom hB_norm (starContinuousMap g))
      map_one' := by
        have h1 : starContinuousMap (1 : C(spectrum ℂ B, ℂ)) = 1 := by
          ext; simp
        simp [h1, conjOp_one]
      map_mul' := fun g₁ g₂ ↦ by
        have hm : starContinuousMap (g₁ * g₂) = starContinuousMap g₁ * starContinuousMap g₂ := by
          ext; simp [star_mul, mul_comm]
        simp [hm, conjOp_mul]
      map_zero' := by
        have hz : starContinuousMap (0 : C(spectrum ℂ B, ℂ)) = 0 := by
          ext; simp
        rw [hz, map_zero]
        ext z
        simp
      map_add' := fun g₁ g₂ ↦ by
        have ha : starContinuousMap (g₁ + g₂) = starContinuousMap g₁ + starContinuousMap g₂ := by
          ext; simp
        simp [ha, conjOp_add]
      commutes' := fun c ↦ by
        have hc :
            starContinuousMap (algebraMap ℂ C(spectrum ℂ B, ℂ) c) =
              algebraMap ℂ C(spectrum ℂ B, ℂ) (star c) := by
          ext; simp
        rw [hc, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, conjOp_smul, star_star,
          conjOp_one]
        rfl
      map_star' := fun g ↦ by
        have hs : starContinuousMap (star g) = star (starContinuousMap g) := by
          ext; simp
        rw [hs, map_star, conjOp_star] }
  have hφ_cont : Continuous φ :=
    continuous_conjOp.comp ((cfcHom_continuous hB_norm).comp continuous_starContinuousMap)
  have hφ_id : φ (.restrict (spectrum ℂ B) <| .id ℂ) = B := by
    have hid :
        starContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ B)) =
          (ContinuousMap.id ℂ).restrict (spectrum ℂ B) := by
      ext z
      have hz : (z : ℂ).im = 0 := hB_sa.im_eq_zero_of_mem_spectrum z.2
      simp [Complex.conj_eq_iff_im, hz]
    change conjOp (cfcHom hB_norm
      (starContinuousMap ((ContinuousMap.id ℂ).restrict (spectrum ℂ B)))) = B
    rw [hid, cfcHom_id, hB_conj]
  have heq := congrArg (fun ψ ↦ ψ (starContinuousMap f))
    (cfcHom_eq_of_continuous_of_map_id (ha := hB_norm) φ hφ_cont hφ_id)
  have hss : starContinuousMap (starContinuousMap f) = f := by
    ext; simp
  simpa [φ, hss] using heq.symm

private noncomputable def conjPVM {Ω : Type*} [MeasurableSpace Ω]
    (P : TauCeti.ProjValMeasure Ω (WithLp 2 (TauCeti.Complexification Y))) :
    TauCeti.ProjValMeasure Ω (WithLp 2 (TauCeti.Complexification Y)) where
  proj C hC := conjOp (P.proj C hC)
  diag ξ := P.diag (conjL2 ξ)
  diag_finite ξ := P.diag_finite (conjL2 ξ)
  inner_proj C hC ξ := by
    calc ⟪ξ, conjOp (P.proj C hC) ξ⟫_ℂ
        = ⟪conjL2 (conjL2 ξ), conjL2 (P.proj C hC (conjL2 ξ))⟫_ℂ := by simp
      _ = star ⟪conjL2 ξ, P.proj C hC (conjL2 ξ)⟫_ℂ := inner_conjL2_conjL2 _ _
      _ = star (((P.diag (conjL2 ξ) C).toReal : ℂ)) := by rw [P.inner_proj]
      _ = ((P.diag (conjL2 ξ) C).toReal : ℂ) := Complex.conj_ofReal _
  proj_univ := by
    ext z; simp [P.proj_univ]
  proj_inter C₁ C₂ hC₁ hC₂ := by
    rw [← conjOp_mul, P.proj_inter]

@[simp]
private theorem conjPVM_proj {Ω : Type*} [MeasurableSpace Ω]
    (P : TauCeti.ProjValMeasure Ω (WithLp 2 (TauCeti.Complexification Y)))
    (C : Set Ω) (hC : MeasurableSet C) :
    (conjPVM P).proj C hC = conjOp (P.proj C hC) := rfl

private theorem conjOp_spectralPVM_integral_ofContinuousMap_of_conjOp
    {B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)}
    (hB_sa : IsSelfAdjoint B) (hB_norm : IsStarNormal B) (hB_conj : conjOp B = B)
    (f : C(spectrum ℂ B, ℂ)) :
    conjOp ((@ContinuousLinearMap.spectralPVM _ _ _ _ B hB_norm).integral
      (TauCeti.BoundedBorelFunction.ofContinuousMap f)) =
      cfcHom hB_norm (starContinuousMap f) :=
  (congrArg conjOp
    ((congrArg (fun φ ↦ φ (TauCeti.BoundedBorelFunction.ofContinuousMap f))
      (@ContinuousLinearMap.integral_spectralPVM _ _ _ _ B hB_norm)).trans
      (@ContinuousLinearMap.borelCalculus_ofContinuousMap _ _ _ _ B hB_norm f))).trans
    (conjOp_cfcHom_eq_cfcHom_star_of_conjOp hB_sa hB_norm hB_conj f)

private theorem conjOp_spectralPVM_proj_of_conjOp
    {B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ] WithLp 2 (TauCeti.Complexification Y)}
    (hB_sa : IsSelfAdjoint B) (hB_norm : IsStarNormal B) (hB_conj : conjOp B = B)
    (S : Set (spectrum ℂ B)) (hS : MeasurableSet S) :
    conjOp ((@ContinuousLinearMap.spectralPVM _ _ _ _ B hB_norm).proj S hS) =
      (@ContinuousLinearMap.spectralPVM _ _ _ _ B hB_norm).proj S hS := by
  let P := @ContinuousLinearMap.spectralPVM _ _ _ _ B hB_norm
  have hP'_eq : conjPVM P = P := by
    rw [@ContinuousLinearMap.eq_spectralPVM_iff _ _ _ _ B hB_norm]
    intro f
    have hall :
        ∀ g : TauCeti.BoundedBorelFunction (spectrum ℂ B),
          (conjPVM P).integral g = conjOp (P.integral (star g)) := by
      intro g
      induction g using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
      | hp =>
        exact isClosed_eq (conjPVM P).continuous_integral
          (continuous_conjOp.comp (P.continuous_integral.comp continuous_star))
      | ih s =>
        rw [(conjPVM P).integral_ofSimpleFunc, map_star,
          P.integral_ofSimpleFunc, star_sum, conjOp_sum]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hproj_sa : IsSelfAdjoint (P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c)) :=
          P.isSelfAdjoint_proj _ _
        rw [conjPVM_proj, star_smul, hproj_sa.star_eq, conjOp_smul, star_star]
    have hcont_star :
        star (TauCeti.BoundedBorelFunction.ofContinuousMap f) =
          TauCeti.BoundedBorelFunction.ofContinuousMap (starContinuousMap f) := by
      ext x; simp
    have hss : starContinuousMap (starContinuousMap f) = f := by
      ext; simp
    exact (hall (TauCeti.BoundedBorelFunction.ofContinuousMap f)).trans
      ((congrArg (fun g ↦ conjOp (P.integral g)) hcont_star).trans
        ((conjOp_spectralPVM_integral_ofContinuousMap_of_conjOp
          hB_sa hB_norm hB_conj (starContinuousMap f)).trans
          (congrArg (cfcHom hB_norm) hss)))
  exact congrArg (fun Q ↦ Q.proj S hS) hP'_eq

private theorem conjOp_spectralPVM_proj {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    (hTc_norm : IsStarNormal T.complexifyL2)
    (B : Set (spectrum ℂ T.complexifyL2)) (hB : MeasurableSet B) :
    conjOp (T.complexifyL2.spectralPVM.proj B hB) = T.complexifyL2.spectralPVM.proj B hB :=
  conjOp_spectralPVM_proj_of_conjOp
    (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT) hTc_norm (conjOp_complexifyL2 T) B hB

end ComplexConjugationSpectral

section SpectralBandProjection

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- For a bounded self-adjoint operator `T : Y →L[ℝ] Y` on a real Hilbert space and any
`0 < lam` in `spectrum ℝ T`, there exists a nonzero orthogonal projection `G : Y →L[ℝ] Y`
commuting with `T` whose quadratic form satisfies
`(lam / 2) * ‖G v‖ ^ 2 ≤ ⟪G v, T (G v)⟫_ℝ ≤ (3 * lam / 2) * ‖G v‖ ^ 2` for all `v : Y`. -/
theorem exists_spectralBandProjection {T : Y →L[ℝ] Y} (hT : IsSelfAdjoint T)
    {lam : ℝ} (hlam : 0 < lam) (hmem : lam ∈ spectrum ℝ T) :
    ∃ G : Y →L[ℝ] Y,
      G ≠ 0 ∧
      IsStarProjection G ∧
      G.comp T = T.comp G ∧
      ∀ v : Y, (lam / 2) * ‖G v‖ ^ 2 ≤ ⟪G v, T (G v)⟫_ℝ ∧
        ⟪G v, T (G v)⟫_ℝ ≤ (3 * lam / 2) * ‖G v‖ ^ 2 := by
  have hTc : IsSelfAdjoint T.complexifyL2 :=
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hT
  have hTc_norm : IsStarNormal T.complexifyL2 := hTc.isStarNormal
  have hmemR : lam ∈ spectrum ℝ T.complexifyL2 := by
    rw [ContinuousLinearMap.spectrum_complexifyL2 hT]
    exact hmem
  have hmemC : (lam : ℂ) ∈ spectrum ℂ T.complexifyL2 := by
    have := (spectrum.algebraMap_mem_iff ℂ (a := T.complexifyL2) (r := lam)).2 hmemR
    simpa using this
  let U : Set (spectrum ℂ T.complexifyL2) :=
    {z | lam / 2 < (z : ℂ).re ∧ (z : ℂ).re < 3 * lam / 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const)
  have hU_ne : U.Nonempty := ⟨⟨(lam : ℂ), hmemC⟩, by simp [U]; constructor <;> linarith⟩
  let P_C := T.complexifyL2.spectralPVM.proj U hU_open.measurableSet
  have hPC_ne : P_C ≠ 0 := T.complexifyL2.spectralPVM_proj_ne_zero hU_open hU_ne
  have hPC_conj : conjOp P_C = P_C := conjOp_spectralPVM_proj hT hTc_norm U hU_open.measurableSet
  have hPC_real (x : Y) :
      P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
        WithLp.toLp 2 (TauCeti.Complexification.ofReal
          ((P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re)) := by
    have h1 := congrArg (fun B ↦ B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))) hPC_conj
    simp only [conjOp_apply, conjL2_toLp_ofReal] at h1
    have him : (P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.im = 0 := by
      have him' := congrArg (fun z : WithLp 2 (TauCeti.Complexification Y) ↦ z.ofLp.im) h1
      simp only [conjL2_apply_im] at him'
      set vim : Y := (P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.im
      change -vim = vim at him'
      have h2vim : (2 : ℝ) • vim = 0 := by
        rw [two_smul]
        calc vim + vim = -vim + vim := by rw [him']
          _ = 0 := neg_add_cancel vim
      exact (smul_eq_zero.1 h2vim).resolve_left two_ne_zero
    apply WithLp.ofLp_injective 2
    ext <;> simp [him]
  let embLin : Y →ₗ[ℝ] WithLp 2 (TauCeti.Complexification Y) :=
    { toFun := fun x ↦ WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
      map_add' := fun x₁ x₂ ↦ by
        apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2; ext <;> simp }
  let emb : Y →L[ℝ] WithLp 2 (TauCeti.Complexification Y) :=
    embLin.mkContinuous 1 fun x ↦ by simp [embLin]
  let projReLin : WithLp 2 (TauCeti.Complexification Y) →ₗ[ℝ] Y :=
    { toFun := fun z ↦ z.ofLp.re
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let projRe : WithLp 2 (TauCeti.Complexification Y) →L[ℝ] Y :=
    projReLin.mkContinuous 1 fun z ↦ by
      rw [one_mul]
      have hsq : ‖z.ofLp.re‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [WithLp.complexification_norm_sq_eq]
        linarith [sq_nonneg ‖z.ofLp.im‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  let G : Y →L[ℝ] Y := projRe.comp ((P_C.restrictScalars ℝ).comp emb)
  have hG_apply (x : Y) :
      G x = (P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re := rfl
  have hPC_emb (x : Y) :
      P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
        WithLp.toLp 2 (TauCeti.Complexification.ofReal (G x)) :=
    hPC_real x
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro hG0
    apply hPC_ne
    ext1 z
    have hz : z = WithLp.toLp 2 (TauCeti.Complexification.ofReal z.ofLp.re) +
        Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal z.ofLp.im) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add, TauCeti.Complexification.re_add_I_smul_im,
        WithLp.toLp_ofLp]
    rw [hz, map_add, map_smul, hPC_emb, hPC_emb]
    simp [hG0]
  · rw [isStarProjection_iff']
    refine ⟨?_, ?_⟩
    · ext x
      simp only [mul_apply_eq_comp]
      have h1 := congrArg (fun z : WithLp 2 (TauCeti.Complexification Y) ↦ z.ofLp.re)
        (T.complexifyL2.spectralPVM.proj_apply_proj U hU_open.measurableSet
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)))
      rw [hPC_emb x, hPC_emb (G x)] at h1
      simpa [hG_apply] using h1
    · rw [← isSelfAdjoint_iff, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      have hsym := (T.complexifyL2.spectralPVM.isSelfAdjoint_proj U
        hU_open.measurableSet).isSymmetric
      have h1 := congrArg Complex.re
        (hsym (WithLp.toLp 2 (TauCeti.Complexification.ofReal u))
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal v)))
      change (⟪P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal u)),
          WithLp.toLp 2 (TauCeti.Complexification.ofReal v)⟫_ℂ).re =
        (⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal u),
          P_C (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))⟫_ℂ).re at h1
      rw [hPC_emb u, hPC_emb v] at h1
      simpa using h1
  · ext x
    have hcommC : Commute T.complexifyL2 P_C :=
      (T.complexifyL2.forall_commute_spectralPVM_proj_iff T.complexifyL2).2
        (Commute.refl T.complexifyL2) U hU_open.measurableSet
    have h1 := congrArg (fun z : WithLp 2 (TauCeti.Complexification Y) ↦ z.ofLp.re)
      (congrArg (fun B : WithLp 2 (TauCeti.Complexification Y) →L[ℂ]
        WithLp 2 (TauCeti.Complexification Y) ↦
        B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))) hcommC.symm)
    simp only [mul_apply_eq_comp,
      ContinuousLinearMap.complexifyL2_toLp_ofReal, hPC_emb] at h1
    simpa [ContinuousLinearMap.comp_apply, hG_apply] using h1
  · intro v
    set w := G v
    set ξ := WithLp.toLp 2 (TauCeti.Complexification.ofReal w)
    have hPξ : P_C ξ = ξ := by
      have h1 := T.complexifyL2.spectralPVM.proj_apply_proj U hU_open.measurableSet
        (WithLp.toLp 2 (TauCeti.Complexification.ofReal v))
      rw [hPC_emb v] at h1
      exact h1
    let idC : C(spectrum ℂ T.complexifyL2, ℂ) :=
      (ContinuousMap.id ℂ).restrict (spectrum ℂ T.complexifyL2)
    have hid_val :
        (fun z : spectrum ℂ T.complexifyL2 ↦
          (TauCeti.BoundedBorelFunction.ofContinuousMap idC) z) =
          (fun z : spectrum ℂ T.complexifyL2 ↦ (z : ℂ)) := by
      ext z
      simp [idC]
    have hid_re (z : spectrum ℂ T.complexifyL2) :
        ((TauCeti.BoundedBorelFunction.ofContinuousMap idC) z).re = (z : ℂ).re := by
      simp [idC]
    have hintC : Integrable
        (fun z : spectrum ℂ T.complexifyL2 ↦
          (TauCeti.BoundedBorelFunction.ofContinuousMap idC) z)
        (T.complexifyL2.diagMeasure ξ) := by
      rw [hid_val]
      exact continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hinner_eq :
        ⟪G v, T (G v)⟫_ℝ =
          ∫ z, (z : ℂ).re ∂(T.complexifyL2.diagMeasure ξ) := by
      have hid := T.complexifyL2.inner_borelCalculus_self
        (TauCeti.BoundedBorelFunction.ofContinuousMap idC) ξ
      rw [T.complexifyL2.borelCalculus_restrict_id] at hid
      have hre := congrArg Complex.re hid
      simp only [ξ, ContinuousLinearMap.complexifyL2_toLp_ofReal,
        WithLp.complexification_re_inner, TauCeti.Complexification.ofReal_re,
        TauCeti.Complexification.ofReal_im, inner_zero_left, add_zero] at hre
      change ⟪w, T w⟫_ℝ =
        (∫ z : spectrum ℂ T.complexifyL2,
          (TauCeti.BoundedBorelFunction.ofContinuousMap idC) z ∂(T.complexifyL2.diagMeasure ξ)).re
        at hre
      exact hre.trans
        ((integral_re hintC).symm.trans (integral_congr_ae (Eventually.of_forall hid_re)))
    have hnull_compl : T.complexifyL2.diagMeasure ξ Uᶜ = 0 := by
      have hcomp := T.complexifyL2.spectralPVM.proj_compl U hU_open.measurableSet
      have h0 : T.complexifyL2.spectralPVM.proj Uᶜ hU_open.measurableSet.compl ξ = 0 := by
        rw [hcomp]
        simp [P_C, hPξ]
      have hinner0 :
          ⟪ξ, T.complexifyL2.spectralPVM.proj Uᶜ hU_open.measurableSet.compl ξ⟫_ℂ = 0 := by
        rw [h0, inner_zero_right]
      rw [T.complexifyL2.spectralPVM.inner_proj, T.complexifyL2.spectralPVM_diag] at hinner0
      have hreal0 : ((T.complexifyL2.diagMeasure ξ).real Uᶜ) = 0 := by
        simpa [measureReal_def] using congrArg Complex.re hinner0
      rw [measureReal_eq_zero_iff] at hreal0
      exact hreal0
    have hae_U : ∀ᵐ z ∂(T.complexifyL2.diagMeasure ξ), z ∈ U := by
      rw [ae_iff]
      exact hnull_compl
    have hmass : (T.complexifyL2.diagMeasure ξ).real Set.univ = ‖G v‖ ^ 2 := by
      rw [T.complexifyL2.diagMeasure_real_univ]
      simp [ξ, w]
    have hint_const (c : ℝ) :
        ∫ _ : spectrum ℂ T.complexifyL2, c ∂(T.complexifyL2.diagMeasure ξ) = c * ‖G v‖ ^ 2 := by
      rw [integral_const, hmass, smul_eq_mul, mul_comm]
    have hint_U : Integrable (fun z : spectrum ℂ T.complexifyL2 ↦ (z : ℂ).re)
        (T.complexifyL2.diagMeasure ξ) :=
      (Complex.continuous_re.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hinner_eq]
    refine ⟨?_, ?_⟩
    · rw [← hint_const (lam / 2)]
      refine integral_mono_ae (integrable_const _) hint_U ?_
      filter_upwards [hae_U] with z hz
      exact hz.1.le
    · rw [← hint_const (3 * lam / 2)]
      refine integral_mono_ae hint_U (integrable_const _) ?_
      filter_upwards [hae_U] with z hz
      exact hz.2.le

end SpectralBandProjection

section LinearizedLowerBound

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Adversarial perturbation bound (`\eqref{MDPS2}`): if `G : Y →L[ℝ] Y` is a nonzero orthogonal
projection commuting with `T := A.comp A.adjoint` and localizing `⟪G v, T (G v)⟫_ℝ` to
`[lam / 2, 3 * lam / 2]`, then there exists `yDelta : Y` with `‖yDelta - y‖ = lam` such that
for every `alpha > 0`,
`lam ^ 3 / (2 * (alpha + 3 * lam / 2) ^ 2) ≤
  ‖linearizedMinimizer A xStar xDag y yDelta alpha - xDag‖ ^ 2`. -/
theorem linearized_resolvent_lower_bound_of_band (A : X →L[ℝ] Y) (xStar xDag : X) (y : Y)
    {lam : ℝ} (hlam : 0 < lam) {G : Y →L[ℝ] Y}
    (hGne : G ≠ 0) (hGproj : IsStarProjection G)
    (hGcomm : G.comp (A.comp A.adjoint) = (A.comp A.adjoint).comp G)
    (hGband : ∀ v : Y, (lam / 2) * ‖G v‖ ^ 2 ≤ ⟪G v, A (A.adjoint (G v))⟫_ℝ ∧
      ⟪G v, A (A.adjoint (G v))⟫_ℝ ≤ (3 * lam / 2) * ‖G v‖ ^ 2) :
    ∃ yDelta : Y, ‖yDelta - y‖ = lam ∧
      ∀ {alpha : ℝ}, 0 < alpha →
        lam ^ 3 / (2 * (alpha + 3 * lam / 2) ^ 2) ≤
          ‖linearizedMinimizer A xStar xDag y yDelta alpha - xDag‖ ^ 2 := by
  have hGidem : ∀ v : Y, G (G v) = G v := fun v ↦
    congrArg (fun B : Y →L[ℝ] Y ↦ B v) hGproj.isIdempotentElem.eq
  have hGsym : (G : Y →ₗ[ℝ] Y).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hGproj.isSelfAdjoint
  -- Choose `z` with `‖G z‖ = 1`, aligned with `A (xDag - xStar)` when `G (A (xDag - xStar)) ≠ 0`.
  have hex_unit : ∃ z0 : Y, ‖G z0‖ = 1 := by
    have hex : ∃ w0 : Y, G w0 ≠ 0 := by
      by_contra! hall
      exact hGne (ContinuousLinearMap.ext hall)
    rcases hex with ⟨w0, hw0⟩
    refine ⟨‖G w0‖⁻¹ • w0, ?_⟩
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  classical
  let wStar : Y := A (xDag - xStar)
  let z : Y := if G wStar ≠ 0 then ‖G wStar‖⁻¹ • wStar else Classical.choose hex_unit
  have hGz_norm : ‖G z‖ = 1 := by
    dsimp only [z]
    split_ifs with h0
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · exact Classical.choose_spec hex_unit
  let yDelta : Y := y - lam • G z
  refine ⟨yDelta, ?_, ?_⟩
  · have hdiff : yDelta - y = -(lam • G z) := by
      dsimp only [yDelta]
      abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, hGz_norm, mul_one]
  · intro alpha halpha
    set T : Y →L[ℝ] Y := A.comp A.adjoint
    set xHat := linearizedMinimizer A xStar xDag y yDelta alpha
    set xHat0 := unperturbedLinearized A xStar xDag alpha
    -- `G` commutes with `tikhonovNormalInv A.adjoint alpha`.
    have hGcomm_inv :
        ∀ v : Y, G (tikhonovNormalInv A.adjoint alpha v) =
          tikhonovNormalInv A.adjoint alpha (G v) := by
      intro v
      have h1 :
          tikhonovNormalOp A.adjoint alpha (G (tikhonovNormalInv A.adjoint alpha v)) =
            G (tikhonovNormalOp A.adjoint alpha (tikhonovNormalInv A.adjoint alpha v)) := by
        have hcomp := congrArg (fun B : Y →L[ℝ] Y ↦ B (tikhonovNormalInv A.adjoint alpha v)) hGcomm
        simp only [T, ContinuousLinearMap.comp_apply] at hcomp
        simp only [tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint, map_add, map_smul]
        rw [hcomp]
      rw [tikhonovNormalOp_tikhonovNormalInv A.adjoint halpha] at h1
      calc G (tikhonovNormalInv A.adjoint alpha v)
          = tikhonovNormalInv A.adjoint alpha
              (tikhonovNormalOp A.adjoint alpha (G (tikhonovNormalInv A.adjoint alpha v))) :=
            (tikhonovNormalInv_tikhonovNormalOp A.adjoint halpha _).symm
        _ = tikhonovNormalInv A.adjoint alpha (G v) := by rw [h1]
    set u : Y := tikhonovNormalInv A.adjoint alpha (G z)
    have hGu : G u = u := by
      dsimp only [u]
      rw [hGcomm_inv, hGidem]
    -- Compute `xHat - xHat0 = -lam • A.adjoint u`.
    have hdiff_hat : xHat - xHat0 = -(lam • A.adjoint u) := by
      have h1 := linearizedMinimizer_sub_unperturbedLinearized A xStar xDag y yDelta alpha
      have hy_eq : yDelta - y = -(lam • G z) := by
        dsimp only [yDelta]
        abel
      have hinter := congrArg (fun B : Y →L[ℝ] X ↦ B (G z))
        (tikhonovNormalInv_comp_adjoint_eq A halpha)
      simp only [ContinuousLinearMap.comp_apply] at hinter
      change xHat - xHat0 = tikhonovNormalInv A alpha (A.adjoint (yDelta - y)) at h1
      rw [hy_eq, map_neg, map_smul, map_neg, map_smul, hinter] at h1
      exact h1
    -- Nonnegativity of the cross term `⟪xHat0 - xDag, xHat - xHat0⟫_ℝ`.
    have hcross : 0 ≤ ⟪xHat0 - xDag, xHat - xHat0⟫_ℝ := by
      have hx0 : xHat0 - xDag = alpha • tikhonovNormalInv A alpha (xStar - xDag) :=
        unperturbedLinearized_sub A xStar xDag alpha
      rw [hx0, hdiff_hat, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        ContinuousLinearMap.adjoint_inner_right]
      have hA_inter :
          A (tikhonovNormalInv A alpha (xStar - xDag)) =
            tikhonovNormalInv A.adjoint alpha (A (xStar - xDag)) := by
        have h1 :
            tikhonovNormalOp A.adjoint alpha (A (tikhonovNormalInv A alpha (xStar - xDag))) =
              A (tikhonovNormalOp A alpha (tikhonovNormalInv A alpha (xStar - xDag))) := by
          simp [tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint, map_add, map_smul]
        rw [tikhonovNormalOp_tikhonovNormalInv A halpha] at h1
        calc A (tikhonovNormalInv A alpha (xStar - xDag))
            = tikhonovNormalInv A.adjoint alpha
                (tikhonovNormalOp A.adjoint alpha
                  (A (tikhonovNormalInv A alpha (xStar - xDag)))) :=
              (tikhonovNormalInv_tikhonovNormalOp A.adjoint halpha _).symm
          _ = tikhonovNormalInv A.adjoint alpha (A (xStar - xDag)) := by rw [h1]
      have hsign : A (xStar - xDag) = -wStar := by
        dsimp only [wStar]
        rw [← map_neg, neg_sub]
      rw [hA_inter, hsign, map_neg, inner_neg_left]
      simp only [mul_neg, neg_neg]
      have hGsym' : ∀ a b : Y, ⟪G a, b⟫_ℝ = ⟪a, G b⟫_ℝ := hGsym
      rw [← hGu, ← hGsym' _ u, hGcomm_inv]
      by_cases h0 : G wStar = 0
      · simp [h0]
      · have hGz_eq : G z = ‖G wStar‖⁻¹ • G wStar := by
          dsimp only [z]
          rw [ite_eq_left h0, map_smul]
        have hGw_eq : G wStar = ‖G wStar‖ • G z := by
          rw [hGz_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
        rw [hGw_eq, map_smul]
        change 0 ≤ alpha * (lam * ⟪‖G wStar‖ • u, u⟫_ℝ)
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity
    -- Lower bound `‖xHat - xHat0‖ ^ 2`.
    have hnorm_diff :
        lam ^ 3 / (2 * (alpha + 3 * lam / 2) ^ 2) ≤ ‖xHat - xHat0‖ ^ 2 := by
      have hadj_sq : ‖A.adjoint u‖ ^ 2 = ⟪G u, A (A.adjoint (G u))⟫_ℝ := by
        calc ‖A.adjoint u‖ ^ 2
            = ⟪A.adjoint u, A.adjoint u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪u, A (A.adjoint u)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A (A.adjoint u) u
          _ = ⟪G u, A (A.adjoint (G u))⟫_ℝ := by rw [hGu]
      have hband_u := hGband u
      rw [hGu] at hband_u
      have hu_norm : 1 ≤ (alpha + 3 * lam / 2) * ‖u‖ := by
        have htop : tikhonovNormalOp A.adjoint alpha u = G z :=
          tikhonovNormalOp_tikhonovNormalInv A.adjoint halpha (G z)
        have hTu_mem : G (T u) = T u := by
          have hcomp := congrArg (fun B : Y →L[ℝ] Y ↦ B u) hGcomm
          simp only [ContinuousLinearMap.comp_apply, hGu] at hcomp
          exact hcomp
        have hTu_band := hGband (T u)
        rw [hTu_mem] at hTu_band
        have hTsym : (T : Y →ₗ[ℝ] Y).IsSymmetric := by
          intro a b
          simp only [ContinuousLinearMap.coe_coe, T, ContinuousLinearMap.comp_apply]
          rw [← ContinuousLinearMap.adjoint_inner_right A (A.adjoint a) b,
            ContinuousLinearMap.adjoint_inner_left A (A.adjoint b) a]
        have hTu_norm : ‖T u‖ ≤ (3 * lam / 2) * ‖u‖ := by
          set c : ℝ := 3 * lam / 2
          have hc : 0 < c := by positivity
          have hq : 0 ≤ ⟪u - c⁻¹ • T u, T (u - c⁻¹ • T u)⟫_ℝ := by
            have hG_sub : G (u - c⁻¹ • T u) = u - c⁻¹ • T u := by
              rw [map_sub, map_smul, hGu, hTu_mem]
            have h0 : 0 ≤ (lam / 2) * ‖G (u - c⁻¹ • T u)‖ ^ 2 := by positivity
            have h1 := h0.trans (hGband (u - c⁻¹ • T u)).1
            rw [hG_sub] at h1
            exact h1
          have hexp :
              ⟪u - c⁻¹ • T u, T (u - c⁻¹ • T u)⟫_ℝ =
                ⟪u, T u⟫_ℝ - 2 * c⁻¹ * ‖T u‖ ^ 2 + (c⁻¹) ^ 2 * ⟪T u, T (T u)⟫_ℝ := by
            rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
              real_inner_smul_right]
            have hsym_u : ⟪T u, T u⟫_ℝ = ⟪u, T (T u)⟫_ℝ := hTsym u (T u)
            rw [← hsym_u, real_inner_self_eq_norm_sq]
            ring
          have hbound_q :
              ⟪u, T u⟫_ℝ - 2 * c⁻¹ * ‖T u‖ ^ 2 + (c⁻¹) ^ 2 * ⟪T u, T (T u)⟫_ℝ ≤
                c * ‖u‖ ^ 2 - c⁻¹ * ‖T u‖ ^ 2 := by
            have h1 : ⟪u, T u⟫_ℝ ≤ c * ‖u‖ ^ 2 := hband_u.2
            have h2 : (c⁻¹) ^ 2 * ⟪T u, T (T u)⟫_ℝ ≤ c⁻¹ * ‖T u‖ ^ 2 := by
              calc (c⁻¹) ^ 2 * ⟪T u, T (T u)⟫_ℝ
                  ≤ (c⁻¹) ^ 2 * (c * ‖T u‖ ^ 2) := by
                    gcongr
                    exact hTu_band.2
                _ = c⁻¹ * ‖T u‖ ^ 2 := by
                    field_simp [hc.ne']
            linarith
          have hsq_le : ‖T u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
            have h3 : c⁻¹ * ‖T u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by linarith
            have h4 := mul_le_mul_of_nonneg_left h3 hc.le
            have hlhs : c * (c⁻¹ * ‖T u‖ ^ 2) = ‖T u‖ ^ 2 := by field_simp [hc.ne']
            have hrhs : c * (c * ‖u‖ ^ 2) = (c * ‖u‖) ^ 2 := by ring
            linarith
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq_le
        calc 1 = ‖G z‖ := hGz_norm.symm
          _ = ‖alpha • u + T u‖ := by
              rw [← htop, tikhonovNormalOp_apply, ContinuousLinearMap.adjoint_adjoint]
              rfl
          _ ≤ ‖alpha • u‖ + ‖T u‖ := norm_add_le _ _
          _ = alpha * ‖u‖ + ‖T u‖ := by rw [norm_smul, Real.norm_of_nonneg halpha.le]
          _ ≤ alpha * ‖u‖ + (3 * lam / 2) * ‖u‖ := by linarith
          _ = (alpha + 3 * lam / 2) * ‖u‖ := by ring
      have h1 :
          lam / 2 ≤ (lam / 2) * ((alpha + 3 * lam / 2) * ‖u‖) ^ 2 := by
        have hsq1 : (1 : ℝ) ≤ ((alpha + 3 * lam / 2) * ‖u‖) ^ 2 := by
          simpa using (sq_le_sq₀ zero_le_one (by positivity)).2 hu_norm
        simpa using mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ lam / 2)
      rw [hdiff_hat, norm_neg, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, hadj_sq]
      have hadenom_pos : 0 < alpha + 3 * lam / 2 := by positivity
      calc lam ^ 3 / (2 * (alpha + 3 * lam / 2) ^ 2)
          = lam ^ 2 * (lam / 2) / (alpha + 3 * lam / 2) ^ 2 := by
            field_simp [hadenom_pos.ne']
        _ ≤ lam ^ 2 * ((lam / 2) * ((alpha + 3 * lam / 2) * ‖u‖) ^ 2) /
              (alpha + 3 * lam / 2) ^ 2 := by
            gcongr
        _ = lam ^ 2 * ((lam / 2) * ‖u‖ ^ 2) := by
            field_simp [hadenom_pos.ne']
        _ ≤ lam ^ 2 * ⟪u, A (A.adjoint u)⟫_ℝ := by
            gcongr
            exact hband_u.1
        _ = lam ^ 2 * ⟪G u, A (A.adjoint (G u))⟫_ℝ := by
            rw [hGu]
    -- Combine via Pythagorean / inner-product identity `‖xHat - xDag‖² = ‖xHat0 - xDag‖² +
    -- ‖xHat - xHat0‖² + 2 ⟪xHat0 - xDag, xHat - xHat0⟫`.
    have hpyth :
        ‖xHat - xDag‖ ^ 2 =
          ‖xHat0 - xDag‖ ^ 2 + ‖xHat - xHat0‖ ^ 2 + 2 * ⟪xHat0 - xDag, xHat - xHat0⟫_ℝ := by
      have : xHat - xDag = (xHat0 - xDag) + (xHat - xHat0) := by abel
      rw [this, norm_add_sq_real]
      ring
    linarith [sq_nonneg ‖xHat0 - xDag‖]

/-- Divergence `alpha (lam k) (ySeq k) / lam k → ∞` as `k → ∞` when the linearized Tikhonov
approximations satisfy a uniform `o(delta^(1/2))` convergence rate and `lam k > 0` lies in
`spectrum ℝ (A.comp A.adjoint)` with `lam k → 0`. -/
theorem tendsto_alpha_div_delta_atTop_of_linearized_rate (A : X →L[ℝ] Y) (xStar xDag : X)
    (y : Y) (alpha : ℝ → Y → ℝ) {lam : ℕ → ℝ}
    (hlam_pos : ∀ k : ℕ, 0 < lam k)
    (hlam_mem : ∀ k : ℕ, lam k ∈ spectrum ℝ (A.comp A.adjoint))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (halpha_pos : ∀ k : ℕ, ∀ yDelta : Y, ‖yDelta - y‖ ≤ lam k → 0 < alpha (lam k) yDelta)
    (hrate :
      HasUniformRateLittleOSqrt
        (fun a yd ↦ linearizedMinimizer A xStar xDag y yd a) alpha y xDag) :
    ∃ ySeq : ℕ → Y,
      (∀ k : ℕ, ‖ySeq k - y‖ ≤ lam k) ∧
      Tendsto (fun k : ℕ ↦ alpha (lam k) (ySeq k) / lam k) atTop atTop := by
  have hTsa : IsSelfAdjoint (A.comp A.adjoint) :=
    (ContinuousLinearMap.isPositive_self_comp_adjoint A).isSelfAdjoint
  have hband_each :
      ∀ k : ℕ, ∃ yDelta : Y, ‖yDelta - y‖ ≤ lam k ∧
        ∀ {a : ℝ}, 0 < a →
          lam k ^ 3 / (2 * (a + 3 * lam k / 2) ^ 2) ≤
            ‖linearizedMinimizer A xStar xDag y yDelta a - xDag‖ ^ 2 := by
    intro k
    rcases exists_spectralBandProjection hTsa (hlam_pos k) (hlam_mem k) with
      ⟨G, hGne, hGproj, hGcomm, hGband⟩
    rcases linearized_resolvent_lower_bound_of_band A xStar xDag y (hlam_pos k)
      hGne hGproj hGcomm hGband with ⟨yDelta, hy_eq, hlb⟩
    exact ⟨yDelta, hy_eq.le, fun ha ↦ hlb ha⟩
  choose ySeq hySeq_norm hySeq_lb using hband_each
  refine ⟨ySeq, hySeq_norm, ?_⟩
  rw [tendsto_atTop]
  intro M
  set ε : ℝ := 1 / (Real.sqrt 2 * (max M 0 + 2))
  have hε : 0 < ε := by positivity
  have hsmall := (hasUniformRateLittleOSqrt_iff _ _ _ _).1 hrate ε hε
  rw [eventually_nhdsWithin_iff] at hsmall
  have hev : ∀ᶠ k : ℕ in atTop,
      ∀ yDelta : Y, ‖yDelta - y‖ ≤ lam k →
        ‖linearizedMinimizer A xStar xDag y yDelta (alpha (lam k) yDelta) - xDag‖ ≤
          ε * Real.sqrt (lam k) := by
    filter_upwards [hlam_lim.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1)),
      hlam_lim.eventually hsmall] with k _ hk
    exact hk (hlam_pos k)
  filter_upwards [hev] with k hk
  have hupper := hk (ySeq k) (hySeq_norm k)
  have ha_pos := halpha_pos k (ySeq k) (hySeq_norm k)
  have hlower := hySeq_lb k ha_pos
  have hsq :
      lam k ^ 3 / (2 * (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2) ≤
        ε ^ 2 * lam k := by
    calc lam k ^ 3 / (2 * (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2)
        ≤ ‖linearizedMinimizer A xStar xDag y (ySeq k) (alpha (lam k) (ySeq k)) - xDag‖ ^ 2 :=
          hlower
      _ ≤ (ε * Real.sqrt (lam k)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hupper
      _ = ε ^ 2 * lam k := by
          rw [mul_pow, Real.sq_sqrt (hlam_pos k).le]
  have hratio_sq :
      (max M 0 + 2) ^ 2 ≤ (alpha (lam k) (ySeq k) / lam k + 3 / 2) ^ 2 := by
    have hlpos := hlam_pos k
    have hd1 : 0 < 2 * (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 := by positivity
    rw [div_le_iff₀ hd1] at hsq
    have hε_sq : ε ^ 2 = 1 / (2 * (max M 0 + 2) ^ 2) := by
      dsimp only [ε]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hε_sq] at hsq
    have hmul :
        (max M 0 + 2) ^ 2 * lam k ^ 3 ≤ (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 * lam k := by
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (max M 0 + 2))
      have hne : max M 0 + 2 ≠ 0 := by positivity
      have hrhs :
          (max M 0 + 2) ^ 2 *
            (1 / (2 * (max M 0 + 2) ^ 2) * lam k *
              (2 * (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2)) =
          (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 * lam k := by
        field_simp [hne]
      linarith
    have hdiv :
        (max M 0 + 2) ^ 2 ≤ (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 / lam k ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlpos)]
      have h1 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 hlpos.le)
      have hlhs : (max M 0 + 2) ^ 2 * lam k ^ 3 * (lam k)⁻¹ = (max M 0 + 2) ^ 2 * lam k ^ 2 := by
        field_simp [hlpos.ne']
      have hrhs :
          (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 * lam k * (lam k)⁻¹ =
            (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 := by
        field_simp [hlpos.ne']
      linarith
    have hrew :
        (alpha (lam k) (ySeq k) + 3 * lam k / 2) ^ 2 / lam k ^ 2 =
          (alpha (lam k) (ySeq k) / lam k + 3 / 2) ^ 2 := by
      field_simp [hlpos.ne']
    linarith
  have hlin : max M 0 + 2 ≤ alpha (lam k) (ySeq k) / lam k + 3 / 2 := by
    have hlpos := hlam_pos k
    have hrhs_pos : 0 ≤ alpha (lam k) (ySeq k) / lam k + 3 / 2 := by positivity
    have hlhs_pos : 0 ≤ max M 0 + 2 := by positivity
    nlinarith
  linarith [le_max_left M 0]

end LinearizedLowerBound

section CompactInfiniteRankSpectrum

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- If `A : X →L[ℝ] Y` is a compact linear operator with infinite-dimensional range, then
`spectrum ℝ (A.comp A.adjoint)` contains a sequence of strictly positive numbers converging
to `0`. -/
theorem exists_pos_mem_spectrum_tendsto_zero_of_isCompactOperator {A : X →L[ℝ] Y}
    (hA : IsCompactOperator A)
    (hinf : ¬ FiniteDimensional ℝ (LinearMap.range (A : X →ₗ[ℝ] Y))) :
    ∃ lam : ℕ → ℝ,
      (∀ k : ℕ, 0 < lam k) ∧
      (∀ k : ℕ, lam k ∈ spectrum ℝ (A.comp A.adjoint)) ∧
      Tendsto lam atTop (𝓝 0) := by
  set T : Y →L[ℝ] Y := A.comp A.adjoint
  have hTsa : IsSelfAdjoint T := (ContinuousLinearMap.isPositive_self_comp_adjoint A).isSelfAdjoint
  have hTpos : ∀ y : Y, 0 ≤ ⟪T y, y⟫_ℝ := fun y ↦
    (ContinuousLinearMap.isPositive_self_comp_adjoint A).inner_nonneg_left y
  have hTc_sa : IsSelfAdjoint T.complexifyL2 :=
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.2 hTsa
  have hTc_norm : IsStarNormal T.complexifyL2 := hTc_sa.isStarNormal
  have hT_comp : IsCompactOperator T := hA.comp_clm A.adjoint
  have hTc_comp : IsCompactOperator T.complexifyL2 := by
    let e := (WithLp.complexificationEquivProd Y).toContinuousLinearEquiv
    have hprod :
        IsCompactOperator (fun p : WithLp 2 (Y × Y) ↦
          WithLp.toLp 2 (T p.ofLp.1, T p.ofLp.2)) := by
      have h1 : IsCompactOperator (fun p : WithLp 2 (Y × Y) ↦ T p.ofLp.1) :=
        hT_comp.comp_clm ((ContinuousLinearMap.fst ℝ Y Y).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).toContinuousLinearMap)
      have h2 : IsCompactOperator (fun p : WithLp 2 (Y × Y) ↦ T p.ofLp.2) :=
        hT_comp.comp_clm ((ContinuousLinearMap.snd ℝ Y Y).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).toContinuousLinearMap)
      rcases h1 with ⟨K1, hK1, hU1⟩
      rcases h2 with ⟨K2, hK2, hU2⟩
      let equivP := (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).toHomeomorph
      refine ⟨equivP ⁻¹' (K1 ×ˢ K2), equivP.isCompact_preimage.2 (hK1.prod hK2), ?_⟩
      filter_upwards [hU1, hU2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    have hconj :
        (T.complexifyL2 : WithLp 2 (TauCeti.Complexification Y) →
          WithLp 2 (TauCeti.Complexification Y)) =
          e.symm ∘ (fun p : WithLp 2 (Y × Y) ↦ WithLp.toLp 2 (T p.ofLp.1, T p.ofLp.2)) ∘ e := by
      ext z
      apply WithLp.ofLp_injective 2
      ext <;> simp [e]
    rw [hconj]
    let eSymmCLM : WithLp 2 (Y × Y) →L[ℝ] WithLp 2 (TauCeti.Complexification Y) :=
      (WithLp.complexificationEquivProd Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (hprod.comp_clm e.toContinuousLinearMap).clm_comp eSymmCLM
  -- Show `LinearMap.range T` is infinite-dimensional over `ℝ`.
  have hT_inf : ¬ FiniteDimensional ℝ (LinearMap.range (T : Y →ₗ[ℝ] Y)) := by
    intro hfinT
    have hsub :
        LinearMap.range (A : X →ₗ[ℝ] Y) ≤ LinearMap.range (T : Y →ₗ[ℝ] Y) := by
      have hclosed : IsClosed (LinearMap.range (T : Y →ₗ[ℝ] Y) : Set Y) :=
        (LinearMap.range (T : Y →ₗ[ℝ] Y)).isClosed_of_finiteDimensional
      have horth_eq :
          (LinearMap.range (T : Y →ₗ[ℝ] Y))ᗮᗮ = LinearMap.range (T : Y →ₗ[ℝ] Y) := by
        rw [Submodule.orthogonal_orthogonal_eq_closure]
        exact hclosed.submodule_topologicalClosure_eq
      rw [← horth_eq]
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_orthogonal] at hy
      have hTy0 : ⟪T y, y⟫_ℝ = 0 := hy (T y) ⟨y, rfl⟩
      have hadj0 : A.adjoint y = 0 := by
        have hinner0 : ⟪A.adjoint y, A.adjoint y⟫_ℝ = 0 := by
          calc ⟪A.adjoint y, A.adjoint y⟫_ℝ
              = ⟪y, A (A.adjoint y)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A (A.adjoint y) y
            _ = ⟪T y, y⟫_ℝ := by simp [T, real_inner_comm]
            _ = 0 := hTy0
        exact inner_self_eq_zero.1 hinner0
      calc ⟪y, A x⟫_ℝ = ⟪A.adjoint y, x⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left A x y).symm
        _ = ⟪0, x⟫_ℝ := by rw [hadj0]
        _ = 0 := inner_zero_left x
    exact hinf (Submodule.finiteDimensional_of_le hsub)
  -- Deduce `LinearMap.range T.complexifyL2` is infinite-dimensional over `ℂ`.
  have hTc_inf :
      ¬ FiniteDimensional ℂ (LinearMap.range (T.complexifyL2 :
        WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
          WithLp 2 (TauCeti.Complexification Y))) := by
    intro hfinTc
    have hfinTcR :
        FiniteDimensional ℝ (LinearMap.range (T.complexifyL2 :
          WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
            WithLp 2 (TauCeti.Complexification Y))) :=
      FiniteDimensional.trans ℝ ℂ _
    let embR : LinearMap.range (T : Y →ₗ[ℝ] Y) →ₗ[ℝ]
        LinearMap.range (T.complexifyL2 :
          WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
            WithLp 2 (TauCeti.Complexification Y)) :=
      { toFun := fun v ↦
          ⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal v.1), by
            rcases v.2 with ⟨y, hy⟩
            rw [← hy]
            exact ⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal y),
              ContinuousLinearMap.complexifyL2_toLp_ofReal T y⟩⟩
        map_add' := fun u v ↦ by
          ext1; apply WithLp.ofLp_injective 2; ext <;> simp
        map_smul' := fun r u ↦ by
          ext1; apply WithLp.ofLp_injective 2; ext <;> simp }
    have hinj : Function.Injective embR := by
      intro u v huv
      ext1
      have h1 := congrArg (fun w ↦ w.1.ofLp.re) huv
      simpa [embR] using h1
    exact hT_inf (FiniteDimensional.of_injective embR hinj)
  -- Show there are infinitely many nonzero eigenvalues of `T.complexifyL2`.
  let TcEnd : Module.End ℂ (WithLp 2 (TauCeti.Complexification Y)) := T.complexifyL2.toLinearMap
  have hinf_eig :
      Set.Infinite {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue TcEnd μ} := by
    intro hfin_eig
    let supEig : Submodule ℂ (WithLp 2 (TauCeti.Complexification Y)) :=
      ⨆ (μ : ℂ) (_ : μ ≠ 0), Module.End.eigenspace TcEnd μ
    have hfin_sup : FiniteDimensional ℂ supEig := by
      have heq :
          supEig = ⨆ μ ∈ hfin_eig.toFinset, Module.End.eigenspace TcEnd μ := by
        apply le_antisymm
        · refine iSup₂_le fun (μ : ℂ) (hμ : μ ≠ 0) ↦ ?_
          by_cases he : Module.End.HasEigenvalue TcEnd μ
          · have hmemF : μ ∈ hfin_eig.toFinset := hfin_eig.mem_toFinset.2 ⟨hμ, he⟩
            exact le_iSup₂_of_le μ hmemF le_rfl
          · have hbot : Module.End.eigenspace TcEnd μ = ⊥ := by
              by_contra hne
              exact he ((Module.End.hasEigenvalue_iff).2 hne)
            rw [hbot]
            exact bot_le
        · refine iSup₂_le fun μ hμ ↦ ?_
          exact le_iSup₂_of_le μ (hfin_eig.mem_toFinset.1 hμ).1 le_rfl
      rw [heq]
      have hfin_biSup :
          ∀ s : Finset ℂ,
            (∀ μ ∈ s, FiniteDimensional ℂ (Module.End.eigenspace TcEnd μ)) →
            FiniteDimensional ℂ
              (⨆ μ ∈ s, Module.End.eigenspace TcEnd μ :
                Submodule ℂ (WithLp 2 (TauCeti.Complexification Y))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          have hbot :
              (⨆ μ ∈ (∅ : Finset ℂ), Module.End.eigenspace TcEnd μ :
                Submodule ℂ (WithLp 2 (TauCeti.Complexification Y))) = ⊥ := by
            simp only [Finset.notMem_empty, iSup_of_empty, iSup_bot]
          rw [hbot]
          infer_instance
        | @insert a s ha ih =>
          intro hs
          have hins :
              (⨆ μ ∈ insert a s, Module.End.eigenspace TcEnd μ :
                Submodule ℂ (WithLp 2 (TauCeti.Complexification Y))) =
                Module.End.eigenspace TcEnd a ⊔
                  (⨆ μ ∈ s, Module.End.eigenspace TcEnd μ :
                    Submodule ℂ (WithLp 2 (TauCeti.Complexification Y))) := by
            apply le_antisymm
            · refine iSup₂_le fun μ hμ ↦ ?_
              rcases Finset.mem_insert.1 hμ with rfl | hmem
              · exact le_sup_left
              · exact le_sup_of_le_right (le_iSup₂_of_le μ hmem le_rfl)
            · refine sup_le (le_iSup₂_of_le a (Finset.mem_insert_self a s) le_rfl) ?_
              refine iSup₂_le fun μ hμ ↦ ?_
              exact le_iSup₂_of_le μ (Finset.mem_insert_of_mem hμ) le_rfl
          rw [hins]
          have ha_fd : FiniteDimensional ℂ (Module.End.eigenspace TcEnd a) :=
            hs a (Finset.mem_insert_self a s)
          have hs_fd :
              FiniteDimensional ℂ
                (⨆ μ ∈ s, Module.End.eigenspace TcEnd μ :
                  Submodule ℂ (WithLp 2 (TauCeti.Complexification Y))) :=
            ih fun μ hμ ↦ hs μ (Finset.mem_insert_of_mem hμ)
          exact Submodule.finiteDimensional_sup _ _
      refine hfin_biSup hfin_eig.toFinset fun μ hμ ↦ ?_
      exact IsCompactOperator.finiteDimensional_eigenspace hTc_comp (hfin_eig.mem_toFinset.1 hμ).1
    have hclosed_sup : IsClosed (supEig : Set (WithLp 2 (TauCeti.Complexification Y))) :=
      Submodule.isClosed_of_finiteDimensional supEig
    have horth_eq :
        (supEig : Set (WithLp 2 (TauCeti.Complexification Y))) =
          ((LinearMap.ker (T.complexifyL2 :
            WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
              WithLp 2 (TauCeti.Complexification Y)))ᗮ :
            Set (WithLp 2 (TauCeti.Complexification Y))) := by
      rw [← hclosed_sup.submodule_topologicalClosure_eq]
      exact congrArg SetLike.coe
        (hTc_norm.topologicalClosure_iSup_eigenspaces_ne_zero hTc_comp)
    have horth_sub :
        supEig =
          (LinearMap.ker (T.complexifyL2 :
            WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
              WithLp 2 (TauCeti.Complexification Y)))ᗮ :=
      SetLike.coe_injective horth_eq
    have hfin_orth :
        FiniteDimensional ℂ
          (LinearMap.ker (T.complexifyL2 :
            WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
              WithLp 2 (TauCeti.Complexification Y)))ᗮ := by
      rw [← horth_sub]
      exact hfin_sup
    have hrange_le :
        LinearMap.range (T.complexifyL2 :
          WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
            WithLp 2 (TauCeti.Complexification Y)) ≤
          (LinearMap.ker (T.complexifyL2 :
            WithLp 2 (TauCeti.Complexification Y) →ₗ[ℂ]
              WithLp 2 (TauCeti.Complexification Y)))ᗮ := by
      rintro _ ⟨z, rfl⟩
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
      have hsymTc := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hTc_sa
      calc ⟪w, T.complexifyL2 z⟫_ℂ
          = ⟪T.complexifyL2 w, z⟫_ℂ := (hsymTc w z).symm
        _ = ⟪0, z⟫_ℂ := by rw [hw]
        _ = 0 := inner_zero_left z
    exact hTc_inf (Submodule.finiteDimensional_of_le hrange_le)
  -- For every `r > 0`, only finitely many eigenvalues have norm `≥ r`.
  have hfin_ge :
      ∀ r : ℝ, 0 < r →
        Set.Finite {μ : ℂ | μ ≠ 0 ∧ r ≤ ‖μ‖ ∧ Module.End.HasEigenvalue TcEnd μ} := by
    intro r hr
    by_contra hinf_r
    have hinf_set : Set.Infinite {μ : ℂ | μ ≠ 0 ∧ r ≤ ‖μ‖ ∧ Module.End.HasEigenvalue TcEnd μ} :=
      hinf_r
    have hinj_seq := hinf_set.natEmbedding
    let μ : ℕ → ℂ := fun n ↦ (hinj_seq n).1
    have hμ_props (n : ℕ) :
        μ n ≠ 0 ∧ r ≤ ‖μ n‖ ∧ Module.End.HasEigenvalue TcEnd (μ n) :=
      (hinj_seq n).2
    have hex_unit_eig (n : ℕ) :
        ∃ v : WithLp 2 (TauCeti.Complexification Y),
          ‖v‖ = 1 ∧ T.complexifyL2 v = μ n • v := by
      rcases (Module.End.hasEigenvalue_iff.1 (hμ_props n).2.2) with hne
      rw [ne_eq, Submodule.eq_bot_iff] at hne
      push Not at hne
      rcases hne with ⟨w, hw_mem, hw0⟩
      refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      · have hlin : T.complexifyL2 (‖w‖⁻¹ • w) = ‖w‖⁻¹ • TcEnd w :=
          T.complexifyL2.map_smul_of_tower (‖w‖⁻¹) w
        rw [hlin, Module.End.mem_eigenspace_iff.1 hw_mem, smul_comm]
    choose v hv_norm hv_eig using hex_unit_eig
    obtain ⟨K, hK_comp, hK_sub⟩ := hTc_comp.image_closedBall_subset_compact 1
    obtain ⟨y₀, _, ψ, hψ_mono, hψ_lim⟩ :=
      hK_comp.tendsto_subseq fun n ↦ hK_sub ⟨v n, by simp [hv_norm n], rfl⟩
    have hcauchy := hψ_lim.cauchySeq
    rw [Metric.cauchySeq_iff'] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy r hr
    have hlt : ‖T.complexifyL2 (v (ψ (N + 1))) - T.complexifyL2 (v (ψ N))‖ < r := by
      simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
    have hne_idx : ψ (N + 1) ≠ ψ N := hψ_mono.injective.ne (Nat.succ_ne_self N)
    have hne_eig : μ (ψ (N + 1)) ≠ μ (ψ N) := fun h ↦ hne_idx (hinj_seq.injective (Subtype.ext h))
    have hortho : ⟪v (ψ (N + 1)), v (ψ N)⟫_ℂ = 0 := by
      have horth_fam := hTc_norm.orthogonalFamily_eigenspaces
      have hv1 : v (ψ (N + 1)) ∈ Module.End.eigenspace (T.complexifyL2 : Module.End ℂ _)
          (μ (ψ (N + 1))) :=
        Module.End.mem_eigenspace_iff.2 (hv_eig _)
      have hv2 : v (ψ N) ∈ Module.End.eigenspace (T.complexifyL2 : Module.End ℂ _) (μ (ψ N)) :=
        Module.End.mem_eigenspace_iff.2 (hv_eig _)
      exact inner_eq_zero_symm.1 (horth_fam.isOrtho hne_eig hv1 (v (ψ N)) hv2)
    have hge_sq : r ^ 2 ≤ ‖T.complexifyL2 (v (ψ (N + 1))) - T.complexifyL2 (v (ψ N))‖ ^ 2 := by
      rw [hv_eig, hv_eig, norm_sub_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hortho]
      simp only [mul_zero, map_zero, sub_zero, norm_smul, hv_norm, mul_one]
      have h1 := sq_le_sq₀ hr.le (norm_nonneg _) |>.2 (hμ_props (ψ (N + 1))).2.1
      nlinarith [sq_nonneg ‖μ (ψ N)‖]
    have hlt_sq : ‖T.complexifyL2 (v (ψ (N + 1))) - T.complexifyL2 (v (ψ N))‖ ^ 2 < r ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hlt
    linarith
  -- Construct `lam k` by picking a nonzero eigenvalue in `(0, 1 / (k + 1))` for each `k : ℕ`.
  have hex_k :
      ∀ k : ℕ, ∃ l : ℝ, 0 < l ∧ l ∈ spectrum ℝ T ∧ l < 1 / ((k : ℝ) + 1) := by
    intro k
    set r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    have hnonempty :
        ({μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue TcEnd μ} \
          {μ : ℂ | μ ≠ 0 ∧ r ≤ ‖μ‖ ∧ Module.End.HasEigenvalue TcEnd μ}).Nonempty :=
      (hinf_eig.sdiff (hfin_ge r hr)).nonempty
    rcases hnonempty with ⟨μ₀, ⟨hμ₀_ne, hμ₀_eig⟩, hμ₀_not_ge⟩
    have hμ₀_lt : ‖μ₀‖ < r := by
      by_contra hge
      push Not at hge
      exact hμ₀_not_ge ⟨hμ₀_ne, hge, hμ₀_eig⟩
    have hμ₀_memC : μ₀ ∈ spectrum ℂ T.complexifyL2 :=
      (hTc_comp.hasEigenvalue_iff_mem_spectrum hμ₀_ne).1 hμ₀_eig
    have hμ₀_im : μ₀.im = 0 := hTc_sa.im_eq_zero_of_mem_spectrum hμ₀_memC
    have hμ₀_eq : (μ₀.re : ℂ) = μ₀ := Complex.ext rfl hμ₀_im.symm
    have hμ₀_memR : μ₀.re ∈ spectrum ℝ T := by
      rw [← ContinuousLinearMap.spectrum_complexifyL2 hTsa, ← spectrum.algebraMap_mem_iff ℂ]
      simpa [hμ₀_eq] using hμ₀_memC
    have hμ₀_nonneg : 0 ≤ μ₀.re := by
      rcases Module.End.hasEigenvalue_iff.1 hμ₀_eig with hne
      rw [ne_eq, Submodule.eq_bot_iff] at hne
      push Not at hne
      rcases hne with ⟨w, hw_mem, hw0⟩
      have heig_w : TcEnd w = μ₀ • w :=
        Module.End.mem_eigenspace_iff.1 hw_mem
      have hinner_w : ⟪w, TcEnd w⟫_ℂ = μ₀ * ((‖w‖ : ℂ) ^ 2) := by
        rw [heig_w, inner_smul_right, inner_self_eq_norm_sq_to_K]
        rfl
      have hw_decomp :
          w = WithLp.toLp 2 (TauCeti.Complexification.ofReal w.ofLp.re) +
            Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal w.ofLp.im) := by
        rw [← WithLp.toLp_smul, ← WithLp.toLp_add, TauCeti.Complexification.re_add_I_smul_im,
          WithLp.toLp_ofLp]
      have hTc_w :
          T.complexifyL2 w =
            WithLp.toLp 2 (TauCeti.Complexification.ofReal (T w.ofLp.re)) +
              Complex.I • WithLp.toLp 2 (TauCeti.Complexification.ofReal (T w.ofLp.im)) := by
        conv_lhs => rw [hw_decomp]
        rw [map_add, map_smul, ContinuousLinearMap.complexifyL2_toLp_ofReal,
          ContinuousLinearMap.complexifyL2_toLp_ofReal]
      have hre1 : (T.complexifyL2 w).ofLp.re = T w.ofLp.re := by
        rw [hTc_w]; simp
      have him1 : (T.complexifyL2 w).ofLp.im = T w.ofLp.im := by
        rw [hTc_w]; simp
      have hre_nonneg : 0 ≤ (⟪w, TcEnd w⟫_ℂ).re := by
        change 0 ≤ (⟪w, T.complexifyL2 w⟫_ℂ).re
        rw [WithLp.complexification_re_inner, hre1, him1]
        have hp1 : 0 ≤ ⟪w.ofLp.re, T w.ofLp.re⟫_ℝ := by
          rw [real_inner_comm]
          exact hTpos w.ofLp.re
        have hp2 : 0 ≤ ⟪w.ofLp.im, T w.ofLp.im⟫_ℝ := by
          rw [real_inner_comm]
          exact hTpos w.ofLp.im
        exact add_nonneg hp1 hp2
      have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw0)
      have hre_eq : (⟪w, TcEnd w⟫_ℂ).re = μ₀.re * ‖w‖ ^ 2 := by
        simpa [Complex.mul_re, sq] using congrArg Complex.re hinner_w
      nlinarith
    have hμ₀_re_pos : 0 < μ₀.re := by
      refine lt_of_le_of_ne hμ₀_nonneg ?_
      intro h0
      apply hμ₀_ne
      rw [← hμ₀_eq, ← h0, Complex.ofReal_zero]
    have hμ₀_re_lt : μ₀.re < r := by
      have hnorm_re : ‖μ₀‖ = μ₀.re := by
        rw [← hμ₀_eq, Complex.norm_real, Real.norm_of_nonneg hμ₀_nonneg]
        simp
      linarith
    exact ⟨μ₀.re, hμ₀_re_pos, hμ₀_memR, hμ₀_re_lt⟩
  choose lam hlam_pos hlam_mem hlam_lt using hex_k
  refine ⟨lam, hlam_pos, hlam_mem, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero, Real.norm_of_nonneg (hlam_pos k).le]
  exact (hlam_lt k).le

end CompactInfiniteRankSpectrum

end Papers.arxiv_2405_08269
