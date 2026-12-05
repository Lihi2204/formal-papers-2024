module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jukka Tuomela, "On the restriction of
   various Laplace operators on submanifolds", arXiv:2405.11562v1,
   https://arxiv.org/abs/2405.11562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11562.TangentialBochner.Operators

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Tangential Decomposition of the Bochner Laplacian

Formalization (in Lean under standard Lean axioms) of Lemma 5.1, Lemma 5.2, Eq. (19)
(lines 614–713), and the general tangential projection identity Eq. (12)
(lines 345–350 and 564) of Jukka Tuomela, *"On the restriction of various Laplace operators on
submanifolds"* (`arXiv:2405.11562v1`), re-exporting the auxiliary tensors from
`Papers.arxiv_2405_11562.TangentialBochner.Operators`.

## Main declarations

- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.ambientCov_X_eq`: **Lemma 5.1**
  (lines 614–630), evaluating `\overline{\nabla}_{X₁ + X₂} u` along `M`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.ambientCov_b0_b0_add_b1_b1_eq`:
  **Lemma 5.2** (lines 644–699), evaluating
  `\overline{\nabla}_{b¹}\overline{\nabla}_{b¹} u + \overline{\nabla}_{b²}\overline{\nabla}_{b²} u`
  along `M`, with flat-ambient specialization
  `ambientCov_b0_b0_add_b1_b1_eq_of_curvatureForm_zero`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.secondCovDeriv_b0_add_b1_eq`: Eq. (19)
  (lines 702–712).
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.tangentProj_bochnerLaplacian_general_eq`:
  Eq. (12) (lines 345–350, 564), together with the expanded form
  `tangentProj_bochnerLaplacian_expanded_eq` and the compatible-extension specialization
  `tangentProj_bochnerLaplacian_compatible_eq`.

## Source correspondence

- `laplace.tex`, Section 5 (lines 614–713, Eq. (19)), Section 3
  (Eq. (12), lines 345–350), and Section 4 (line 564). See `README.md ## Formalization Notes`
  for the curved-ambient Gauss equation note.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

namespace AdaptedOrthonormalFrameOn


/-! ### 3. Lemma 5.1, Lemma 5.2, Equation `\label{lemmat12}`, and Equation `\label{tulos}` -/

section MainDecompositions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

omit [T2Space M₀] in
/-- Decomposition of `X = X₁ + X₂` along `M` (`laplace.tex`, lines 621–629):
`X₁(f x) + X₂(f x) = df_x(K w) + 2 H b³(f x)`. -/
theorem X₁_add_X₂_eq {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f) :
    F.X₁ (f x) + F.X₂ (f x) =
      mfderiv I I₀ f x (F.K_rot x (F.w_vec x)) + (2 * F.meanCurvature x) • F.b 2 (f x) := by
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  have hc0 := F.ambientCov_b_castSucc_eq hx hf 0 (F.bz 0 x)
  have hc1 := F.ambientCov_b_castSucc_eq hx hf 1 (F.bz 1 x)
  change leviCivitaConnection I₀ M₀ (F.b 0) (f x) (mfderiv I I₀ f x (F.bz 0 x)) = _ at hc0
  change leviCivitaConnection I₀ M₀ (F.b 1) (f x) (mfderiv I I₀ f x (F.bz 1 x)) = _ at hc1
  rw [X₁_def, X₂_def, hb0, hb1, hc0, hc1, ← F.t₁₁_apply_f hx hf, ← F.t₂₂_apply_f hx hf,
    ← F.intrinsicCov_bz0_add_bz1_eq_K_rot_w_vec hx hf, map_add, F.meanCurvature_def]
  module

omit [T2Space M₀] in
/-- **Lemma 5.1** (`laplace.tex`, lines 614–630): for an ambient vector field `u` tangent along `M`
with intrinsic restriction `v` near `x ∈ U`,
`\overline{\nabla}_{X₁ + X₂} u = df_x(∇_{K w} v + 2 H (q + γ₃ K v)) + (2 H ρ + S(K w, v)) b³`. -/
theorem ambientCov_X_eq {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀ u (f x) (F.X₁ (f x) + F.X₂ (f x)) =
      mfderiv I I₀ f x (leviCivitaConnection I M v x (F.K_rot x (F.w_vec x)) +
          (2 * F.meanCurvature x) • (F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x))) +
        (2 * F.meanCurvature x * F.rho u (f x) +
          F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x)) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  have hux : u (f x) = mfderiv I I₀ f x (v x) := huv.self_of_nhds
  have hu3 : inner ℝ (F.b 2 (f x)) (u (f x)) = 0 := by
    rw [hux]
    exact F.b2_inner_mfderiv hx (v x)
  have hK : F.K_amb (f x) (u (f x)) = mfderiv I I₀ f x (F.K_rot x (v x)) := by
    rw [hux, F.mfderiv_K_rot hx hf]
  rw [F.X₁_add_X₂_eq hx hf, map_add, map_smul,
    F.ambientCov_eq_mfderiv_add_secondFundForm hx hf hu hv huv (F.K_rot x (F.w_vec x)),
    F.ambientCov_b2_eq hy hu, ← F.K_amb_def, hu3, zero_smul, add_zero, hK,
    ← F.mfderiv_q_tan u hx, map_add, map_smul, map_add, map_smul]
  module

omit [T2Space M₀] in
/-- Sub-identity in the proof of Lemma 5.2 (`laplace.tex`, lines 679–680):
`S(∇_{b_z¹} v, b_z¹) + S(∇_{b_z²} v, b_z²) = σ + S(w, K v)`. -/
theorem secondFundForm_intrinsicCov_sum_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x) :
    F.secondFundForm x (leviCivitaConnection I M v x (F.bz 0 x)) (F.bz 0 x) +
        F.secondFundForm x (leviCivitaConnection I M v x (F.bz 1 x)) (F.bz 1 x) =
      F.sigma_coeff v x + F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) := by
  have hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hmet (i k : Fin 2) :
      mvfderiv I (fun z ↦ inner ℝ (F.bz k z) (v z)) x (F.bz i x) =
        inner ℝ (leviCivitaConnection I M (F.bz k) x (F.bz i x)) (v x) +
          inner ℝ (F.bz k x) (leviCivitaConnection I M v x (F.bz i x)) :=
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (F.bz i)
      (F.bz_mdifferentiableAt hx k) hv
  have hcov0 (i : Fin 2) : leviCivitaConnection I M (F.bz 0) x (F.bz i x) =
      (-F.gamma i.castSucc (f x)) • F.bz 1 x := by
    rw [F.intrinsicCov_bz_eq_sum hx 0 (F.bz i x), Fin.sum_univ_two, F.omegaz_diag hx 0,
      F.omegaz_skew hx 1 0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_smul, zero_add,
      ContinuousAlternatingMap.neg_apply, ← F.gamma_castSucc_eq_omegaz hx hf i]
  have hcov1 (i : Fin 2) : leviCivitaConnection I M (F.bz 1) x (F.bz i x) =
      F.gamma i.castSucc (f x) • F.bz 0 x := by
    rw [F.intrinsicCov_bz_eq_sum hx 1 (F.bz i x), Fin.sum_univ_two, F.omegaz_diag hx 1,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_smul, add_zero,
      ← F.gamma_castSucc_eq_omegaz hx hf i]
  have hS_right (u : TangentSpace I x) (j : Fin 2) :
      F.secondFundForm x u (F.bz j x) =
        inner ℝ (F.bz 0 x) u * F.secondFundForm x (F.bz 0 x) (F.bz j x) +
          inner ℝ (F.bz 1 x) u * F.secondFundForm x (F.bz 1 x) (F.bz j x) := by
    have hu := F.bz_repr hx u
    rw [Fin.sum_univ_two] at hu
    conv_lhs => rw [hu, ← F.secondFundFormBilin_apply hf2]
    simp [map_add, map_smul, smul_eq_mul]
  have hm00 := hmet 0 0
  have hm01 := hmet 0 1
  have hm10 := hmet 1 0
  have hm11 := hmet 1 1
  rw [hcov0 0, real_inner_smul_left] at hm00
  rw [hcov1 0, real_inner_smul_left] at hm01
  rw [hcov0 1, real_inner_smul_left] at hm10
  rw [hcov1 1, real_inner_smul_left] at hm11
  have hSwKv : F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) =
      F.gamma 0 (f x) * inner ℝ (F.bz 1 x) (v x) * F.t₁₁ (f x) -
        F.gamma 0 (f x) * inner ℝ (F.bz 0 x) (v x) * F.t₁₂ (f x) +
        F.gamma 1 (f x) * inner ℝ (F.bz 1 x) (v x) * F.t₁₂ (f x) -
        F.gamma 1 (f x) * inner ℝ (F.bz 0 x) (v x) * F.t₂₂ (f x) := by
    rw [w_vec_def, K_rot_def, ← F.secondFundFormBilin_apply hf2]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf,
      ← F.t₂₂_apply_f hx hf, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x)]
    ring
  rw [hS_right _ 0, hS_right _ 1, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf,
    ← F.t₂₂_apply_f hx hf, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x),
    ← F.t₁₂_apply_f hx hf, sigma_coeff_def, hSwKv]
  have hcast0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
  have hcast1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
  rw [hcast0] at hm00 hm01
  rw [hcast1] at hm10 hm11
  linear_combination F.t₁₁ (f x) * hm00.symm + F.t₁₂ (f x) * hm01.symm +
    F.t₁₂ (f x) * hm10.symm + F.t₂₂ (f x) * hm11.symm

/-- Sub-identity in the proof of Lemma 5.2 (`laplace.tex`, lines 684–685):
`b_z¹(S(v, b_z¹)) + b_z²(S(v, b_z²)) = σ + T₀ v + S(K w, v) + S(w, K v)`. -/
theorem mvfderiv_secondFundForm_sum_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x) :
    mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 0 z)) x (F.bz 0 x) +
        mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 1 z)) x (F.bz 1 x) =
      F.sigma_coeff v x + F.T₀_form x (v x) +
        F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x) +
        F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) := by
  have hy := F.mapsTo hx
  have hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hf_md : MDifferentiableAt I I₀ f x := hf.mdifferentiableAt (by simp) x
  let v₀ : M → ℝ := fun z ↦ inner ℝ (F.bz 0 z) (v z)
  let v₁ : M → ℝ := fun z ↦ inner ℝ (F.bz 1 z) (v z)
  have hv₀ : MDiffAt v₀ x :=
    MDifferentiableAt.inner_bundle (IB := I) (F.bz_mdifferentiableAt hx 0) hv
  have hv₁ : MDiffAt v₁ x :=
    MDifferentiableAt.inner_bundle (IB := I) (F.bz_mdifferentiableAt hx 1) hv
  have ht11_md : MDiffAt F.t₁₁ (f x) :=
    (F.contMDiffOn_t₁₁.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have ht12_md : MDiffAt F.t₁₂ (f x) :=
    (F.contMDiffOn_t₁₂.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have ht22_md : MDiffAt F.t₂₂ (f x) :=
    (F.contMDiffOn_t₂₂.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hev0 : (fun z ↦ F.secondFundForm z (v z) (F.bz 0 z)) =ᶠ[𝓝 x]
      ((F.t₁₁ ∘ f) * v₀ + (F.t₁₂ ∘ f) * v₁) := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
    have hz2 : ContMDiffAt I I₀ 2 f z := (hf.contMDiff.of_le (by simp)) z
    have hvz := F.bz_repr hz (v z)
    rw [Fin.sum_univ_two] at hvz
    conv_lhs => rw [hvz, ← F.secondFundFormBilin_apply hz2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₁_apply_f hz hf,
      F.secondFundForm_symm hz2 (F.bz 1 z) (F.bz 0 z), ← F.t₁₂_apply_f hz hf,
      Pi.add_apply, Pi.mul_apply, Function.comp_apply, v₀, v₁]
    ring
  have hev1 : (fun z ↦ F.secondFundForm z (v z) (F.bz 1 z)) =ᶠ[𝓝 x]
      ((F.t₁₂ ∘ f) * v₀ + (F.t₂₂ ∘ f) * v₁) := by
    filter_upwards [F.isOpen_dom.mem_nhds hx] with z hz
    have hz2 : ContMDiffAt I I₀ 2 f z := (hf.contMDiff.of_le (by simp)) z
    have hvz := F.bz_repr hz (v z)
    rw [Fin.sum_univ_two] at hvz
    conv_lhs => rw [hvz, ← F.secondFundFormBilin_apply hz2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₂_apply_f hz hf, ← F.t₂₂_apply_f hz hf,
      Pi.add_apply, Pi.mul_apply, Function.comp_apply, v₀, v₁]
    ring
  have hd0 : mvfderiv I ((F.t₁₁ ∘ f) * v₀ + (F.t₁₂ ∘ f) * v₁) x (F.bz 0 x) =
      mvfderiv I₀ F.t₁₁ (f x) (F.b 0 (f x)) * v₀ x +
        F.t₁₁ (f x) * mvfderiv I v₀ x (F.bz 0 x) +
        mvfderiv I₀ F.t₁₂ (f x) (F.b 0 (f x)) * v₁ x +
        F.t₁₂ (f x) * mvfderiv I v₁ x (F.bz 0 x) := by
    rw [mvfderiv_add ((ht11_md.comp x hf_md).mul hv₀) ((ht12_md.comp x hf_md).mul hv₁),
      add_apply, mvfderiv_mul (ht11_md.comp x hf_md) hv₀,
      mvfderiv_mul (ht12_md.comp x hf_md) hv₁, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      mvfderiv_comp_apply x ht11_md hf_md, mvfderiv_comp_apply x ht12_md hf_md,
      F.tangent_adapted x hx 0]
    simp only [Function.comp_apply, smul_eq_mul, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl]
    ring
  have hd1 : mvfderiv I ((F.t₁₂ ∘ f) * v₀ + (F.t₂₂ ∘ f) * v₁) x (F.bz 1 x) =
      mvfderiv I₀ F.t₁₂ (f x) (F.b 1 (f x)) * v₀ x +
        F.t₁₂ (f x) * mvfderiv I v₀ x (F.bz 1 x) +
        mvfderiv I₀ F.t₂₂ (f x) (F.b 1 (f x)) * v₁ x +
        F.t₂₂ (f x) * mvfderiv I v₁ x (F.bz 1 x) := by
    rw [mvfderiv_add ((ht12_md.comp x hf_md).mul hv₀) ((ht22_md.comp x hf_md).mul hv₁),
      add_apply, mvfderiv_mul (ht12_md.comp x hf_md) hv₀,
      mvfderiv_mul (ht22_md.comp x hf_md) hv₁, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      mvfderiv_comp_apply x ht12_md hf_md, mvfderiv_comp_apply x ht22_md hf_md,
      F.tangent_adapted x hx 1]
    simp only [Function.comp_apply, smul_eq_mul, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl]
    ring
  have h2H (j : Fin 3) : 2 * mvfderiv I₀ F.meanCurvatureAmb (f x) (F.b j (f x)) =
      mvfderiv I₀ F.t₁₁ (f x) (F.b j (f x)) + mvfderiv I₀ F.t₂₂ (f x) (F.b j (f x)) := by
    have hfun : F.meanCurvatureAmb = fun y ↦ (1 / 2 : ℝ) • (F.t₁₁ + F.t₂₂) y :=
      funext fun y ↦ F.meanCurvatureAmb_def y
    rw [hfun, mvfderiv_const_smul (ht11_md.add ht22_md), smul_apply,
      mvfderiv_add ht11_md ht22_md, add_apply, smul_eq_mul]
    ring
  have hSKw : F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x) =
      (F.t₁₁ (f x) * F.gamma 1 (f x) - F.t₁₂ (f x) * F.gamma 0 (f x)) * v₀ x +
        (F.t₁₂ (f x) * F.gamma 1 (f x) - F.t₂₂ (f x) * F.gamma 0 (f x)) * v₁ x := by
    have hvx := F.bz_repr hx (v x)
    rw [Fin.sum_univ_two] at hvx
    rw [F.K_rot_w_vec hx]
    conv_lhs => rw [hvx, ← F.secondFundFormBilin_apply hf2]
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf,
      ← F.t₂₂_apply_f hx hf, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x), v₀, v₁]
    ring
  have hSwKv : F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) =
      (-F.t₁₂ (f x) * F.gamma 0 (f x) - F.t₂₂ (f x) * F.gamma 1 (f x)) * v₀ x +
        (F.t₁₁ (f x) * F.gamma 0 (f x) + F.t₁₂ (f x) * F.gamma 1 (f x)) * v₁ x := by
    rw [w_vec_def, K_rot_def, ← F.secondFundFormBilin_apply hf2]
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      secondFundFormBilin_apply, ← F.t₁₁_apply_f hx hf, ← F.t₁₂_apply_f hx hf,
      ← F.t₂₂_apply_f hx hf, F.secondFundForm_symm hf2 (F.bz 1 x) (F.bz 0 x), v₀, v₁]
    ring
  rw [hev0.mvfderiv_eq, hev1.mvfderiv_eq, hd0, hd1, F.codazzi_b0_t₁₂ hx hf,
    F.codazzi_b1_t₁₂ hx hf, sigma_coeff_def, T₀_form_def, h2H 0, h2H 1, hSKw, hSwKv]
  dsimp only [v₀, v₁]
  ring

omit [T2Space M₀] in
/-- Sub-identity in the proof of Lemma 5.2 (`laplace.tex`, lines 689–696):
`∑_{j=1}^2 S(v, b_z^j) \overline{\nabla}_{b^j} b³ = df_x((t₁₁ t₂₂ - t₁₂²) v - 2 H S v)`. -/
theorem sum_secondFundForm_weingarten_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) (v : TangentSpace I x) :
    F.secondFundForm x v (F.bz 0 x) • leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 0 (f x)) +
        F.secondFundForm x v (F.bz 1 x) • leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 1 (f x)) =
      mfderiv I I₀ f x (F.extrinsicGaussianCurvature x • v -
        (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) v) := by
  set hf2 : ContMDiffAt I I₀ 2 f x := (hf.contMDiff.of_le (by simp)) x
  have hb0 : F.b 0 (f x) = mfderiv I I₀ f x (F.bz 0 x) := (F.tangent_adapted x hx 0).symm
  have hb1 : F.b 1 (f x) = mfderiv I I₀ f x (F.bz 1 x) := (F.tangent_adapted x hx 1).symm
  rw [hb0, hb1, F.weingarten_eq_neg_mfderiv_shapeOp hx hf (F.bz 0 x),
    F.weingarten_eq_neg_mfderiv_shapeOp hx hf (F.bz 1 x), ← F.neg_shapeOp_comp_shapeOp hx hf v]
  conv_rhs => rw [F.shapeOp_apply hf2 v]
  simp only [map_neg, map_add, map_smul, smul_neg]
  module

omit [T2Space M₀] in
private lemma ambientCov_iterated_single_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) (j : Fin 2) :
    leviCivitaConnection I₀ M₀
        (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b j.castSucc y)) (f x)
        (F.b j.castSucc (f x)) =
      mfderiv I I₀ f x
          ((leviCivitaConnection I M).secondCovariantDerivative
              (leviCivitaConnection I M) v x (F.bz j x) (F.bz j x) +
            leviCivitaConnection I M v x (leviCivitaConnection I M (F.bz j) x (F.bz j x))) +
        F.secondFundForm x (v x) (F.bz j x) •
          leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b j.castSucc (f x)) +
        (F.secondFundForm x (leviCivitaConnection I M v x (F.bz j x)) (F.bz j x) +
          mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz j z)) x (F.bz j x)) •
          F.b 2 (f x) := by
  have hy := F.mapsTo hx
  let W : Π y : M₀, TangentSpace I₀ y :=
    fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b j.castSucc y)
  have hW_cmd : CMDiff[U₀] ∞ (T% W) :=
    (CovariantDerivative.contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) F.isOpen_cod
      (by norm_num) (by norm_num) (by simpa using hu.contMDiffOn)).clm_bundle_apply
      (F.isLocalFrameOn_b.contMDiffOn j.castSucc)
  let c0 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 0 y) (W y)
  let c1 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 1 y) (W y)
  let c2 : M₀ → ℝ := fun y ↦ inner ℝ (F.b 2 y) (W y)
  let W_tan : Π y : M₀, TangentSpace I₀ y := c0 • F.b 0 + c1 • F.b 1
  have hc_cmd (k : Fin 3) : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (F.b k y) (W y)) U₀ :=
    fun y hy' ↦ ContMDiffWithinAt.inner_bundle (IB := I₀)
      (F.isLocalFrameOn_b.contMDiffOn k y hy') (hW_cmd y hy')
  have hWtan_cmd : CMDiff[U₀] ∞ (T% W_tan) :=
    ((hc_cmd 0).smul_section (F.isLocalFrameOn_b.contMDiffOn 0)).add_section
      ((hc_cmd 1).smul_section (F.isLocalFrameOn_b.contMDiffOn 1))
  have hWtan_md : MDiffAt (T% W_tan) (f x) :=
    (hWtan_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc2_md : MDiffAt c2 (f x) :=
    ((hc_cmd 2).contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hWsum_md : MDiffAt (T% (W_tan + c2 • F.b 2)) (f x) :=
    ((hWtan_cmd.add_section
      ((hc_cmd 2).smul_section (F.isLocalFrameOn_b.contMDiffOn 2))).contMDiffAt
      (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hW_decomp : ∀ᶠ y in 𝓝 (f x), W y = (W_tan + c2 • F.b 2) y := by
    filter_upwards [F.isOpen_cod.mem_nhds hy] with y hy'
    have hr := F.b_repr hy' (W y)
    rw [Fin.sum_univ_three] at hr
    exact hr
  let V_j : Π z : M, TangentSpace I z := fun z ↦ leviCivitaConnection I M v z (F.bz j z)
  have hVj_md : MDiffAt (T% V_j) x :=
    (((CovariantDerivative.contMDiffOn_leviCivitaConnection (m := ∞) (k := ∞) F.isOpen_dom
      (by norm_num) (by norm_num) (by simpa using hv.contMDiffOn)).clm_bundle_apply
      (F.isLocalFrameOn_bz.contMDiffOn j)).contMDiffAt
      (F.isOpen_dom.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨O, hO_sub, hO_open, hxO⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem huv (F.isOpen_dom.mem_nhds hx))
  have hW_along : ∀ z ∈ O, W (f z) =
      mfderiv I I₀ f z (V_j z) + F.secondFundForm z (F.bz j z) (v z) • F.b 2 (f z) := by
    intro z hzO
    have hzU : z ∈ U := (hO_sub hzO).2
    have hrel_z : ∀ᶠ w in 𝓝 z, u (f w) = mfderiv I I₀ f w (v w) := by
      filter_upwards [hO_open.mem_nhds hzO] with w hwO
      exact (hO_sub hwO).1
    dsimp only [W]
    rw [← F.tangent_adapted z hzU j]
    exact F.ambientCov_eq_mfderiv_add_secondFundForm hzU hf
      ((hu (f z)).mdifferentiableAt (by simp)) ((hv z).mdifferentiableAt (by simp))
      hrel_z (F.bz j z)
  have hWtan_rel : ∀ᶠ z in 𝓝 x, W_tan (f z) = mfderiv I I₀ f z (V_j z) := by
    filter_upwards [hO_open.mem_nhds hxO] with z hzO
    have hzU : z ∈ U := (hO_sub hzO).2
    have hyz := F.mapsTo hzU
    have hwz := hW_along z hzO
    have ha0 : F.b 0 (f z) = mfderiv I I₀ f z (F.bz 0 z) := (F.tangent_adapted z hzU 0).symm
    have ha1 : F.b 1 (f z) = mfderiv I I₀ f z (F.bz 1 z) := (F.tangent_adapted z hzU 1).symm
    have h0 : c0 (f z) = inner ℝ (F.bz 0 z) (V_j z) := by
      dsimp only [c0]
      rw [hwz, inner_add_right, real_inner_smul_right, F.b_inner hyz 0 2, ha0, hf.inner_mfderiv]
      simp
    have h1 : c1 (f z) = inner ℝ (F.bz 1 z) (V_j z) := by
      dsimp only [c1]
      rw [hwz, inner_add_right, real_inner_smul_right, F.b_inner hyz 1 2, ha1, hf.inner_mfderiv]
      simp
    have hvz := F.bz_repr hzU (V_j z)
    rw [Fin.sum_univ_two] at hvz
    change c0 (f z) • F.b 0 (f z) + c1 (f z) • F.b 1 (f z) = _
    rw [h0, h1, ha0, ha1, ← map_smul, ← map_smul, ← map_add, ← hvz]
  have hc2_rel : (c2 ∘ f) =ᶠ[𝓝 x] fun z ↦ F.secondFundForm z (v z) (F.bz j z) := by
    filter_upwards [hO_open.mem_nhds hxO] with z hzO
    have hzU : z ∈ U := (hO_sub hzO).2
    have hyz := F.mapsTo hzU
    have hb22 : inner ℝ (F.b 2 (f z)) (F.b 2 (f z)) = 1 := by simpa using F.b_inner hyz 2 2
    simp only [Function.comp_apply, c2, hW_along z hzO, inner_add_right, F.b2_inner_mfderiv hzU,
      zero_add, real_inner_smul_right, hb22, mul_one,
      F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) z)]
  have hW_md : MDiffAt (T% W) (f x) :=
    (hW_cmd.contMDiffAt (F.isOpen_cod.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc2b2_md : MDiffAt (T% (c2 • F.b 2)) (f x) :=
    hc2_md.smul_section (F.b_mdifferentiableAt hy 2)
  have hcongr := (leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hW_md hWsum_md Filter.univ_mem hW_decomp
  have hstep1 := congrArg (fun L ↦ L (F.b j.castSucc (f x))) hcongr
  rw [(leviCivitaConnection I₀ M₀).isCovariantDerivativeOnUniv.add hWtan_md hc2b2_md,
    add_apply,
    (leviCivitaConnection I₀ M₀).covariantDerivative_smul_section_apply hc2_md
      (F.b_mdifferentiableAt hy 2)] at hstep1
  have hbj : F.b j.castSucc (f x) = mfderiv I I₀ f x (F.bz j x) :=
    (F.tangent_adapted x hx j).symm
  have htan_eval : leviCivitaConnection I₀ M₀ W_tan (f x) (F.b j.castSucc (f x)) =
      mfderiv I I₀ f x (leviCivitaConnection I M V_j x (F.bz j x)) +
        F.secondFundForm x (V_j x) (F.bz j x) • F.b 2 (f x) := by
    rw [hbj, F.ambientCov_eq_mfderiv_add_secondFundForm hx hf hWtan_md hVj_md hWtan_rel,
      F.secondFundForm_symm ((hf.contMDiff.of_le (by simp)) x)]
  have hc2_x : c2 (f x) = F.secondFundForm x (v x) (F.bz j x) := hc2_rel.self_of_nhds
  have hc2_deriv : mvfderiv I₀ c2 (f x) (F.b j.castSucc (f x)) =
      mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz j z)) x (F.bz j x) := by
    rw [hbj, ← mvfderiv_comp_apply x hc2_md (hf.mdifferentiableAt (by simp) x),
      hc2_rel.mvfderiv_eq]
  have hv_iter : leviCivitaConnection I M V_j x (F.bz j x) =
      (leviCivitaConnection I M).secondCovariantDerivative
          (leviCivitaConnection I M) v x (F.bz j x) (F.bz j x) +
        leviCivitaConnection I M v x (leviCivitaConnection I M (F.bz j) x (F.bz j x)) := by
    rw [F.secondCovDeriv_bz_eq hv hx j (F.bz j x)]
    dsimp only [V_j]
    abel
  dsimp only [W] at hstep1
  rw [hstep1, htan_eval, hc2_x, hc2_deriv, hv_iter]
  dsimp only [V_j]
  module

/-- **Lemma 5.2** (`laplace.tex`, lines 644–699), curved-ambient form: for smooth `u` on `M₀`
restricting to smooth `v` on `M` near `x ∈ U`,
`\overline{\nabla}_{b¹}\overline{\nabla}_{b¹} u + \overline{\nabla}_{b²}\overline{\nabla}_{b²} u =
df_x(Δ_B v + (t₁₁ t₂₂ - t₁₂²) v - 2 H S v + ∇_{K w} v) +
(2 σ + T₀ v + S(K w, v) + 2 S(w, K v)) b³`. -/
theorem ambientCov_b0_b0_add_b1_b1_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀
          (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 0 y)) (f x) (F.b 0 (f x)) +
        leviCivitaConnection I₀ M₀
          (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 1 y)) (f x) (F.b 1 (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          leviCivitaConnection I M v x (F.K_rot x (F.w_vec x))) +
        (2 * F.sigma_coeff v x + F.T₀_form x (v x) +
          F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x))) • F.b 2 (f x) := by
  have h0 := F.ambientCov_iterated_single_eq hx hf hu hv huv 0
  have h1 := F.ambientCov_iterated_single_eq hx hf hu hv huv 1
  have hcast0 : (0 : Fin 2).castSucc = (0 : Fin 3) := (rfl)
  have hcast1 : (1 : Fin 2).castSucc = (1 : Fin 3) := (rfl)
  rw [hcast0] at h0
  rw [hcast1] at h1
  have hv_md : MDiffAt (T% v) x := (hv x).mdifferentiableAt (by simp)
  have hweing := F.sum_secondFundForm_weingarten_eq hx hf (v x)
  have hS_cov := F.secondFundForm_intrinsicCov_sum_eq hx hf hv_md
  have hS_der := F.mvfderiv_secondFundForm_sum_eq hx hf hv_md
  have hY := F.intrinsicCov_bz0_add_bz1_eq_K_rot_w_vec hx hf
  have hnorm :
      (F.secondFundForm x (leviCivitaConnection I M v x (F.bz 0 x)) (F.bz 0 x) +
          mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 0 z)) x (F.bz 0 x)) +
        (F.secondFundForm x (leviCivitaConnection I M v x (F.bz 1 x)) (F.bz 1 x) +
          mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 1 z)) x (F.bz 1 x)) =
      2 * F.sigma_coeff v x + F.T₀_form x (v x) +
        F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x) +
        2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) := by
    linarith [hS_cov, hS_der]
  have hrearr :
      (mfderiv I I₀ f x
            ((leviCivitaConnection I M).secondCovariantDerivative
                (leviCivitaConnection I M) v x (F.bz 0 x) (F.bz 0 x) +
              leviCivitaConnection I M v x (leviCivitaConnection I M (F.bz 0) x (F.bz 0 x))) +
          F.secondFundForm x (v x) (F.bz 0 x) •
            leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 0 (f x)) +
          (F.secondFundForm x (leviCivitaConnection I M v x (F.bz 0 x)) (F.bz 0 x) +
            mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 0 z)) x (F.bz 0 x)) •
            F.b 2 (f x)) +
        (mfderiv I I₀ f x
            ((leviCivitaConnection I M).secondCovariantDerivative
                (leviCivitaConnection I M) v x (F.bz 1 x) (F.bz 1 x) +
              leviCivitaConnection I M v x (leviCivitaConnection I M (F.bz 1) x (F.bz 1 x))) +
          F.secondFundForm x (v x) (F.bz 1 x) •
            leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 1 (f x)) +
          (F.secondFundForm x (leviCivitaConnection I M v x (F.bz 1 x)) (F.bz 1 x) +
            mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 1 z)) x (F.bz 1 x)) •
            F.b 2 (f x)) =
      mfderiv I I₀ f x
          (((leviCivitaConnection I M).secondCovariantDerivative
                (leviCivitaConnection I M) v x (F.bz 0 x) (F.bz 0 x) +
              (leviCivitaConnection I M).secondCovariantDerivative
                (leviCivitaConnection I M) v x (F.bz 1 x) (F.bz 1 x)) +
            leviCivitaConnection I M v x
              (leviCivitaConnection I M (F.bz 0) x (F.bz 0 x) +
                leviCivitaConnection I M (F.bz 1) x (F.bz 1 x))) +
        (F.secondFundForm x (v x) (F.bz 0 x) •
            leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 0 (f x)) +
          F.secondFundForm x (v x) (F.bz 1 x) •
            leviCivitaConnection I₀ M₀ (F.b 2) (f x) (F.b 1 (f x))) +
        ((F.secondFundForm x (leviCivitaConnection I M v x (F.bz 0 x)) (F.bz 0 x) +
            mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 0 z)) x (F.bz 0 x)) +
          (F.secondFundForm x (leviCivitaConnection I M v x (F.bz 1 x)) (F.bz 1 x) +
            mvfderiv I (fun z ↦ F.secondFundForm z (v z) (F.bz 1 z)) x (F.bz 1 x))) •
          F.b 2 (f x) := by
    simp only [map_add, add_smul]
    abel
  rw [h0, h1, hrearr, ← F.bochnerLaplacian_eq_bz_sum v hx, hY, hweing, hnorm]
  simp only [map_add, map_sub]
  abel

/-- **Lemma 5.2** when `Ω₁₂(b¹, b²) = 0` (including flat ambient `3`-manifolds), matching the
printed `κ v - 2 H S v` term (`laplace.tex`, lines 646–650). -/
theorem ambientCov_b0_b0_add_b1_b1_eq_of_curvatureForm_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    leviCivitaConnection I₀ M₀
          (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 0 y)) (f x) (F.b 0 (f x)) +
        leviCivitaConnection I₀ M₀
          (fun y ↦ leviCivitaConnection I₀ M₀ u y (F.b 1 y)) (f x) (F.b 1 (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + gaussianCurvature I M x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          leviCivitaConnection I M v x (F.K_rot x (F.w_vec x))) +
        (2 * F.sigma_coeff v x + F.T₀_form x (v x) +
          F.secondFundForm x (F.K_rot x (F.w_vec x)) (v x) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x))) • F.b 2 (f x) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK, F.ambientCov_b0_b0_add_b1_b1_eq hx hf hu hv huv]

/-- **Equation `\label{lemmat12}`** (`laplace.tex`, lines 702–712), curved-ambient form:
`(∇² u)(b¹, b¹) + (∇² u)(b², b²) = df_x(Δ_B v + (t₁₁ t₂₂ - t₁₂²) v - 2 H (S v + q + γ₃ K v)) +
(2 σ + T₀ v + 2 S(w, K v) - 2 H ρ) b³`. -/
theorem secondCovDeriv_b0_add_b1_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u (f x) (F.b 0 (f x)) (F.b 0 (f x)) +
        (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u (f x) (F.b 1 (f x)) (F.b 1 (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
            F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x))) +
        (2 * F.sigma_coeff v x + F.T₀_form x (v x) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          2 * F.meanCurvature x * F.rho u (f x)) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  rw [F.secondCovDeriv_b_eq hu hy 0 (F.b 0 (f x)), F.secondCovDeriv_b_eq hu hy 1 (F.b 1 (f x)),
    ← F.X₁_def, ← F.X₂_def]
  have hsum :
      (leviCivitaConnection I₀ M₀
            (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 0 z)) (f x) (F.b 0 (f x)) -
          leviCivitaConnection I₀ M₀ u (f x) (F.X₁ (f x))) +
        (leviCivitaConnection I₀ M₀
            (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 1 z)) (f x) (F.b 1 (f x)) -
          leviCivitaConnection I₀ M₀ u (f x) (F.X₂ (f x))) =
      (leviCivitaConnection I₀ M₀
            (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 0 z)) (f x) (F.b 0 (f x)) +
          leviCivitaConnection I₀ M₀
            (fun z ↦ leviCivitaConnection I₀ M₀ u z (F.b 1 z)) (f x) (F.b 1 (f x))) -
        leviCivitaConnection I₀ M₀ u (f x) (F.X₁ (f x) + F.X₂ (f x)) := by
    rw [map_add]
    abel
  rw [hsum, F.ambientCov_b0_b0_add_b1_b1_eq hx hf hu hv huv,
    F.ambientCov_X_eq hx hf ((hu (f x)).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp)) huv]
  simp only [map_add, map_sub, map_smul, smul_add]
  module

/-- **Equation `\label{lemmat12}`** when `Ω₁₂(b¹, b²) = 0`, matching `κ v` verbatim. -/
theorem secondCovDeriv_b0_add_b1_eq_of_curvatureForm_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u (f x) (F.b 0 (f x)) (F.b 0 (f x)) +
        (leviCivitaConnection I₀ M₀).secondCovariantDerivative
          (leviCivitaConnection I₀ M₀) u (f x) (F.b 1 (f x)) (F.b 1 (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + gaussianCurvature I M x • v x -
          (2 * F.meanCurvature x) • (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
            F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x))) +
        (2 * F.sigma_coeff v x + F.T₀_form x (v x) +
          2 * F.secondFundForm x (F.w_vec x) (F.K_rot x (v x)) -
          2 * F.meanCurvature x * F.rho u (f x)) • F.b 2 (f x) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK, F.secondCovDeriv_b0_add_b1_eq hx hf hu hv huv]

omit [T2Space M₀] in
/-- Expansion of `[u, b³]` along `M` (`laplace.tex`, lines 561 and 564):
`[u, b³](f x) = -df_x(S v + q + γ₃ K v) - ρ(u)(f x) b³(f x)`. -/
theorem mlieBracket_b2_eq {x : M} (hx : x ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : MDiffAt (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hux : u (f x) = mfderiv I I₀ f x (v x)) :
    mlieBracket I₀ u (F.b 2) (f x) =
      -mfderiv I I₀ f x (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
          F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x)) -
        F.rho u (f x) • F.b 2 (f x) := by
  have hy := F.mapsTo hx
  have htor := (leviCivitaConnection I₀ M₀).torsion_apply hu (F.b_mdifferentiableAt hy 2)
  rw [torsion_leviCivitaConnection_eq_zero I₀] at htor
  simp only [Pi.zero_apply, zero_apply] at htor
  have hbr : mlieBracket I₀ u (F.b 2) (f x) =
      leviCivitaConnection I₀ M₀ (F.b 2) (f x) (u (f x)) -
        leviCivitaConnection I₀ M₀ u (f x) (F.b 2 (f x)) :=
    (sub_eq_zero.mp htor.symm).symm
  have hu3 : inner ℝ (F.b 2 (f x)) (u (f x)) = 0 := by
    rw [hux]
    exact F.b2_inner_mfderiv hx (v x)
  rw [hbr, F.ambientCov_b2_eq hy hu, ← F.K_amb_def, hu3, zero_smul, add_zero, hux,
    F.weingarten_eq_neg_mfderiv_shapeOp hx hf (v x), ← F.mfderiv_K_rot hx hf,
    ← F.mfderiv_q_tan u hx, map_add, map_add, map_smul]
  module

/-- Expanded tangential projection of `Δ_B u (f x)` onto `T_x M` via `Δ_B v`,
`(t₁₁ t₂₂ - t₁₂²) v - 2 H S v`, `-2 H (q + γ₃ K v)`, and `π((∇² u)(b³, b³))`. -/
theorem tangentProj_bochnerLaplacian_expanded_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
        (bochnerLaplacian I₀ u (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x -
          (2 * F.meanCurvature x) • F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) -
          (2 * F.meanCurvature x) • (F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x))) +
        (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
          ((leviCivitaConnection I₀ M₀).secondCovariantDerivative
            (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x))) := by
  set K := LinearMap.range (mfderiv I I₀ f x).toLinearMap
  have hb2_proj : K.starProjection (F.b 2 (f x)) = 0 := by
    rw [F.starProjection_tangent_eq hx, F.b_inner (F.mapsTo hx) 0 2, F.b_inner (F.mapsTo hx) 1 2]
    simp
  have htan_proj (w : TangentSpace I x) :
      K.starProjection (mfderiv I I₀ f x w) = mfderiv I I₀ f x w :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ w)
  rw [F.bochnerLaplacian_eq_frame_sum u (F.mapsTo hx), map_add,
    F.secondCovDeriv_b0_add_b1_eq hx hf hu hv huv, map_add, htan_proj, map_smul, hb2_proj,
    smul_zero, add_zero]
  congr 2
  module

/-- **Equation `\label{tulos}`** (`laplace.tex`, lines 345–350 and 564), general curved-ambient
form:
`π(Δ_B u) = df_x(Δ_B v + (t₁₁ t₂₂ - t₁₂²) v) + π((∇² u)(b³, b³) + 2 H [u, b³])`. -/
theorem tangentProj_bochnerLaplacian_general_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
        (bochnerLaplacian I₀ u (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x) +
        (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
          ((leviCivitaConnection I₀ M₀).secondCovariantDerivative
              (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
            (2 * F.meanCurvature x) • mlieBracket I₀ u (F.b 2) (f x)) := by
  have h1 := F.tangentProj_bochnerLaplacian_expanded_eq hx hf hu hv huv
  set K := LinearMap.range (mfderiv I I₀ f x).toLinearMap
  have hb2_proj : K.starProjection (F.b 2 (f x)) = 0 := by
    rw [F.starProjection_tangent_eq hx, F.b_inner (F.mapsTo hx) 0 2, F.b_inner (F.mapsTo hx) 1 2]
    simp
  have htan_proj (w : TangentSpace I x) :
      K.starProjection (mfderiv I I₀ f x w) = mfderiv I I₀ f x w :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ w)
  have hbr_proj : K.starProjection (mlieBracket I₀ u (F.b 2) (f x)) =
      -mfderiv I I₀ f x (F.shapeOp ((hf.contMDiff.of_le (by simp)) x) (v x) +
        F.q_tan u x + F.gamma 2 (f x) • F.K_rot x (v x)) := by
    rw [F.mlieBracket_b2_eq hx hf ((hu (f x)).mdifferentiableAt (by simp)) huv.self_of_nhds,
      map_sub, map_neg, htan_proj, map_smul, hb2_proj, smul_zero, sub_zero]
  rw [h1, K.starProjection.map_add, K.starProjection.map_smul, hbr_proj]
  simp only [map_add, map_sub, map_smul, smul_neg]
  module

/-- **Equation `\label{tulos}`** when `Ω₁₂(b¹, b²) = 0` (including every surface in `ℝ³`), matching
`π(Δ_B u) = df_x(Δ_B v + κ v) + π((∇² u)(b³, b³) + 2 H [u, b³])` identically. -/
theorem tangentProj_bochnerLaplacian_general_eq_of_curvatureForm_zero {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    (hcurv : F.curvatureForm 0 1 (f x) ![F.b 0 (f x), F.b 1 (f x)] = 0)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z)) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
        (bochnerLaplacian I₀ u (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + gaussianCurvature I M x • v x) +
        (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
          ((leviCivitaConnection I₀ M₀).secondCovariantDerivative
              (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x)) +
            (2 * F.meanCurvature x) • mlieBracket I₀ u (F.b 2) (f x)) := by
  have hK : gaussianCurvature I M x = F.extrinsicGaussianCurvature x := by
    rw [F.gaussianCurvature_eq_curvatureForm_add_extrinsic hx hf, hcurv, zero_add]
  rw [hK, F.tangentProj_bochnerLaplacian_general_eq hx hf hu hv huv]

/-- **Compatible-extension specialization of `\label{tulos}`** (`laplace.tex`, line 564): when
`ρ(u)(f x) = 0`, `[u, b³](f x)` is already tangent to `M`, so no projection is needed on the
bracket term. -/
theorem tangentProj_bochnerLaplacian_compatible_eq {x : M} (hx : x ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f) {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π z : M, TangentSpace I z} (hv : CMDiff ∞ (T% v))
    (huv : ∀ᶠ z in 𝓝 x, u (f z) = mfderiv I I₀ f z (v z))
    (hcompat : F.rho u (f x) = 0) :
    (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
        (bochnerLaplacian I₀ u (f x)) =
      mfderiv I I₀ f x (bochnerLaplacian I v x + F.extrinsicGaussianCurvature x • v x) +
        (LinearMap.range (mfderiv I I₀ f x).toLinearMap).starProjection
          ((leviCivitaConnection I₀ M₀).secondCovariantDerivative
            (leviCivitaConnection I₀ M₀) u (f x) (F.b 2 (f x)) (F.b 2 (f x))) +
        (2 * F.meanCurvature x) • mlieBracket I₀ u (F.b 2) (f x) := by
  have h1 := F.tangentProj_bochnerLaplacian_general_eq hx hf hu hv huv
  set K := LinearMap.range (mfderiv I I₀ f x).toLinearMap
  have hbr_mem : mlieBracket I₀ u (F.b 2) (f x) ∈ K := by
    rw [F.mlieBracket_b2_eq hx hf ((hu (f x)).mdifferentiableAt (by simp)) huv.self_of_nhds,
      hcompat, zero_smul, sub_zero, ← map_neg]
    exact LinearMap.mem_range_self _ _
  rw [h1, K.starProjection.map_add, K.starProjection.map_smul,
    Submodule.starProjection_eq_self_iff.mpr hbr_mem, add_assoc]

end MainDecompositions

end AdaptedOrthonormalFrameOn

end Papers.arxiv_2405_11562
