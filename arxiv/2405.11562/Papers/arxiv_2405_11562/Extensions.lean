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

public import Papers.arxiv_2405_11562.Extensions.Flowbox
public import Papers.arxiv_2405_11562.SurfaceVorticity

import Papers.arxiv_2405_11562.Extensions.LinearODE
import Papers.arxiv_2405_11562.FrameExistence
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curl- and Divergence-Compatible Local Extensions (Theorem 4.5)

Formalization (in Lean under standard Lean axioms) of Theorem 4.5 (both general compatible and
ambient divergence-free extensions with `\mathrm{curl}(u) = \mathrm{rot}(v) b^3`), the
tangential-operator remark (`C_j(u^3)` along `M`, line 530), existence of positively oriented
adapted orthonormal moving frames around any point `x₀ : M`, and the frame-free local existence
theorems from Section 4 of Jukka Tuomela, *"On the restriction of various Laplace operators on
submanifolds"* (`arXiv:2405.11562v1`).

## Main declarations

- `AdaptedOrthonormalFrameOn.exists_curl_and_divergence_compatible_extension`:
  Theorem 4.5 (general case), constructing a smooth compatible ambient extension `u` satisfying
  `\mathrm{curl}(u) = \mathrm{rot}(v) b^3` and `\mathrm{div}(u) = \mathrm{div}(v)` along `W`.
- `Papers.arxiv_2405_11562.AdaptedOrthonormalFrameOn.exists_curl_and_divergenceFree_extension`:
  Theorem 4.5 (divergence-free case), additionally achieving `\mathrm{div}(u) = 0` throughout an
  ambient open neighborhood `W₀'` of `f x₀` when `\mathrm{div}(v) = 0`.
- `AdaptedOrthonormalFrameOn.curl3D_and_divergence_eq_iff_with_tangential_ops`,
  `AdaptedOrthonormalFrameOn.exists_curl_and_divergence_extension_with_tangential_ops`: remark
  after Theorem 4.5 (`laplace.tex`, line 530) showing that adding first-order tangential operators
  `C_j(u^3)` along `M` (where `u^3|_W = 0`) preserves curl and divergence compatibility.
- `Papers.arxiv_2405_11562.exists_oriented_adaptedOrthonormalFrameOn`,
  `Papers.arxiv_2405_11562.exists_curl_and_divergence_compatible_extension`,
  `Papers.arxiv_2405_11562.exists_curl_and_divergenceFree_extension`: local existence of
  positively oriented adapted frames and frame-free Theorem 4.5 around any `x₀ : M`.

## Source correspondence

- `laplace.tex`, Section 4, lines 481–530 (Theorem 4.5, Eq. (16), and the tangential-operator
  remark on line 530). See `README.md ## Formalization Notes` for the `±γ₃` normal-jet repair.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Adapted-Frame Theorem 4.5 and Tangential-Operator Remark -/

namespace AdaptedOrthonormalFrameOn

section FrameHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

private lemma restrict_surfVol {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).surfVol = F.surfVol := by
  rw [surfVol_def, surfVol_def]
  ext x v
  rw [RoughForm.wedgeFamily_apply, RoughForm.wedgeFamily_apply]
  simp only [thetaz_apply, restrict_bz]

private lemma restrict_ambientVol {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).ambientVol = F.ambientVol := by
  rw [ambientVol_def, ambientVol_def]
  ext y v
  rw [RoughForm.wedgeFamily_apply, RoughForm.wedgeFamily_apply]
  simp only [theta_apply, restrict_b]

section FrameCoeffs

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

private lemma restrict_omega {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) (i j : Fin 3) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).omega i j y = F.omega i j y := by
  ext v
  rw [(F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).omega_apply hy,
    F.omega_apply (hW₀_sub hy), restrict_b]

private lemma restrict_t₁₁ {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).t₁₁ y = F.t₁₁ y := by
  rw [t₁₁_def, t₁₁_def, F.restrict_omega hW_open hW₀_open hW_sub hW₀_sub hmaps hy 0 2, restrict_b]

private lemma restrict_t₁₂ {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).t₁₂ y = F.t₁₂ y := by
  rw [t₁₂_def, t₁₂_def, F.restrict_omega hW_open hW₀_open hW_sub hW₀_sub hmaps hy 0 2, restrict_b]

private lemma restrict_t₂₂ {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).t₂₂ y = F.t₂₂ y := by
  rw [t₂₂_def, t₂₂_def, F.restrict_omega hW_open hW₀_open hW_sub hW₀_sub hmaps hy 1 2, restrict_b]

private lemma restrict_gamma {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) (j : Fin 3) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).gamma j y = F.gamma j y := by
  rw [gamma_def, gamma_def, F.restrict_omega hW_open hW₀_open hW_sub hW₀_sub hmaps hy 0 1,
    restrict_b]

private lemma restrict_alpha {W : Set M} {W₀ : Set M₀}
    (hW_open : IsOpen W) (hW₀_open : IsOpen W₀) (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) {y : M₀} (hy : y ∈ W₀) (j : Fin 2) :
    (F.restrict hW_open hW₀_open hW_sub hW₀_sub hmaps).alpha j y = F.alpha j y := by
  rw [alpha_def, alpha_def, F.restrict_omega hW_open hW₀_open hW_sub hW₀_sub hmaps hy j.castSucc 2,
    restrict_b]

end FrameCoeffs

section JetHelpers

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private noncomputable def curlJet₀
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    (v : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  F.t₁₁ (f x) * inner ℝ (F.bz 0 x) (v x) +
    (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.bz 1 x) (v x)

private noncomputable def curlJet₁
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    (v : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.bz 0 x) (v x) +
    F.t₂₂ (f x) * inner ℝ (F.bz 1 x) (v x)

private lemma contMDiffOn_inner_bz_ext
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) (j : Fin 2) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (F.bz j x) (v x)) U :=
  fun x hx ↦ ContMDiffWithinAt.inner_bundle (IB := I) (F := E)
    (E := fun z : M ↦ TangentSpace I z)
    ((F.isLocalFrameOn_bz.contMDiffOn j) x hx) (hv x hx)

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

private lemma contMDiffOn_curlJet₀ (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (F.curlJet₀ v) U := by
  have hf_cmd : ContMDiffOn I I₀ ∞ f U := hf.contMDiff.contMDiffOn
  have ht11 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.t₁₁ (f x)) U :=
    F.contMDiffOn_t₁₁.comp hf_cmd F.mapsTo
  have ht12 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.t₁₂ (f x)) U :=
    F.contMDiffOn_t₁₂.comp hf_cmd F.mapsTo
  have hg2 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.gamma 2 (f x)) U :=
    (F.contMDiffOn_gamma 2).comp hf_cmd F.mapsTo
  exact (ht11.mul (F.contMDiffOn_inner_bz_ext hv 0)).add
    ((ht12.sub hg2).mul (F.contMDiffOn_inner_bz_ext hv 1))

private lemma contMDiffOn_curlJet₁ (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (F.curlJet₁ v) U := by
  have hf_cmd : ContMDiffOn I I₀ ∞ f U := hf.contMDiff.contMDiffOn
  have ht12 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.t₁₂ (f x)) U :=
    F.contMDiffOn_t₁₂.comp hf_cmd F.mapsTo
  have ht22 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.t₂₂ (f x)) U :=
    F.contMDiffOn_t₂₂.comp hf_cmd F.mapsTo
  have hg2 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ F.gamma 2 (f x)) U :=
    (F.contMDiffOn_gamma 2).comp hf_cmd F.mapsTo
  exact ((ht12.add hg2).mul (F.contMDiffOn_inner_bz_ext hv 0)).add
    (ht22.mul (F.contMDiffOn_inner_bz_ext hv 1))

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma normal_comp_and_tangential_derivs_eq_zero_along
    {W : Set M} (hW_open : IsOpen W) (hW_sub : W ⊆ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} {v : Π z : M, TangentSpace I z}
    (hrel : ∀ z ∈ W, mfderiv I I₀ f z (v z) = u (f z))
    {x : M} (hx : x ∈ W) (hu : MDiffAt (T% u) (f x)) :
    inner ℝ (F.b 2 (f x)) (u (f x)) = 0 ∧
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) = 0 ∧
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) = 0 := by
  have hxU : x ∈ U := hW_sub hx
  have hy := F.mapsTo hxU
  have hu3 : ∀ z ∈ W, inner ℝ (F.b 2 (f z)) (u (f z)) = 0 := fun z hz ↦ by
    rw [← hrel z hz, F.b2_inner_mfderiv (hW_sub hz)]
  have htan (j : Fin 2) :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b j.castSucc (f x)) = 0 := by
    have hmd_u3 : MDiffAt (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) :=
      MDifferentiableAt.inner_bundle (IB := I₀) (F := E₀)
        (E := fun y : M₀ ↦ TangentSpace I₀ y) (b := id) (F.b_mdifferentiableAt hy 2) hu
    have hev : ((fun z ↦ inner ℝ (F.b 2 z) (u z)) ∘ f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hW_open.mem_nhds hx] with z hz
      exact hu3 z hz
    rw [← F.tangent_adapted x hxU j,
      ← mvfderiv_comp_apply x hmd_u3 (hf.mdifferentiableAt (by simp) x) (F.bz j x),
      hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  exact ⟨hu3 x hx, htan 0, htan 1⟩

end JetHelpers

end FrameHelpers

section CurlExtensions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

omit [FiniteDimensional ℝ E₀] [I₀.Boundaryless] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] [T2Space M₀] in
private lemma mvfderiv_eq_of_eqOn_open_ext
    {s : Set M₀} (hs : IsOpen s) {g₁ g₂ : M₀ → ℝ} (heq : ∀ z ∈ s, g₁ z = g₂ z)
    {y : M₀} (hy : y ∈ s) (w : TangentSpace I₀ y) :
    mvfderiv I₀ g₁ y w = mvfderiv I₀ g₂ y w := by
  have hev : g₁ =ᶠ[𝓝 y] g₂ := by
    filter_upwards [hs.mem_nhds hy] with z hz using heq z hz
  rw [hev.mvfderiv_eq]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
private lemma exists_extension_from_tangential_and_transverse_ode_ext
    {W₁ : Set M} {W₀₁ : Set M₀} (hW₁_open : IsOpen W₁) (hW₀₁_open : IsOpen W₀₁)
    (hW₁_sub : W₁ ⊆ U) (hW₀₁_sub : W₀₁ ⊆ U₀) (hmaps₁ : Set.MapsTo f W₁ W₀₁)
    {x₀ : M} (hx₀ : x₀ ∈ W₁) (hf : IsIsometricImmersion I I₀ ∞ f)
    {Z : Π y : M₀, TangentSpace I₀ y} (hZ : CMDiff[W₀₁] ∞ (T% Z))
    (hZ_trans : Z (f x₀) ∉ LinearMap.range (mfderiv I I₀ f x₀).toLinearMap)
    {v : Π x : M, TangentSpace I x}
    {u₁ u₂ C_amb F_amb : M₀ → ℝ}
    (hu₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ u₁ W₀₁) (hu₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ u₂ W₀₁)
    (hC : ContMDiffOn I₀ 𝓘(ℝ) ∞ C_amb W₀₁) (hF : ContMDiffOn I₀ 𝓘(ℝ) ∞ F_amb W₀₁)
    (hu₁_val : ∀ x ∈ W₁, u₁ (f x) = inner ℝ (F.bz 0 x) (v x))
    (hu₂_val : ∀ x ∈ W₁, u₂ (f x) = inner ℝ (F.bz 1 x) (v x)) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ W₁ ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ W₀₁ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ y ∈ W₀', inner ℝ (F.b 0 y) (u y) = u₁ y) ∧
      (∀ y ∈ W₀', inner ℝ (F.b 1 y) (u y) = u₂ y) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ y ∈ W₀',
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (Z y) -
          C_amb y * inner ℝ (F.b 2 y) (u y) = F_amb y) := by
  let F₁ := F.restrict hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub hmaps₁
  obtain ⟨B⟩ := F₁.exists_transverse_flowbox hx₀ hf hZ hZ_trans
  let C_box : E × ℝ → ℝ := fun p ↦ C_amb (B.fromCoord p)
  let G_box : E × ℝ → ℝ := fun p ↦ F_amb (B.fromCoord p)
  have hmaps_W₀₁ : Set.MapsTo B.fromCoord (B.V_E ×ˢ Ioo (-B.ε) B.ε) W₀₁ :=
    B.mapsTo_fromCoord.mono_right B.W₀_sub
  have hC_box : ContDiffOn ℝ ∞ C_box (B.V_E ×ˢ Ioo (-B.ε) B.ε) :=
    (hC.comp B.contMDiffOn_fromCoord hmaps_W₀₁).contDiffOn
  have hG_box : ContDiffOn ℝ ∞ G_box (B.V_E ×ˢ Ioo (-B.ε) B.ε) :=
    (hF.comp B.contMDiffOn_fromCoord hmaps_W₀₁).contDiffOn
  let H₃_box : E × ℝ → ℝ := linearODESol C_box G_box
  have hH₃_box : ContDiffOn ℝ ∞ H₃_box (B.V_E ×ˢ Ioo (-B.ε) B.ε) :=
    contDiffOn_linearODESol B.isOpen_VE hC_box hG_box
  let u₃_raw : M₀ → ℝ := fun y ↦ H₃_box (B.toCoord y)
  have hu₃_raw_cmd : ContMDiffOn I₀ 𝓘(ℝ) ∞ u₃_raw B.W₀ :=
    B.contMDiffOn_pullback hH₃_box
  obtain ⟨χ, W₀', hχ_cmd, hχ_supp, hW₀'_open, hy₀_W₀', hW₀'_sub, hχ_one⟩ :=
    exists_smooth_cutoff_eq_one_nhds I₀ B.isOpen_W₀ B.mem_W₀
  let u_raw : Π y : M₀, TangentSpace I₀ y :=
    fun y ↦ u₁ y • F.b 0 y + u₂ y • F.b 1 y + u₃_raw y • F.b 2 y
  have hBW₀_sub_U₀ : B.W₀ ⊆ U₀ := B.W₀_sub.trans hW₀₁_sub
  have hu_raw_cmd : CMDiff[B.W₀] ∞ (T% u_raw) := by
    have h0 : CMDiff[B.W₀] ∞ (T% fun y ↦ u₁ y • F.b 0 y) :=
      (hu₁.mono B.W₀_sub).smul_section ((F.isLocalFrameOn_b.contMDiffOn 0).mono hBW₀_sub_U₀)
    have h1 : CMDiff[B.W₀] ∞ (T% fun y ↦ u₂ y • F.b 1 y) :=
      (hu₂.mono B.W₀_sub).smul_section ((F.isLocalFrameOn_b.contMDiffOn 1).mono hBW₀_sub_U₀)
    have h2 : CMDiff[B.W₀] ∞ (T% fun y ↦ u₃_raw y • F.b 2 y) :=
      hu₃_raw_cmd.smul_section ((F.isLocalFrameOn_b.contMDiffOn 2).mono hBW₀_sub_U₀)
    exact (h0.add_section h1).add_section h2
  let u : Π y : M₀, TangentSpace I₀ y := χ • u_raw
  have hu_cmd : CMDiff ∞ (T% u) :=
    hχ_cmd.contMDiffOn.smul_section_of_tsupport B.isOpen_W₀ hχ_supp hu_raw_cmd
  have hu_on_W₀' (y : M₀) (hy : y ∈ W₀') : u y = u_raw y := by
    change χ y • u_raw y = u_raw y
    rw [hχ_one y hy, one_smul]
  have hu_comp0 (y : M₀) (hy : y ∈ W₀') : inner ℝ (F.b 0 y) (u y) = u₁ y := by
    have hyU₀ : y ∈ U₀ := hBW₀_sub_U₀ (hW₀'_sub hy)
    rw [hu_on_W₀' y hy]
    simp only [u_raw, inner_add_right, real_inner_smul_right,
      F.b_inner hyU₀ 0 0, F.b_inner hyU₀ 0 1, F.b_inner hyU₀ 0 2]
    ring_nf; simp
  have hu_comp1 (y : M₀) (hy : y ∈ W₀') : inner ℝ (F.b 1 y) (u y) = u₂ y := by
    have hyU₀ : y ∈ U₀ := hBW₀_sub_U₀ (hW₀'_sub hy)
    rw [hu_on_W₀' y hy]
    simp only [u_raw, inner_add_right, real_inner_smul_right,
      F.b_inner hyU₀ 1 0, F.b_inner hyU₀ 1 1, F.b_inner hyU₀ 1 2]
    ring_nf; simp
  have hu_comp2 (y : M₀) (hy : y ∈ W₀') : inner ℝ (F.b 2 y) (u y) = u₃_raw y := by
    have hyU₀ : y ∈ U₀ := hBW₀_sub_U₀ (hW₀'_sub hy)
    rw [hu_on_W₀' y hy]
    simp only [u_raw, inner_add_right, real_inner_smul_right,
      F.b_inner hyU₀ 2 0, F.b_inner hyU₀ 2 1, F.b_inner hyU₀ 2 2]
    ring_nf; simp
  let W : Set M := B.V_M ∩ f ⁻¹' W₀'
  have hW_open : IsOpen W :=
    B.isOpen_VM.inter (hW₀'_open.preimage hf.contMDiff.continuous)
  refine ⟨W, W₀', u, hW_open, ⟨B.mem_VM, hy₀_W₀'⟩, inter_subset_left.trans B.VM_sub,
    hW₀'_open, hy₀_W₀', hW₀'_sub.trans B.W₀_sub, fun _ hx ↦ hx.2,
    hu_cmd, hu_comp0, hu_comp1, ?_, ?_⟩
  · intro x hx
    have hxW₁ : x ∈ W₁ := B.VM_sub hx.1
    have hxU : x ∈ U := hW₁_sub hxW₁
    have hu₃_fx : u₃_raw (f x) = 0 := by
      simp only [u₃_raw, H₃_box, B.toCoord_f x hx.1, linearODESol_zero]
    rw [hu_on_W₀' (f x) hx.2]
    simp only [u_raw, hu₃_fx, zero_smul, add_zero, hu₁_val x hxW₁, hu₂_val x hxW₁]
    have hv_eq := F.bz_repr hxU (v x)
    rw [Fin.sum_univ_two] at hv_eq
    conv_lhs => rw [hv_eq]
    rw [map_add, map_smul, map_smul, F.tangent_adapted x hxU 0, F.tangent_adapted x hxU 1]
    rfl
  · intro y hy
    have hyBW₀ : y ∈ B.W₀ := hW₀'_sub hy
    rw [mvfderiv_eq_of_eqOn_open_ext hW₀'_open hu_comp2 hy, hu_comp2 y hy]
    have hp : B.toCoord y ∈ B.V_E ×ˢ Ioo (-B.ε) B.ε := B.mapsTo_toCoord hyBW₀
    have hder := hasDerivAt_linearODESol B.isOpen_VE B.ε_pos hC_box hG_box hp.1 hp.2
    have hmvf : mvfderiv I₀ u₃_raw y (Z y) =
        C_box (B.toCoord y) * u₃_raw y + G_box (B.toCoord y) := by
      refine B.mvfderiv_pullback_eq hH₃_box hyBW₀ ?_
      simpa only [H₃_box, Prod.mk.eta] using hder
    have hC_eq : C_box (B.toCoord y) = C_amb y := by
      dsimp only [C_box]; rw [B.right_inv_box y hyBW₀]
    have hG_eq : G_box (B.toCoord y) = F_amb y := by
      dsimp only [G_box]; rw [B.right_inv_box y hyBW₀]
    rw [hmvf, hC_eq, hG_eq]
    ring

omit [I₀.Boundaryless] [T2Space M₀] in
private lemma curl3D_eq_rot2D_of_jets
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (ho : ∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : ∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y)
    {W : Set M} {W₀' : Set M₀} (hW_open : IsOpen W) (hW₀'_open : IsOpen W₀')
    (hW_sub : W ⊆ U) (hW₀'_sub : W₀' ⊆ U₀) (hmaps : Set.MapsTo f W W₀')
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiff ∞ (T% u))
    {v : Π x : M, TangentSpace I x}
    (hrel : ∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x))
    (hj0 : ∀ x ∈ W,
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) = F.curlJet₀ v x)
    (hj1 : ∀ x ∈ W,
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) = F.curlJet₁ v x) :
    ∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) := by
  intro x hx
  let F' := F.restrict hW_open hW₀'_open hW_sub hW₀'_sub hmaps
  have hfx : f x ∈ W₀' := hmaps hx
  have ho' : riemannianVolumeForm o x = F'.surfVol x :=
    (ho x (hW_sub hx)).trans
      (congrFun (F.restrict_surfVol hW_open hW₀'_open hW_sub hW₀'_sub hmaps) x).symm
  have ho₀' : riemannianVolumeForm o₀ (f x) = F'.ambientVol (f x) :=
    (ho₀ (f x) (hW₀'_sub hfx)).trans
      (congrFun (F.restrict_ambientVol hW_open hW₀'_open hW_sub hW₀'_sub hmaps) (f x)).symm
  have hu0 : inner ℝ (F.b 0 (f x)) (u (f x)) = inner ℝ (F.bz 0 x) (v x) := by
    rw [← hrel x hx, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
      ← F.tangent_adapted x (hW_sub hx) 0, hf.inner_mfderiv]
  have hu1 : inner ℝ (F.b 1 (f x)) (u (f x)) = inner ℝ (F.bz 1 x) (v x) := by
    rw [← hrel x hx, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      ← F.tangent_adapted x (hW_sub hx) 1, hf.inner_mfderiv]
  have hiff := F'.curl3D_eq_rot2D_smul_b2_iff o o₀ hx hf ho' ho₀' hu.contMDiffAt hrel
  dsimp only [F'] at hiff
  rw [restrict_b, F.restrict_t₁₁ hW_open hW₀'_open hW_sub hW₀'_sub hmaps hfx,
    F.restrict_t₁₂ hW_open hW₀'_open hW_sub hW₀'_sub hmaps hfx,
    F.restrict_t₂₂ hW_open hW₀'_open hW_sub hW₀'_sub hmaps hfx,
    F.restrict_gamma hW_open hW₀'_open hW_sub hW₀'_sub hmaps hfx 2, hu0, hu1] at hiff
  exact hiff.mpr ⟨hj0 x hx, hj1 x hx⟩

/-- **Theorem 4.5 (general case, `\label{laajennus}`)**: given an oriented adapted orthonormal
frame `F` on `(U, U₀)` compatible with orientations `o` on `M` and `o₀` on `M₀`, any smooth
intrinsic vector field `v` on `U` admits around any `x₀ ∈ U` a globally smooth ambient extension
`u` on `M₀` satisfying `df(v) = u`, `\mathrm{curl}(u) = \mathrm{rot}(v) b^3`, and
`\mathrm{div}(u) = \mathrm{div}(v)` along an open neighborhood `W ⊆ U` of `x₀`. -/
theorem exists_curl_and_divergence_compatible_extension
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (ho : ∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : ∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
      hu_cmd, hrel, hj0, hj1, hdiv⟩ :=
    F.exists_compatible_extension_with_normal_jets hx₀ hf hv
      (F.contMDiffOn_curlJet₀ hf hv) (F.contMDiffOn_curlJet₁ hf hv)
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
    hu_cmd, hrel, ?_, hdiv⟩
  exact F.curl3D_eq_rot2D_of_jets o o₀ ho ho₀ hW_open hW₀'_open hW_sub hW₀'_sub hmaps hf
    hu_cmd hrel hj0 hj1

/-- **Theorem 4.5 (divergence-free case)**: under the assumptions of
`exists_curl_and_divergence_compatible_extension`, if in addition `v` is divergence-free on `U`
(`\mathrm{div}(v) = 0`), then `u` may be chosen with `\mathrm{div}(u) = 0` throughout an entire
ambient open neighborhood `W₀' ⊆ U₀` of `f x₀` while still satisfying `df(v) = u`,
`\mathrm{curl}(u) = \mathrm{rot}(v) b^3`, and `\mathrm{div}(u) = \mathrm{div}(v)` along `W`. -/
theorem exists_curl_and_divergenceFree_extension
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (ho : ∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : ∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    (hdiv_v : ∀ x ∈ U, divergence I v x = 0) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x)) ∧
      (∀ y ∈ W₀', divergence I₀ u y = 0) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
      hu_cmd, hrel, hj0, hj1, hdiv_u⟩ :=
    F.exists_divergenceFree_extension_with_normal_jets hx₀ hf hv
      (F.contMDiffOn_curlJet₀ hf hv) (F.contMDiffOn_curlJet₁ hf hv)
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
    hu_cmd, hrel, ?_, hdiv_u, fun x hx ↦ ?_⟩
  · exact F.curl3D_eq_rot2D_of_jets o o₀ ho ho₀ hW_open hW₀'_open hW_sub hW₀'_sub hmaps hf
      hu_cmd hrel hj0 hj1
  · rw [hdiv_u (f x) (hmaps hx), hdiv_v x (hW_sub hx)]

omit [I₀.Boundaryless] [T2Space M₀] in
/-- **Remark after Theorem 4.5 (`laplace.tex`, line 530, characterization)**: along `W ⊆ U`,
adding any first-order tangential differential operators
`C_j(h) = c_{j,0} h + c_{j,1} b^1(h) + c_{j,2} b^2(h)` acting on `u^3` to the three equations of
`\label{laajennus}` leaves the characterization of `\mathrm{curl}(u) = \mathrm{rot}(v) b^3` and
`\mathrm{div}(u) = \mathrm{div}(v)` unchanged, because `u^3|_W = 0` implies `C_j(u^3)|_W = 0`. -/
theorem curl3D_and_divergence_eq_iff_with_tangential_ops
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {W : Set M} (hW_open : IsOpen W) (hW_sub : W ⊆ U)
    {x : M} (hx : x ∈ W) (hf : IsIsometricImmersion I I₀ ∞ f)
    (ho : riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : riemannianVolumeForm o₀ (f x) = F.ambientVol (f x))
    (c₀ c₁ c₂ : Fin 3 → M₀ → ℝ)
    {u : Π y : M₀, TangentSpace I₀ y} (hu : CMDiffAt ∞ (T% u) (f x))
    {v : Π z : M, TangentSpace I z} (hv : MDiffAt (T% v) x)
    (hrel : ∀ z ∈ W, mfderiv I I₀ f z (v z) = u (f z)) :
    (curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) ∧
        divergence I₀ u (f x) = divergence I v x) ↔
      mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) +
            c₀ 0 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
            c₁ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
            c₂ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) =
          (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) +
            c₀ 1 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
            c₁ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
            c₂ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) ∧
        mvfderiv I₀ (fun y ↦ inner ℝ (F.b 2 y) (u y)) (f x) (F.b 2 (f x)) =
          F.alpha 0 (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.alpha 1 (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) +
            c₀ 2 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
            c₁ 2 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
            c₂ 2 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) := by
  have hmaps : Set.MapsTo f W U₀ := fun _ hz ↦ F.mapsTo (hW_sub hz)
  let F' := F.restrict hW_open F.isOpen_cod hW_sub subset_rfl hmaps
  have hu_md : MDiffAt (T% u) (f x) := hu.mdifferentiableAt (by simp)
  obtain ⟨hu3, hdu3_0, hdu3_1⟩ :=
    F.normal_comp_and_tangential_derivs_eq_zero_along hW_open hW_sub hf hrel hx hu_md
  have ho' : riemannianVolumeForm o x = F'.surfVol x :=
    ho.trans
      (congrFun (F.restrict_surfVol hW_open F.isOpen_cod hW_sub subset_rfl hmaps) x).symm
  have ho₀' : riemannianVolumeForm o₀ (f x) = F'.ambientVol (f x) :=
    ho₀.trans
      (congrFun (F.restrict_ambientVol hW_open F.isOpen_cod hW_sub subset_rfl hmaps) (f x)).symm
  have hiff := F'.curl3D_and_divergence_eq_iff o o₀ hx hf ho' ho₀' hu hv hrel
  have hfx := F.mapsTo (hW_sub hx)
  dsimp only [F'] at hiff
  rw [restrict_b, F.restrict_t₁₁ hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx,
    F.restrict_t₁₂ hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx,
    F.restrict_t₂₂ hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx,
    F.restrict_gamma hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx 2,
    F.restrict_alpha hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx 0,
    F.restrict_alpha hW_open F.isOpen_cod hW_sub subset_rfl hmaps hfx 1] at hiff
  rw [hiff, hu3, hdu3_0, hdu3_1]
  simp only [mul_zero, add_zero]

/-- **Remark after Theorem 4.5 (`laplace.tex`, line 530, existence)**: for any tangential
differential operators `C_j(h) = c_{j,0} h + c_{j,1} b^1(h) + c_{j,2} b^2(h)` with `C_2` smooth
on `U₀`, solving `b^3(u^3) = α₁ u^1 + α₂ u^2 + C_2(u^3)` on an ambient neighborhood `W₀'` around
`f x₀` while prescribing the curl-compatible normal derivatives of `u^1, u^2` along `M` yields a
smooth extension `u` satisfying the `C_2`-modified normal equation throughout `W₀'`, all three
`C_j`-modified equations along `W`, and both `\mathrm{curl}(u) = \mathrm{rot}(v) b^3` and
`\mathrm{div}(u) = \mathrm{div}(v)` along `W`. -/
theorem exists_curl_and_divergence_extension_with_tangential_ops
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (ho : ∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : ∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    (c₀ c₁ c₂ : Fin 3 → M₀ → ℝ)
    (hc₀ : ContMDiffOn I₀ 𝓘(ℝ) ∞ (c₀ 2) U₀) (hc₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ (c₁ 2) U₀)
    (hc₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ (c₂ 2) U₀) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ y ∈ W₀',
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) =
          F.alpha 0 y * inner ℝ (F.b 0 y) (u y) +
            F.alpha 1 y * inner ℝ (F.b 1 y) (u y) +
            c₀ 2 y * inner ℝ (F.b 2 y) (u y) +
            c₁ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) +
            c₂ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y)) ∧
      (∀ x ∈ W,
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) =
          F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) +
            c₀ 0 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
            c₁ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
            c₂ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x))) ∧
      (∀ x ∈ W,
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) =
          (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
            F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) +
            c₀ 1 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
            c₁ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
            c₂ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x))) ∧
      (∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  let Z : Π y : M₀, TangentSpace I₀ y :=
    fun y ↦ F.b 2 y - c₁ 2 y • F.b 0 y - c₂ 2 y • F.b 1 y
  have hZ_cmd : CMDiff[U₀] ∞ (T% Z) := by
    have hb2 := F.isLocalFrameOn_b.contMDiffOn 2
    have hb0 := hc₁.smul_section (F.isLocalFrameOn_b.contMDiffOn 0)
    have hb1 := hc₂.smul_section (F.isLocalFrameOn_b.contMDiffOn 1)
    exact (hb2.sub_section hb0).sub_section hb1
  obtain ⟨W₁, W₀₁, u₁, u₂, hW₁_open, hx₀_W₁, hW₁_sub, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hmaps₁,
      hu₁_cmd, hu₂_cmd, hu₁_val, hu₂_val, hu₁_jet, hu₂_jet⟩ :=
    F.exists_tangential_normal_jet_functions hx₀ hf hv
      (F.contMDiffOn_curlJet₀ hf hv) (F.contMDiffOn_curlJet₁ hf hv)
  have hZ_trans : Z (f x₀) ∉ LinearMap.range (mfderiv I I₀ f x₀).toLinearMap := by
    rintro ⟨w, hw⟩
    change mfderiv I I₀ f x₀ w = Z (f x₀) at hw
    have hy₀ : f x₀ ∈ U₀ := F.mapsTo hx₀
    have hinner := congrArg (inner ℝ (F.b 2 (f x₀))) hw
    rw [F.b2_inner_mfderiv hx₀ w] at hinner
    simp only [Z, inner_sub_right, real_inner_smul_right,
      F.b_inner hy₀ 2 2, F.b_inner hy₀ 2 0, F.b_inner hy₀ 2 1] at hinner
    norm_num at hinner
  let F_amb : M₀ → ℝ := fun y ↦ F.alpha 0 y * u₁ y + F.alpha 1 y * u₂ y
  have hF_amb : ContMDiffOn I₀ 𝓘(ℝ) ∞ F_amb W₀₁ :=
    (((F.contMDiffOn_alpha 0).mono hW₀₁_sub).mul hu₁_cmd.contMDiffOn).add
      (((F.contMDiffOn_alpha 1).mono hW₀₁_sub).mul hu₂_cmd.contMDiffOn)
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_W₁, hW₀'_open, hy₀_W₀', hW₀'_sub_W₀₁, hmaps,
      hu_cmd, hu0_eq, hu1_eq, hrel, hode⟩ :=
    F.exists_extension_from_tangential_and_transverse_ode_ext hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub
      hmaps₁ hx₀_W₁ hf (hZ_cmd.mono hW₀₁_sub) hZ_trans hu₁_cmd.contMDiffOn hu₂_cmd.contMDiffOn
      (hc₀.mono hW₀₁_sub) hF_amb hu₁_val hu₂_val
  have hW_sub_U : W ⊆ U := hW_sub_W₁.trans hW₁_sub
  have hW₀'_sub_U₀ : W₀' ⊆ U₀ := hW₀'_sub_W₀₁.trans hW₀₁_sub
  have hpde (y : M₀) (hy : y ∈ W₀') :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) =
        F.alpha 0 y * inner ℝ (F.b 0 y) (u y) +
          F.alpha 1 y * inner ℝ (F.b 1 y) (u y) +
          c₀ 2 y * inner ℝ (F.b 2 y) (u y) +
          c₁ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) +
          c₂ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y) := by
    have hZ_lin : mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (Z y) =
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
          c₁ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) -
          c₂ 2 y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y) := by
      simp only [Z, map_sub, map_smul, smul_eq_mul]
    have hode_y := hode y hy
    dsimp only [F_amb] at hode_y
    rw [hZ_lin, ← hu0_eq y hy, ← hu1_eq y hy] at hode_y
    linarith
  have hj0 (x : M) (hx : x ∈ W) :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) = F.curlJet₀ v x := by
    have hev : (fun y ↦ inner ℝ (F.b 0 y) (u y)) =ᶠ[𝓝 (f x)] u₁ := by
      filter_upwards [hW₀'_open.mem_nhds (hmaps hx)] with y hy
      exact hu0_eq y hy
    rw [hev.mvfderiv_eq]
    exact hu₁_jet x (hW_sub_W₁ hx)
  have hj1 (x : M) (hx : x ∈ W) :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) = F.curlJet₁ v x := by
    have hev : (fun y ↦ inner ℝ (F.b 1 y) (u y)) =ᶠ[𝓝 (f x)] u₂ := by
      filter_upwards [hW₀'_open.mem_nhds (hmaps hx)] with y hy
      exact hu1_eq y hy
    rw [hev.mvfderiv_eq]
    exact hu₂_jet x (hW_sub_W₁ hx)
  have hcurl : ∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • F.b 2 (f x) :=
    F.curl3D_eq_rot2D_of_jets o o₀ ho ho₀ hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps hf
      hu_cmd hrel hj0 hj1
  have hdiv : ∀ x ∈ W, divergence I₀ u (f x) = divergence I v x := by
    intro x hx
    have hfx_W₀' : f x ∈ W₀' := hmaps hx
    have hv_md : MDiffAt (T% v) x :=
      (hv.contMDiffAt (F.isOpen_dom.mem_nhds (hW_sub_U hx))).mdifferentiableAt (by simp)
    have hu_md : MDiffAt (T% u) (f x) := (hu_cmd (f x)).mdifferentiableAt (by simp)
    obtain ⟨hu3, hdu3_0, hdu3_1⟩ :=
      F.normal_comp_and_tangential_derivs_eq_zero_along hW_open hW_sub_U hf hrel hx hu_md
    let F' := F.restrict hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps
    have hiff := F'.divergence_eq_intrinsic_iff hx hf hu_md hv_md hrel
    rw [hiff, restrict_b, F.restrict_alpha hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps hfx_W₀' 0,
      F.restrict_alpha hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps hfx_W₀' 1,
      hpde (f x) hfx_W₀', hu3, hdu3_0, hdu3_1]
    ring
  have hjet0_op : ∀ x ∈ W,
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 0 z) (u z)) (f x) (F.b 2 (f x)) =
        F.t₁₁ (f x) * inner ℝ (F.b 0 (f x)) (u (f x)) +
          (F.t₁₂ (f x) - F.gamma 2 (f x)) * inner ℝ (F.b 1 (f x)) (u (f x)) +
          c₀ 0 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
          c₁ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
          c₂ 0 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) := by
    intro x hx
    have hu_md : MDiffAt (T% u) (f x) := (hu_cmd (f x)).mdifferentiableAt (by simp)
    obtain ⟨hu3, hdu3_0, hdu3_1⟩ :=
      F.normal_comp_and_tangential_derivs_eq_zero_along hW_open hW_sub_U hf hrel hx hu_md
    have hu0 : inner ℝ (F.b 0 (f x)) (u (f x)) = inner ℝ (F.bz 0 x) (v x) := by
      rw [← hrel x hx, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        ← F.tangent_adapted x (hW_sub_U hx) 0, hf.inner_mfderiv]
    have hu1 : inner ℝ (F.b 1 (f x)) (u (f x)) = inner ℝ (F.bz 1 x) (v x) := by
      rw [← hrel x hx, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        ← F.tangent_adapted x (hW_sub_U hx) 1, hf.inner_mfderiv]
    rw [hj0 x hx, curlJet₀, hu0, hu1, hu3, hdu3_0, hdu3_1]
    ring
  have hjet1_op : ∀ x ∈ W,
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 1 z) (u z)) (f x) (F.b 2 (f x)) =
        (F.t₁₂ (f x) + F.gamma 2 (f x)) * inner ℝ (F.b 0 (f x)) (u (f x)) +
          F.t₂₂ (f x) * inner ℝ (F.b 1 (f x)) (u (f x)) +
          c₀ 1 (f x) * inner ℝ (F.b 2 (f x)) (u (f x)) +
          c₁ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 0 (f x)) +
          c₂ 1 (f x) * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b 1 (f x)) := by
    intro x hx
    have hu_md : MDiffAt (T% u) (f x) := (hu_cmd (f x)).mdifferentiableAt (by simp)
    obtain ⟨hu3, hdu3_0, hdu3_1⟩ :=
      F.normal_comp_and_tangential_derivs_eq_zero_along hW_open hW_sub_U hf hrel hx hu_md
    have hu0 : inner ℝ (F.b 0 (f x)) (u (f x)) = inner ℝ (F.bz 0 x) (v x) := by
      rw [← hrel x hx, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        ← F.tangent_adapted x (hW_sub_U hx) 0, hf.inner_mfderiv]
    have hu1 : inner ℝ (F.b 1 (f x)) (u (f x)) = inner ℝ (F.bz 1 x) (v x) := by
      rw [← hrel x hx, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        ← F.tangent_adapted x (hW_sub_U hx) 1, hf.inner_mfderiv]
    rw [hj1 x hx, curlJet₁, hu0, hu1, hu3, hdu3_0, hdu3_1]
    ring
  exact ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_U, hW₀'_open, hy₀_W₀', hW₀'_sub_U₀, hmaps,
    hu_cmd, hrel, hpde, hjet0_op, hjet1_op, hcurl, hdiv⟩

end CurlExtensions

end AdaptedOrthonormalFrameOn

/-! ### 2. Positively Oriented Adapted Frames and Frame-Free Theorem 4.5 -/

section FrameFreeCurlExtensions

section FrameFlips

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]

private def swapTangentFrame {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) :
    AdaptedOrthonormalFrameOn I I₀ f U U₀ :=
  let σ₃ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let b' : Fin 3 → Π y : M₀, TangentSpace I₀ y := fun i ↦ F.b (σ₃ i)
  let bz' : Fin 2 → Π x : M, TangentSpace I x := fun i ↦ F.bz (σ₂ i)
  have hb'_orth : ∀ y ∈ U₀, Orthonormal ℝ (fun i ↦ b' i y) := fun y hy ↦
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa only [σ₃.injective.eq_iff] using F.b_inner hy (σ₃ i) (σ₃ j)
  have hbz'_orth : ∀ x ∈ U, Orthonormal ℝ (fun i ↦ bz' i x) := fun x hx ↦
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa only [σ₂.injective.eq_iff] using F.bz_inner hx (σ₂ i) (σ₂ j)
  { dim_eq := F.dim_eq
    dim₀_eq := F.dim₀_eq
    isOpen_dom := F.isOpen_dom
    isOpen_cod := F.isOpen_cod
    mapsTo := F.mapsTo
    b := b'
    isLocalFrameOn_b :=
      { linearIndependent := fun {y} hy ↦ (hb'_orth y hy).linearIndependent
        generating := fun {y} hy ↦ by
          have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I₀ y) := by
            rw [Fintype.card_fin]
            change 3 = Module.finrank ℝ E₀
            exact F.dim₀_eq.symm
          have hspan := (basisOfOrthonormalOfCardEqFinrank (hb'_orth y hy) hcard).span_eq
          rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
          exact hspan.ge
        contMDiffOn := fun i ↦ F.isLocalFrameOn_b.contMDiffOn (σ₃ i) }
    orthonormal_b := hb'_orth
    bz := bz'
    isLocalFrameOn_bz :=
      { linearIndependent := fun {x} hx ↦ (hbz'_orth x hx).linearIndependent
        generating := fun {x} hx ↦ by
          have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I x) := by
            rw [Fintype.card_fin]
            change 2 = Module.finrank ℝ E
            exact F.dim_eq.symm
          have hspan := (basisOfOrthonormalOfCardEqFinrank (hbz'_orth x hx) hcard).span_eq
          rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
          exact hspan.ge
        contMDiffOn := fun i ↦ F.isLocalFrameOn_bz.contMDiffOn (σ₂ i) }
    orthonormal_bz := hbz'_orth
    tangent_adapted := fun x hx i ↦ by
      have hcast : σ₃ i.castSucc = (σ₂ i).castSucc := by fin_cases i <;> rfl
      dsimp only [b', bz']
      rw [hcast]
      exact F.tangent_adapted x hx (σ₂ i) }

private lemma swapTangentFrame_surfVol {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) (x : M) :
    (swapTangentFrame F).surfVol x = -F.surfVol x := by
  rw [(swapTangentFrame F).surfVol_eq_wedge, F.surfVol_eq_wedge]
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.neg_apply, hv, RoughForm.wedge_apply_one_one,
    RoughForm.wedge_apply_one_one]
  have hbz0 : (swapTangentFrame F).bz 0 x = F.bz 1 x := rfl
  have hbz1 : (swapTangentFrame F).bz 1 x = F.bz 0 x := rfl
  simp only [AdaptedOrthonormalFrameOn.thetaz_apply, Matrix.cons_val_zero, hbz0, hbz1]
  ring

private def flipNormalFrame {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) :
    AdaptedOrthonormalFrameOn I I₀ f U U₀ :=
  let b' : Fin 3 → Π y : M₀, TangentSpace I₀ y := ![F.b 0, F.b 1, fun y ↦ -F.b 2 y]
  have hb'_orth : ∀ y ∈ U₀, Orthonormal ℝ (fun i ↦ b' i y) := fun y hy ↦ by
    have hb'_eq : ∀ i : Fin 3, b' i y = (if i = 2 then (-1 : ℝ) else 1) • F.b i y := by
      rintro ⟨_ | _ | _ | n, hi⟩
      · exact (one_smul ℝ _).symm
      · exact (one_smul ℝ _).symm
      · exact (neg_one_smul ℝ _).symm
      · omega
    refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
    · dsimp only
      rw [hb'_eq i, norm_smul, (F.orthonormal_b y hy).1 i]
      split_ifs <;> norm_num
    · dsimp only
      rw [hb'_eq i, hb'_eq j, real_inner_smul_left, real_inner_smul_right,
        (F.orthonormal_b y hy).2 hij, mul_zero, mul_zero]
  { dim_eq := F.dim_eq
    dim₀_eq := F.dim₀_eq
    isOpen_dom := F.isOpen_dom
    isOpen_cod := F.isOpen_cod
    mapsTo := F.mapsTo
    b := b'
    isLocalFrameOn_b :=
      { linearIndependent := fun {y} hy ↦ (hb'_orth y hy).linearIndependent
        generating := fun {y} hy ↦ by
          have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace I₀ y) := by
            rw [Fintype.card_fin]
            change 3 = Module.finrank ℝ E₀
            exact F.dim₀_eq.symm
          have hspan := (basisOfOrthonormalOfCardEqFinrank (hb'_orth y hy) hcard).span_eq
          rw [coe_basisOfOrthonormalOfCardEqFinrank] at hspan
          exact hspan.ge
        contMDiffOn := fun i ↦ by
          fin_cases i
          · exact F.isLocalFrameOn_b.contMDiffOn 0
          · exact F.isLocalFrameOn_b.contMDiffOn 1
          · exact ((contMDiffOn_const (c := (-1 : ℝ))).smul_section
              (F.isLocalFrameOn_b.contMDiffOn 2)).congr fun y _ ↦
                congrArg _ (neg_one_smul ℝ (F.b 2 y)).symm }
    orthonormal_b := hb'_orth
    bz := F.bz
    isLocalFrameOn_bz := F.isLocalFrameOn_bz
    orthonormal_bz := F.orthonormal_bz
    tangent_adapted := fun x hx i ↦ by
      fin_cases i
      · exact F.tangent_adapted x hx 0
      · exact F.tangent_adapted x hx 1 }

private lemma flipNormalFrame_surfVol {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) :
    (flipNormalFrame F).surfVol = F.surfVol := by
  rw [AdaptedOrthonormalFrameOn.surfVol_def, AdaptedOrthonormalFrameOn.surfVol_def]
  ext x v
  rw [RoughForm.wedgeFamily_apply, RoughForm.wedgeFamily_apply]
  have hbz : (flipNormalFrame F).bz = F.bz := rfl
  simp only [AdaptedOrthonormalFrameOn.thetaz_apply, hbz]

private lemma flipNormalFrame_ambientVol {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) (y : M₀) :
    (flipNormalFrame F).ambientVol y = -F.ambientVol y := by
  ext v
  rw [ContinuousAlternatingMap.neg_apply, AdaptedOrthonormalFrameOn.ambientVol_def,
    AdaptedOrthonormalFrameOn.ambientVol_def, RoughForm.wedgeFamily_apply,
    RoughForm.wedgeFamily_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, AdaptedOrthonormalFrameOn.theta_apply, Matrix.cons_val_zero]
  have hb0 : (flipNormalFrame F).b 0 y = F.b 0 y := rfl
  have hb1 : (flipNormalFrame F).b 1 y = F.b 1 y := rfl
  have hb2 : (flipNormalFrame F).b 2 y = -F.b 2 y := rfl
  rw [hb0, hb1, hb2]
  simp only [inner_neg_left]
  ring

end FrameFlips

section OrientedFrameExistence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] in
private lemma exists_surfVol_eq_nhds {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) (o : Manifold.Orientation I M (Fin 2))
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ∃ (W : Set M) (F₁ : AdaptedOrthonormalFrameOn I I₀ f W U₀),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧ ∀ x ∈ W, riemannianVolumeForm o x = F₁.surfVol x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hsm : IsSmoothForm I ∞ (riemannianVolumeForm o) := isSmoothForm_riemannianVolumeForm o
  let φ : SmoothForm I M ℝ 2 := ⟨riemannianVolumeForm o, hsm.mem_smoothBundleForms⟩
  have hcont_at (F' : AdaptedOrthonormalFrameOn I I₀ f U U₀) :
      ContinuousAt (fun x ↦ riemannianVolumeForm o x (fun i ↦ F'.bz i x)) x₀ :=
    (φ.mdifferentiableAt_apply_vectorField (fun i ↦ F'.bz_mdifferentiableAt hx₀ i)).continuousAt
  have shrink (F' : AdaptedOrthonormalFrameOn I I₀ f U U₀)
      (h0 : riemannianVolumeForm o x₀ = F'.surfVol x₀) :
      ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
        ∀ x ∈ W, riemannianVolumeForm o x = F'.surfVol x := by
    have hval : riemannianVolumeForm o x₀ (fun i ↦ F'.bz i x₀) = 1 := by
      rw [h0, F'.surfVol_apply_bz hx₀]
    have hnhds : (fun x ↦ riemannianVolumeForm o x (fun i ↦ F'.bz i x)) ⁻¹' Ioi 0 ∈ 𝓝 x₀ :=
      (hcont_at F').preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨V, hV_sub, hV_open, hx₀_V⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨U ∩ V, F'.isOpen_dom.inter hV_open, ⟨hx₀, hx₀_V⟩, inter_subset_left, fun x hx ↦ ?_⟩
    rcases F'.riemannianVolumeForm_eq_surfVol_or_neg o hx.1 with heq | hneg
    · exact heq
    · exfalso
      have hpos : 0 < riemannianVolumeForm o x (fun i ↦ F'.bz i x) := hV_sub hx.2
      rw [hneg, ContinuousAlternatingMap.neg_apply, F'.surfVol_apply_bz hx.1] at hpos
      linarith
  rcases F.riemannianVolumeForm_eq_surfVol_or_neg o hx₀ with hpos | hneg
  · obtain ⟨W, hW_open, hx₀_W, hW_sub, hsurf⟩ := shrink F hpos
    have hmaps : Set.MapsTo f W U₀ := fun _ hx ↦ F.mapsTo (hW_sub hx)
    refine ⟨W, F.restrict hW_open F.isOpen_cod hW_sub subset_rfl hmaps,
      hW_open, hx₀_W, hW_sub, fun x hx ↦ ?_⟩
    rw [congrFun (F.restrict_surfVol hW_open F.isOpen_cod hW_sub subset_rfl hmaps) x]
    exact hsurf x hx
  · have hpos' : riemannianVolumeForm o x₀ = (swapTangentFrame F).surfVol x₀ := by
      rw [swapTangentFrame_surfVol, hneg]
    obtain ⟨W, hW_open, hx₀_W, hW_sub, hsurf⟩ := shrink (swapTangentFrame F) hpos'
    have hmaps : Set.MapsTo f W U₀ := fun _ hx ↦ F.mapsTo (hW_sub hx)
    refine ⟨W, (swapTangentFrame F).restrict hW_open F.isOpen_cod hW_sub subset_rfl hmaps,
      hW_open, hx₀_W, hW_sub, fun x hx ↦ ?_⟩
    rw [congrFun ((swapTangentFrame F).restrict_surfVol
      hW_open F.isOpen_cod hW_sub subset_rfl hmaps) x]
    exact hsurf x hx

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_ambientVol_eq_nhds {f : M → M₀} {W : Set M} {U₀ : Set M₀}
    (F₁ : AdaptedOrthonormalFrameOn I I₀ f W U₀) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (hf : IsIsometricImmersion I I₀ ∞ f) {x₀ : M} (hx₀ : x₀ ∈ W) :
    ∃ (W' : Set M) (W₀ : Set M₀) (F₂ : AdaptedOrthonormalFrameOn I I₀ f W' W₀),
      IsOpen W' ∧ x₀ ∈ W' ∧ W' ⊆ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W' W₀ ∧
      F₂.surfVol = F₁.surfVol ∧ ∀ y ∈ W₀, riemannianVolumeForm o₀ y = F₂.ambientVol y := by
  let _ : IsManifold I₀ (∞ + 1) M₀ := by simpa using (inferInstance : IsManifold I₀ ∞ M₀)
  have hsm : IsSmoothForm I₀ ∞ (riemannianVolumeForm o₀) := isSmoothForm_riemannianVolumeForm o₀
  let φ : SmoothForm I₀ M₀ ℝ 3 := ⟨riemannianVolumeForm o₀, hsm.mem_smoothBundleForms⟩
  have hy₀ : f x₀ ∈ U₀ := F₁.mapsTo hx₀
  have hcont_at (F' : AdaptedOrthonormalFrameOn I I₀ f W U₀) :
      ContinuousAt (fun y ↦ riemannianVolumeForm o₀ y (fun i ↦ F'.b i y)) (f x₀) :=
    (φ.mdifferentiableAt_apply_vectorField (fun i ↦ F'.b_mdifferentiableAt hy₀ i)).continuousAt
  have shrink (F' : AdaptedOrthonormalFrameOn I I₀ f W U₀)
      (hsurf : F'.surfVol = F₁.surfVol)
      (h0 : riemannianVolumeForm o₀ (f x₀) = F'.ambientVol (f x₀)) :
      ∃ (W' : Set M) (W₀ : Set M₀) (F₂ : AdaptedOrthonormalFrameOn I I₀ f W' W₀),
        IsOpen W' ∧ x₀ ∈ W' ∧ W' ⊆ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W' W₀ ∧
        F₂.surfVol = F₁.surfVol ∧ ∀ y ∈ W₀, riemannianVolumeForm o₀ y = F₂.ambientVol y := by
    have hval : riemannianVolumeForm o₀ (f x₀) (fun i ↦ F'.b i (f x₀)) = 1 := by
      rw [h0, F'.ambientVol_apply_b hy₀]
    have hnhds : (fun y ↦ riemannianVolumeForm o₀ y (fun i ↦ F'.b i y)) ⁻¹' Ioi 0 ∈ 𝓝 (f x₀) :=
      (hcont_at F').preimage_mem_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨V₀, hV₀_sub, hV₀_open, hy₀_V₀⟩ := _root_.mem_nhds_iff.mp hnhds
    let W₀ : Set M₀ := U₀ ∩ V₀
    have hW₀_open : IsOpen W₀ := F'.isOpen_cod.inter hV₀_open
    let W' : Set M := W ∩ f ⁻¹' W₀
    have hW'_open : IsOpen W' := F'.isOpen_dom.inter (hW₀_open.preimage hf.contMDiff.continuous)
    have hx₀_W' : x₀ ∈ W' := ⟨hx₀, hy₀, hy₀_V₀⟩
    have hW'_sub : W' ⊆ W := inter_subset_left
    have hW₀_sub : W₀ ⊆ U₀ := inter_subset_left
    have hmaps' : Set.MapsTo f W' W₀ := fun _ hx ↦ hx.2
    refine ⟨W', W₀, F'.restrict hW'_open hW₀_open hW'_sub hW₀_sub hmaps',
      hW'_open, hx₀_W', hW'_sub, hW₀_open, ⟨hy₀, hy₀_V₀⟩, hmaps', ?_, fun y hy ↦ ?_⟩
    · rw [F'.restrict_surfVol hW'_open hW₀_open hW'_sub hW₀_sub hmaps']
      exact hsurf
    · rcases F'.riemannianVolumeForm_eq_ambientVol_or_neg o₀ hy.1 with heq | hneg
      · rw [congrFun (F'.restrict_ambientVol hW'_open hW₀_open hW'_sub hW₀_sub hmaps') y]
        exact heq
      · exfalso
        have hpos : 0 < riemannianVolumeForm o₀ y (fun i ↦ F'.b i y) := hV₀_sub hy.2
        rw [hneg, ContinuousAlternatingMap.neg_apply, F'.ambientVol_apply_b hy.1] at hpos
        linarith
  rcases F₁.riemannianVolumeForm_eq_ambientVol_or_neg o₀ hy₀ with hpos | hneg
  · exact shrink F₁ rfl hpos
  · exact shrink (flipNormalFrame F₁) (flipNormalFrame_surfVol F₁)
      (by rw [flipNormalFrame_ambientVol, hneg])

/-- Around any point `x₀ : M` of a smooth isometric immersion `f : M → M₀` between oriented
smooth Riemannian manifolds of dimensions `2` and `3`, there exists an adapted orthonormal moving
frame `F` on open neighborhoods `(U, U₀)` of `(x₀, f x₀)` that is positively oriented for both
`o` and `o₀` (`riemannianVolumeForm o = F.surfVol` on `U` and
`riemannianVolumeForm o₀ = F.ambientVol` on `U₀`). -/
theorem exists_oriented_adaptedOrthonormalFrameOn
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M) :
    ∃ (U : Set M) (U₀ : Set M₀) (F : AdaptedOrthonormalFrameOn I I₀ f U U₀),
      x₀ ∈ U ∧
      (∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x) ∧
      (∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y) := by
  have hdim : Module.finrank ℝ E = 2 := by simpa using o.card_eq.symm
  have hdim₀ : Module.finrank ℝ E₀ = 3 := by simpa using o₀.card_eq.symm
  obtain ⟨U, U₀, hx₀U, ⟨F⟩⟩ := exists_adaptedOrthonormalFrameOn hdim hdim₀ hf x₀
  obtain ⟨W, F₁, -, hx₀W, -, hsurf⟩ := exists_surfVol_eq_nhds F o hx₀U
  obtain ⟨W', W₀, F₂, -, hx₀W', hW'W, -, -, -, hsurf_eq, hamb⟩ :=
    exists_ambientVol_eq_nhds F₁ o₀ hf hx₀W
  refine ⟨W', W₀, F₂, hx₀W', fun x hx ↦ ?_, hamb⟩
  rw [hsurf x (hW'W hx), hsurf_eq]

end OrientedFrameExistence

section FrameFreeTheorems

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M] [I₀.Boundaryless]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)] [T2Space M₀] in
private lemma oriented_normal_compatibility
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    (ho : ∀ x ∈ U, riemannianVolumeForm o x = F.surfVol x)
    (ho₀ : ∀ y ∈ U₀, riemannianVolumeForm o₀ y = F.ambientVol y)
    {W : Set M} {W₀ : Set M₀} (hW_sub : W ⊆ U) (hW₀_sub : W₀ ⊆ U₀)
    (hmaps : Set.MapsTo f W W₀) (hf : IsIsometricImmersion I I₀ ∞ f) :
    CMDiff[W₀] ∞ (T% (F.b 2)) ∧
      (∀ y ∈ W₀, ‖F.b 2 y‖ = 1) ∧
      (∀ x ∈ W, ∀ w : TangentSpace I x, inner ℝ (F.b 2 (f x)) (mfderiv I I₀ f x w) = 0) ∧
      (∀ x ∈ W, ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x),
        b.toBasis.orientation = o.orientationAt x →
        riemannianVolumeForm o₀ (f x)
          ![mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1), F.b 2 (f x)] = 1) := by
  refine ⟨(F.isLocalFrameOn_b.contMDiffOn 2).mono hW₀_sub,
    fun y hy ↦ (F.orthonormal_b y (hW₀_sub hy)).norm_eq_one 2,
    fun x hx w ↦ F.b2_inner_mfderiv (hW_sub hx) w,
    fun x hx b hb ↦ ?_⟩
  have hxU : x ∈ U := hW_sub hx
  have hfxU₀ : f x ∈ U₀ := hW₀_sub (hmaps hx)
  rw [ho₀ (f x) hfxU₀, F.ambientVol_def, RoughForm.wedgeFamily_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, AdaptedOrthonormalFrameOn.theta_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have h02 : inner ℝ (F.b 0 (f x)) (F.b 2 (f x)) = 0 := by
    simpa using F.b_inner hfxU₀ 0 2
  have h12 : inner ℝ (F.b 1 (f x)) (F.b 2 (f x)) = 0 := by
    simpa using F.b_inner hfxU₀ 1 2
  have h22 : inner ℝ (F.b 2 (f x)) (F.b 2 (f x)) = 1 := by
    simpa using F.b_inner hfxU₀ 2 2
  have h20 : inner ℝ (F.b 2 (f x)) (mfderiv I I₀ f x (b 0)) = 0 := F.b2_inner_mfderiv hxU (b 0)
  have h21 : inner ℝ (F.b 2 (f x)) (mfderiv I I₀ f x (b 1)) = 0 := F.b2_inner_mfderiv hxU (b 1)
  have hij (i j : Fin 2) :
      inner ℝ (F.b i.castSucc (f x)) (mfderiv I I₀ f x (b j)) = inner ℝ (F.bz i x) (b j) := by
    rw [← F.tangent_adapted x hxU i, hf.inner_mfderiv]
  have h00' : inner ℝ (F.b 0 (f x)) (mfderiv I I₀ f x (b 0)) = inner ℝ (F.bz 0 x) (b 0) :=
    hij 0 0
  have h01' : inner ℝ (F.b 0 (f x)) (mfderiv I I₀ f x (b 1)) = inner ℝ (F.bz 0 x) (b 1) :=
    hij 0 1
  have h10' : inner ℝ (F.b 1 (f x)) (mfderiv I I₀ f x (b 0)) = inner ℝ (F.bz 1 x) (b 0) :=
    hij 1 0
  have h11' : inner ℝ (F.b 1 (f x)) (mfderiv I I₀ f x (b 1)) = inner ℝ (F.bz 1 x) (b 1) :=
    hij 1 1
  have hsurf : F.surfVol x b = 1 := by
    rw [← ho x hxU, riemannianVolumeForm_apply_orthonormal o x b hb]
  rw [F.surfVol_def, RoughForm.wedgeFamily_apply, Matrix.det_fin_two] at hsurf
  simp only [Matrix.of_apply, AdaptedOrthonormalFrameOn.thetaz_apply, Matrix.cons_val_zero] at hsurf
  rw [h02, h12, h22, h20, h21, h00', h01', h10', h11']
  linarith

/-- **Frame-free Theorem 4.5 (general case)**: around any point `x₀ : M` of a smooth isometric
immersion `f : M → M₀` between oriented `2`- and `3`-dimensional smooth Riemannian manifolds, any
smooth vector field `v` on `M` admits a smooth unit normal field `ν` compatible with `(o, o₀)` and
a globally smooth ambient extension `u` on `M₀` satisfying `df(v) = u`,
`\mathrm{curl}(u) = \mathrm{rot}(v) ν`, and `\mathrm{div}(u) = \mathrm{div}(v)` on an open
neighborhood `W` of `x₀`. -/
theorem exists_curl_and_divergence_compatible_extension
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff ∞ (T% v)) :
    ∃ (W : Set M) (W₀ : Set M₀) (ν : Π y : M₀, TangentSpace I₀ y)
      (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W W₀ ∧
      CMDiff[W₀] ∞ (T% ν) ∧
      (∀ y ∈ W₀, ‖ν y‖ = 1) ∧
      (∀ x ∈ W, ∀ w : TangentSpace I x, inner ℝ (ν (f x)) (mfderiv I I₀ f x w) = 0) ∧
      (∀ x ∈ W, ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x),
        b.toBasis.orientation = o.orientationAt x →
        riemannianVolumeForm o₀ (f x)
          ![mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1), ν (f x)] = 1) ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • ν (f x)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨U, U₀, F, hx₀U, ho, ho₀⟩ := exists_oriented_adaptedOrthonormalFrameOn o o₀ hf x₀
  obtain ⟨W, W₀, u, hW_open, hx₀W, hW_sub, hW₀_open, hy₀W₀, hW₀_sub, hmaps,
      hu_cmd, hrel, hcurl, hdiv⟩ :=
    F.exists_curl_and_divergence_compatible_extension o o₀ ho ho₀ hx₀U hf hv.contMDiffOn
  obtain ⟨hν_cmd, hν_norm, hν_orth, hν_or⟩ :=
    oriented_normal_compatibility F o o₀ ho ho₀ hW_sub hW₀_sub hmaps hf
  exact ⟨W, W₀, F.b 2, u, hW_open, hx₀W, hW₀_open, hy₀W₀, hmaps,
    hν_cmd, hν_norm, hν_orth, hν_or, hu_cmd, hrel, hcurl, hdiv⟩

/-- **Frame-free Theorem 4.5 (divergence-free case)**: around any point `x₀ : M` of a smooth
isometric immersion `f : M → M₀` between oriented `2`- and `3`-dimensional smooth Riemannian
manifolds, every smooth divergence-free vector field `v` on `M` admits a smooth unit normal field
`ν` compatible with `(o, o₀)` and a globally smooth ambient extension `u` on `M₀` satisfying
`df(v) = u`, `\mathrm{curl}(u) = \mathrm{rot}(v) ν`, and `\mathrm{div}(u) = 0` throughout an
ambient open neighborhood `W₀` of `f x₀`. -/
theorem exists_curl_and_divergenceFree_extension
    (o : Manifold.Orientation I M (Fin 2)) (o₀ : Manifold.Orientation I₀ M₀ (Fin 3))
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff ∞ (T% v))
    (hdiv_v : ∀ x : M, divergence I v x = 0) :
    ∃ (W : Set M) (W₀ : Set M₀) (ν : Π y : M₀, TangentSpace I₀ y)
      (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W W₀ ∧
      CMDiff[W₀] ∞ (T% ν) ∧
      (∀ y ∈ W₀, ‖ν y‖ = 1) ∧
      (∀ x ∈ W, ∀ w : TangentSpace I x, inner ℝ (ν (f x)) (mfderiv I I₀ f x w) = 0) ∧
      (∀ x ∈ W, ∀ b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x),
        b.toBasis.orientation = o.orientationAt x →
        riemannianVolumeForm o₀ (f x)
          ![mfderiv I I₀ f x (b 0), mfderiv I I₀ f x (b 1), ν (f x)] = 1) ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, curl3D o₀ u (f x) = rot2D o v x • ν (f x)) ∧
      (∀ y ∈ W₀, divergence I₀ u y = 0) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨U, U₀, F, hx₀U, ho, ho₀⟩ := exists_oriented_adaptedOrthonormalFrameOn o o₀ hf x₀
  obtain ⟨W, W₀, u, hW_open, hx₀W, hW_sub, hW₀_open, hy₀W₀, hW₀_sub, hmaps,
      hu_cmd, hrel, hcurl, hdiv_u, hdiv⟩ :=
    F.exists_curl_and_divergenceFree_extension o o₀ ho ho₀ hx₀U hf hv.contMDiffOn
      fun x _ ↦ hdiv_v x
  obtain ⟨hν_cmd, hν_norm, hν_orth, hν_or⟩ :=
    oriented_normal_compatibility F o o₀ ho ho₀ hW_sub hW₀_sub hmaps hf
  exact ⟨W, W₀, F.b 2, u, hW_open, hx₀W, hW₀_open, hy₀W₀, hmaps,
    hν_cmd, hν_norm, hν_orth, hν_or, hu_cmd, hrel, hcurl, hdiv_u, hdiv⟩

end FrameFreeTheorems

end FrameFreeCurlExtensions

end Papers.arxiv_2405_11562
