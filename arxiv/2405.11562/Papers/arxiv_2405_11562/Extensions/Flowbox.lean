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

public import Papers.arxiv_2405_11562.VorticityAndDivergence

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Papers.arxiv_2405_11562.Extensions.LinearODE
import Papers.arxiv_2405_11562.FrameExistence
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Normal-Jet Transport PDE Extensions, Compatible Divergence, and Divergence-Free Extensions

Formalization (in Lean under standard Lean axioms) of the two-step normal-jet and linear transport
PDE extension construction, local existence of divergence-compatible extensions (Theorem 4.1,
`\label{div-lause}`, `\label{ehto}`, and the tangential-operator remark on lines 400–405), and
local existence of ambient divergence-free compatible extensions (Corollary 4.2, `\label{div0}`)
from Section 4 of Jukka Tuomela, *"On the restriction of various Laplace operators on submanifolds"*
(`arXiv:2405.11562v1`).

## Main declarations

- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.exists_tangential_normal_jet_functions`:
  smooth ambient scalar functions `u₁, u₂` matching tangential components and prescribed normal
  derivatives along `M`.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.exists_extension_from_tangential_and_b2_ode`,
  `AdaptedOrthonormalFrameOn.exists_local_extension_with_normal_jets_and_b2_ode`: two-step and
  combined master local extension theorems with prescribed normal jets and linear ODE along `b^3`.
- `AdaptedOrthonormalFrameOn.exists_compatible_extension_with_normal_jets`,
  `AdaptedOrthonormalFrameOn.exists_divergenceFree_extension_with_normal_jets`: compatible and
  ambient divergence-free local extensions with arbitrary prescribed normal derivatives of the
  tangential components.
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.exists_compatible_extension`,
  `Papers.«arxiv-2405.11562».exists_compatible_extension`: Theorem 4.1 (`\label{div-lause}`).
- `AdaptedOrthonormalFrameOn.exists_compatible_extension_with_tangential_op`:
  compatible extension solving `b^3(u^3) = α₁ u^1 + α₂ u^2 + C(u^3)` for a first-order tangential
  differential operator `C` (`laplace.tex`, lines 400–405).
- `Papers.«arxiv-2405.11562».AdaptedOrthonormalFrameOn.exists_divergenceFree_compatible_extension`,
  `Papers.«arxiv-2405.11562».exists_divergenceFree_compatible_extension`: Corollary 4.2
  (`\label{div0}`).

## Source correspondence

- `laplace.tex`, Section 4, lines 360–422 (`\label{div-lause}`,
  `\label{ehto}`, tangential-operator remark, `\label{div0}`) and lines 518–528
  (`\label{laajennus}` normal-jet and transport system).

## Formalization notes

None in this module.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module Set TauCeti
  TauCeti.Manifold VectorField
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

/-! ### 1. Local Extension Builders Along Transverse and Normal Vector Fields -/

namespace AdaptedOrthonormalFrameOn

section FlowboxHelpers

private lemma b2_notMem_range_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀) {x : M} (hx : x ∈ U) :
    F.b 2 (f x) ∉ LinearMap.range (mfderiv I I₀ f x).toLinearMap := by
  rintro ⟨v, hv⟩
  change mfderiv I I₀ f x v = F.b 2 (f x) at hv
  have h1 : inner ℝ (F.b 2 (f x)) (F.b 2 (f x)) = 1 := by
    simpa using F.b_inner (F.mapsTo hx) 2 2
  have h0 : inner ℝ (F.b 2 (f x)) (mfderiv I I₀ f x v) = 0 := F.b2_inner_mfderiv hx v
  rw [hv] at h0
  linarith

private lemma contMDiffOn_inner_bz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    {f : M → M₀} {U : Set M} {U₀ : Set M₀}
    (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) (j : Fin 2) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (F.bz j x) (v x)) U :=
  fun x hx ↦ ContMDiffWithinAt.inner_bundle (IB := I) (F := E)
    (E := fun z : M ↦ TangentSpace I z)
    ((F.isLocalFrameOn_bz.contMDiffOn j) x hx) (hv x hx)

private lemma mvfderiv_eq_of_eqOn_open
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    {s : Set M₀} (hs : IsOpen s) {g₁ g₂ : M₀ → ℝ} (heq : ∀ z ∈ s, g₁ z = g₂ z)
    {y : M₀} (hy : y ∈ s) (w : TangentSpace I₀ y) :
    mvfderiv I₀ g₁ y w = mvfderiv I₀ g₂ y w := by
  have hev : g₁ =ᶠ[𝓝 y] g₂ := by
    filter_upwards [hs.mem_nhds hy] with z hz using heq z hz
  rw [hev.mvfderiv_eq]

end FlowboxHelpers

section FlowboxExtensions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]
  {f : M → M₀} {U : Set M} {U₀ : Set M₀}
  (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)

private lemma exists_extension_from_tangential_and_transverse_ode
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
    rw [mvfderiv_eq_of_eqOn_open hW₀'_open hu_comp2 hy, hu_comp2 y hy]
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

/-- Given smooth ambient tangential component functions `u₁, u₂` matching `⟪b_z^1, v⟫, ⟪b_z^2, v⟫`
along `W₁` and smooth linear ODE data `C_amb, F_amb` on `W₀₁`, construct a globally smooth ambient
vector field `u` whose tangential components equal `u₁, u₂` on a neighborhood `W₀' ⊆ W₀₁` of
`f x₀`, extending `v` along `W ⊆ W₁`, and solving `b^3(u^3) - C_amb u^3 = F_amb` on `W₀'`. -/
theorem exists_extension_from_tangential_and_b2_ode
    {W₁ : Set M} {W₀₁ : Set M₀} (hW₁_open : IsOpen W₁) (hW₀₁_open : IsOpen W₀₁)
    (hW₁_sub : W₁ ⊆ U) (hW₀₁_sub : W₀₁ ⊆ U₀) (hmaps₁ : Set.MapsTo f W₁ W₀₁)
    {x₀ : M} (hx₀ : x₀ ∈ W₁) (hf : IsIsometricImmersion I I₀ ∞ f)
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
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
          C_amb y * inner ℝ (F.b 2 y) (u y) = F_amb y) :=
  F.exists_extension_from_tangential_and_transverse_ode hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub
    hmaps₁ hx₀ hf ((F.isLocalFrameOn_b.contMDiffOn 2).mono hW₀₁_sub)
    (F.b2_notMem_range_mfderiv (hW₁_sub hx₀)) hu₁ hu₂ hC hF hu₁_val hu₂_val

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Construct globally smooth ambient scalar functions `u₁, u₂ : M₀ → ℝ` matching the tangential
frame components `⟪b_z^1, v⟫, ⟪b_z^2, v⟫` and prescribed normal derivatives `c₀, c₁` along `M` on
an open neighborhood of `x₀`. -/
theorem exists_tangential_normal_jet_functions {x₀ : M} (hx₀ : x₀ ∈ U)
    (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    {c₀ c₁ : M → ℝ} (hc₀ : ContMDiffOn I 𝓘(ℝ) ∞ c₀ U)
    (hc₁ : ContMDiffOn I 𝓘(ℝ) ∞ c₁ U) :
    ∃ (W₁ : Set M) (W₀₁ : Set M₀) (u₁ u₂ : M₀ → ℝ),
      IsOpen W₁ ∧ x₀ ∈ W₁ ∧ W₁ ⊆ U ∧
      IsOpen W₀₁ ∧ f x₀ ∈ W₀₁ ∧ W₀₁ ⊆ U₀ ∧ Set.MapsTo f W₁ W₀₁ ∧
      CMDiff ∞ u₁ ∧ CMDiff ∞ u₂ ∧
      (∀ x ∈ W₁, u₁ (f x) = inner ℝ (F.bz 0 x) (v x)) ∧
      (∀ x ∈ W₁, u₂ (f x) = inner ℝ (F.bz 1 x) (v x)) ∧
      (∀ x ∈ W₁, mvfderiv I₀ u₁ (f x) (F.b 2 (f x)) = c₀ x) ∧
      (∀ x ∈ W₁, mvfderiv I₀ u₂ (f x) (F.b 2 (f x)) = c₁ x) := by
  obtain ⟨B⟩ := F.exists_transverse_flowbox hx₀ hf (F.isLocalFrameOn_b.contMDiffOn 2)
    (F.b2_notMem_range_mfderiv hx₀)
  let a₀ : M → ℝ := fun x ↦ inner ℝ (F.bz 0 x) (v x)
  let a₁ : M → ℝ := fun x ↦ inner ℝ (F.bz 1 x) (v x)
  have ha₀ : ContMDiffOn I 𝓘(ℝ) ∞ a₀ U := F.contMDiffOn_inner_bz hv 0
  have ha₁ : ContMDiffOn I 𝓘(ℝ) ∞ a₁ U := F.contMDiffOn_inner_bz hv 1
  let H₀_box : E × ℝ → ℝ := fun p ↦
    a₀ ((extChartAt I x₀).symm p.1) + p.2 * c₀ ((extChartAt I x₀).symm p.1)
  let H₁_box : E × ℝ → ℝ := fun p ↦
    a₁ ((extChartAt I x₀).symm p.1) + p.2 * c₁ ((extChartAt I x₀).symm p.1)
  have hH₀ : ContDiffOn ℝ ∞ H₀_box (B.V_E ×ˢ Ioo (-B.ε) B.ε) :=
    ((B.contDiffOn_symm_comp ha₀).comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).add
      (contDiffOn_snd.mul
        ((B.contDiffOn_symm_comp hc₀).comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1))
  have hH₁ : ContDiffOn ℝ ∞ H₁_box (B.V_E ×ˢ Ioo (-B.ε) B.ε) :=
    ((B.contDiffOn_symm_comp ha₁).comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1).add
      (contDiffOn_snd.mul
        ((B.contDiffOn_symm_comp hc₁).comp contDiffOn_fst fun _ hp ↦ (Set.mem_prod.mp hp).1))
  let u₁_raw : M₀ → ℝ := fun y ↦ H₀_box (B.toCoord y)
  let u₂_raw : M₀ → ℝ := fun y ↦ H₁_box (B.toCoord y)
  obtain ⟨χ, W₀₁, hχ_cmd, hχ_supp, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hχ_one⟩ :=
    exists_smooth_cutoff_eq_one_nhds I₀ B.isOpen_W₀ B.mem_W₀
  let u₁ : M₀ → ℝ := fun y ↦ χ y * u₁_raw y
  let u₂ : M₀ → ℝ := fun y ↦ χ y * u₂_raw y
  let W₁ : Set M := B.V_M ∩ f ⁻¹' W₀₁
  have hW₁_open : IsOpen W₁ :=
    B.isOpen_VM.inter (hW₀₁_open.preimage hf.contMDiff.continuous)
  refine ⟨W₁, W₀₁, u₁, u₂, hW₁_open, ⟨B.mem_VM, hy₀_W₀₁⟩, inter_subset_left.trans B.VM_sub,
    hW₀₁_open, hy₀_W₀₁, hW₀₁_sub.trans B.W₀_sub, fun _ hx ↦ hx.2,
    contMDiff_cutoff_mul B.isOpen_W₀ hχ_cmd hχ_supp (B.contMDiffOn_pullback hH₀),
    contMDiff_cutoff_mul B.isOpen_W₀ hχ_cmd hχ_supp (B.contMDiffOn_pullback hH₁),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [u₁, u₁_raw, H₀_box, a₀]
    rw [hχ_one (f x) hx.2, one_mul, B.toCoord_f x hx.1, B.left_inv_VM x hx.1, zero_mul, add_zero]
  · intro x hx
    dsimp only [u₂, u₂_raw, H₁_box, a₁]
    rw [hχ_one (f x) hx.2, one_mul, B.toCoord_f x hx.1, B.left_inv_VM x hx.1, zero_mul, add_zero]
  · intro x hx
    have heq₁ : ∀ z ∈ W₀₁, u₁ z = u₁_raw z := fun z hz ↦ by
      dsimp only [u₁]; rw [hχ_one z hz, one_mul]
    rw [mvfderiv_eq_of_eqOn_open hW₀₁_open heq₁ hx.2]
    refine B.mvfderiv_pullback_eq hH₀ (hW₀₁_sub hx.2) ?_
    rw [B.toCoord_f x hx.1]; dsimp only [H₀_box]; rw [B.left_inv_VM x hx.1]
    have hd : HasDerivAt (fun s : ℝ ↦ a₀ x + s * c₀ x) (0 + 1 * c₀ x) 0 :=
      (hasDerivAt_const (0 : ℝ) (a₀ x)).add ((hasDerivAt_id (0 : ℝ)).mul_const (c₀ x))
    simpa using hd
  · intro x hx
    have heq₂ : ∀ z ∈ W₀₁, u₂ z = u₂_raw z := fun z hz ↦ by
      dsimp only [u₂]; rw [hχ_one z hz, one_mul]
    rw [mvfderiv_eq_of_eqOn_open hW₀₁_open heq₂ hx.2]
    refine B.mvfderiv_pullback_eq hH₁ (hW₀₁_sub hx.2) ?_
    rw [B.toCoord_f x hx.1]; dsimp only [H₁_box]; rw [B.left_inv_VM x hx.1]
    have hd : HasDerivAt (fun s : ℝ ↦ a₁ x + s * c₁ x) (0 + 1 * c₁ x) 0 :=
      (hasDerivAt_const (0 : ℝ) (a₁ x)).add ((hasDerivAt_id (0 : ℝ)).mul_const (c₁ x))
    simpa using hd

/-- Master local extension theorem: for any smooth intrinsic vector field `v` on `U`, prescribed
smooth normal derivatives `c₀, c₁ : M → ℝ` along `U`, and smooth ambient functions
`C_amb, F_amb : M₀ → ℝ` on `U₀`, there exists a globally smooth ambient vector field `u` extending
`v` on an open neighborhood `W ⊆ U` of `x₀`, achieving `b^3(u^1) = c₀` and `b^3(u^2) = c₁` along
`W`, and solving `b^3(u^3) - C_amb u^3 = F_amb` on an open neighborhood `W₀' ⊆ U₀` of `f x₀`. -/
theorem exists_local_extension_with_normal_jets_and_b2_ode
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    {c₀ c₁ : M → ℝ} (hc₀ : ContMDiffOn I 𝓘(ℝ) ∞ c₀ U)
    (hc₁ : ContMDiffOn I 𝓘(ℝ) ∞ c₁ U)
    {C_amb F_amb : M₀ → ℝ} (hC : ContMDiffOn I₀ 𝓘(ℝ) ∞ C_amb U₀)
    (hF : ContMDiffOn I₀ 𝓘(ℝ) ∞ F_amb U₀) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) = c₀ x) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) = c₁ x) ∧
      (∀ y ∈ W₀',
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
          C_amb y * inner ℝ (F.b 2 y) (u y) = F_amb y) := by
  obtain ⟨W₁, W₀₁, u₁, u₂, hW₁_open, hx₀_W₁, hW₁_sub, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hmaps₁,
      hu₁_cmd, hu₂_cmd, hu₁_val, hu₂_val, hu₁_jet, hu₂_jet⟩ :=
    F.exists_tangential_normal_jet_functions hx₀ hf hv hc₀ hc₁
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_W₁, hW₀'_open, hy₀_W₀', hW₀'_sub_W₀₁, hmaps,
      hu_cmd, hu0_eq, hu1_eq, hrel, hode⟩ :=
    F.exists_extension_from_tangential_and_b2_ode hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub hmaps₁
      hx₀_W₁ hf hu₁_cmd.contMDiffOn hu₂_cmd.contMDiffOn (hC.mono hW₀₁_sub) (hF.mono hW₀₁_sub)
      hu₁_val hu₂_val
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_W₁.trans hW₁_sub, hW₀'_open, hy₀_W₀',
    hW₀'_sub_W₀₁.trans hW₀₁_sub, hmaps, hu_cmd, hrel,
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu0_eq (hmaps hx) _).trans
      (hu₁_jet x (hW_sub_W₁ hx)),
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu1_eq (hmaps hx) _).trans
      (hu₂_jet x (hW_sub_W₁ hx)),
    hode⟩

/-! ### 2. Divergence-Compatible and Ambient Divergence-Free Local Extensions (`§4`) -/

variable [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]

/-- Local existence of an ambient divergence-free extension (`div(u) = 0` on `W₀'`) with arbitrary
prescribed normal derivatives `c₀, c₁` of the tangential components along `M`. -/
theorem exists_divergenceFree_extension_with_normal_jets
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    {c₀ c₁ : M → ℝ} (hc₀ : ContMDiffOn I 𝓘(ℝ) ∞ c₀ U)
    (hc₁ : ContMDiffOn I 𝓘(ℝ) ∞ c₁ U) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) = c₀ x) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) = c₁ x) ∧
      (∀ y ∈ W₀', divergence I₀ u y = 0) := by
  obtain ⟨W₁, W₀₁, u₁, u₂, hW₁_open, hx₀_W₁, hW₁_sub, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hmaps₁,
      hu₁_cmd, hu₂_cmd, hu₁_val, hu₂_val, hu₁_jet, hu₂_jet⟩ :=
    F.exists_tangential_normal_jet_functions hx₀ hf hv hc₀ hc₁
  let C_amb : M₀ → ℝ := fun y ↦ F.t₁₁ y + F.t₂₂ y
  have hC_amb : ContMDiffOn I₀ 𝓘(ℝ) ∞ C_amb W₀₁ :=
    ((F.contMDiffOn_t₁₁).add (F.contMDiffOn_t₂₂)).mono hW₀₁_sub
  have hdu₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I₀ u₁ y (F.b 0 y)) W₀₁ :=
    hu₁_cmd.contMDiffOn.contMDiffOn_mvfderiv_apply hW₀₁_open
      ((F.isLocalFrameOn_b.contMDiffOn 0).mono hW₀₁_sub) (by simp)
  have hdu₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I₀ u₂ y (F.b 1 y)) W₀₁ :=
    hu₂_cmd.contMDiffOn.contMDiffOn_mvfderiv_apply hW₀₁_open
      ((F.isLocalFrameOn_b.contMDiffOn 1).mono hW₀₁_sub) (by simp)
  let F_amb : M₀ → ℝ := fun y ↦
    (F.gamma 1 y + F.alpha 0 y) * u₁ y -
      (F.gamma 0 y - F.alpha 1 y) * u₂ y -
      mvfderiv I₀ u₁ y (F.b 0 y) - mvfderiv I₀ u₂ y (F.b 1 y)
  have hF_amb : ContMDiffOn I₀ 𝓘(ℝ) ∞ F_amb W₀₁ := by
    have hterm0 : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ (F.gamma 1 y + F.alpha 0 y) * u₁ y) W₀₁ :=
      (((F.contMDiffOn_gamma 1).add (F.contMDiffOn_alpha 0)).mono hW₀₁_sub).mul hu₁_cmd.contMDiffOn
    have hterm1 : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun y ↦ (F.gamma 0 y - F.alpha 1 y) * u₂ y) W₀₁ :=
      (((F.contMDiffOn_gamma 0).sub (F.contMDiffOn_alpha 1)).mono hW₀₁_sub).mul hu₂_cmd.contMDiffOn
    exact ((hterm0.sub hterm1).sub hdu₁).sub hdu₂
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_W₁, hW₀'_open, hy₀_W₀', hW₀'_sub_W₀₁, hmaps,
      hu_cmd, hu0_eq, hu1_eq, hrel, hode⟩ :=
    F.exists_extension_from_tangential_and_b2_ode hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub hmaps₁
      hx₀_W₁ hf hu₁_cmd.contMDiffOn hu₂_cmd.contMDiffOn hC_amb hF_amb hu₁_val hu₂_val
  have hW_sub_U : W ⊆ U := hW_sub_W₁.trans hW₁_sub
  have hW₀'_sub_U₀ : W₀' ⊆ U₀ := hW₀'_sub_W₀₁.trans hW₀₁_sub
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_U, hW₀'_open, hy₀_W₀', hW₀'_sub_U₀, hmaps,
    hu_cmd, hrel,
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu0_eq (hmaps hx) _).trans
      (hu₁_jet x (hW_sub_W₁ hx)),
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu1_eq (hmaps hx) _).trans
      (hu₂_jet x (hW_sub_W₁ hx)),
    ?_⟩
  intro y hy
  have hyU₀ : y ∈ U₀ := hW₀'_sub_U₀ hy
  have hu_md : MDiffAt (T% u) y := (hu_cmd y).mdifferentiableAt (by simp)
  rw [F.divergence_frame_expansion hyU₀ hu_md, Fin.sum_univ_three,
    hu0_eq y hy, hu1_eq y hy,
    mvfderiv_eq_of_eqOn_open hW₀'_open hu0_eq hy,
    mvfderiv_eq_of_eqOn_open hW₀'_open hu1_eq hy]
  have hode_y := hode y hy
  dsimp only [C_amb, F_amb] at hode_y
  linarith

/-- For any divergence-free smooth vector field `v` on `U` (`div(v) = 0`) and point `x₀ ∈ U`,
there exists a globally smooth compatible extension `u` of `v` whose ambient divergence vanishes on
an entire ambient open neighborhood `W₀' ⊆ U₀` of `f x₀` (`div(u) = 0` on `W₀'`, and in particular
`div(u)(f x) = div(v)(x)` on `W`). -/
theorem exists_divergenceFree_compatible_extension (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    (hdiv_v : ∀ x ∈ U, divergence I v x = 0) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ y ∈ W₀', divergence I₀ u y = 0) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
      hu_cmd, hrel, -, -, hdiv_u⟩ :=
    F.exists_divergenceFree_extension_with_normal_jets hx₀ hf hv
      (contMDiffOn_const (c := (0 : ℝ))) (contMDiffOn_const (c := (0 : ℝ)))
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
    hu_cmd, hrel, hdiv_u, fun x hx ↦ ?_⟩
  rw [hdiv_u (f x) (hmaps hx), hdiv_v x (hW_sub hx)]

variable [T2Space M]

/-- Local existence of a divergence-compatible ambient extension with arbitrary prescribed normal
derivatives `c₀, c₁` of the tangential components along `M`. -/
theorem exists_compatible_extension_with_normal_jets
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    {c₀ c₁ : M → ℝ} (hc₀ : ContMDiffOn I 𝓘(ℝ) ∞ c₀ U)
    (hc₁ : ContMDiffOn I 𝓘(ℝ) ∞ c₁ U) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 0 y) (u y)) (f x) (F.b 2 (f x)) = c₀ x) ∧
      (∀ x ∈ W, mvfderiv I₀ (fun y ↦ inner ℝ (F.b 1 y) (u y)) (f x) (F.b 2 (f x)) = c₁ x) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W₁, W₀₁, u₁, u₂, hW₁_open, hx₀_W₁, hW₁_sub, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hmaps₁,
      hu₁_cmd, hu₂_cmd, hu₁_val, hu₂_val, hu₁_jet, hu₂_jet⟩ :=
    F.exists_tangential_normal_jet_functions hx₀ hf hv hc₀ hc₁
  let F_amb : M₀ → ℝ := fun y ↦ F.alpha 0 y * u₁ y + F.alpha 1 y * u₂ y
  have hF_amb : ContMDiffOn I₀ 𝓘(ℝ) ∞ F_amb W₀₁ :=
    (((F.contMDiffOn_alpha 0).mono hW₀₁_sub).mul hu₁_cmd.contMDiffOn).add
      (((F.contMDiffOn_alpha 1).mono hW₀₁_sub).mul hu₂_cmd.contMDiffOn)
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_W₁, hW₀'_open, hy₀_W₀', hW₀'_sub_W₀₁, hmaps,
      hu_cmd, hu0_eq, hu1_eq, hrel, hode⟩ :=
    F.exists_extension_from_tangential_and_b2_ode hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub hmaps₁
      hx₀_W₁ hf hu₁_cmd.contMDiffOn hu₂_cmd.contMDiffOn (contMDiffOn_const (c := (0 : ℝ)))
      hF_amb hu₁_val hu₂_val
  have hW_sub_U : W ⊆ U := hW_sub_W₁.trans hW₁_sub
  have hW₀'_sub_U₀ : W₀' ⊆ U₀ := hW₀'_sub_W₀₁.trans hW₀₁_sub
  let F' := F.restrict hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_U, hW₀'_open, hy₀_W₀', hW₀'_sub_U₀, hmaps,
    hu_cmd, hrel,
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu0_eq (hmaps hx) _).trans
      (hu₁_jet x (hW_sub_W₁ hx)),
    fun x hx ↦ (mvfderiv_eq_of_eqOn_open hW₀'_open hu1_eq (hmaps hx) _).trans
      (hu₂_jet x (hW_sub_W₁ hx)),
    ?_⟩
  intro x hx
  have hfx_W₀' : f x ∈ W₀' := hmaps hx
  have hv_md : MDiffAt (T% v) x :=
    (hv.contMDiffAt (F.isOpen_dom.mem_nhds (hW_sub_U hx))).mdifferentiableAt (by simp)
  have hu_md : MDiffAt (T% u) (f x) := (hu_cmd (f x)).mdifferentiableAt (by simp)
  have hiff := F'.divergence_eq_intrinsic_iff hx hf hu_md hv_md hrel
  have hα_eq (j : Fin 2) : F'.alpha j (f x) = F.alpha j (f x) := by
    rw [alpha_def, alpha_def, F'.omega_apply hfx_W₀', F.omega_apply (hW₀'_sub_U₀ hfx_W₀')]
    simp only [F', restrict_b]
  rw [hiff, restrict_b, hα_eq 0, hα_eq 1, hu0_eq (f x) hfx_W₀', hu1_eq (f x) hfx_W₀']
  have hode_fx := hode (f x) hfx_W₀'
  dsimp only [F_amb] at hode_fx
  linarith

/-- For any smooth vector field `v` on `U` and point `x₀ ∈ U`, there exists a globally smooth
ambient vector field `u` extending `v` on an open neighborhood `W ⊆ U` of `x₀` such that the
ambient divergence `div(u)` restricted to `W` equals the intrinsic divergence `div(v)`. -/
theorem exists_compatible_extension (F : AdaptedOrthonormalFrameOn I I₀ f U U₀)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v)) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
      hu_cmd, hrel, -, -, hdiv⟩ :=
    F.exists_compatible_extension_with_normal_jets hx₀ hf hv
      (contMDiffOn_const (c := (0 : ℝ))) (contMDiffOn_const (c := (0 : ℝ)))
  exact ⟨W, W₀', u, hW_open, hx₀_W, hW_sub, hW₀'_open, hy₀_W₀', hW₀'_sub, hmaps,
    hu_cmd, hrel, hdiv⟩

/-- More generally, for any smooth first-order tangential differential operator
`C(h) = c₀ h + c₁ b^1(h) + c₂ b^2(h)` on `U₀`, solving `b^3(u^3) = α₁ u^1 + α₂ u^2 + C(u^3)` on an
ambient neighborhood `W₀'` of `f x₀` with `u^3|_W = 0` yields another smooth compatible extension
satisfying `div(u)(f x) = div(v)(x)` along `W`. -/
theorem exists_compatible_extension_with_tangential_op
    {x₀ : M} (hx₀ : x₀ ∈ U) (hf : IsIsometricImmersion I I₀ ∞ f)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff[U] ∞ (T% v))
    {c₀ c₁ c₂ : M₀ → ℝ} (hc₀ : ContMDiffOn I₀ 𝓘(ℝ) ∞ c₀ U₀)
    (hc₁ : ContMDiffOn I₀ 𝓘(ℝ) ∞ c₁ U₀) (hc₂ : ContMDiffOn I₀ 𝓘(ℝ) ∞ c₂ U₀) :
    ∃ (W : Set M) (W₀' : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      IsOpen W₀' ∧ f x₀ ∈ W₀' ∧ W₀' ⊆ U₀ ∧ Set.MapsTo f W W₀' ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ y ∈ W₀',
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) =
          F.alpha 0 y * inner ℝ (F.b 0 y) (u y) +
            F.alpha 1 y * inner ℝ (F.b 1 y) (u y) +
            c₀ y * inner ℝ (F.b 2 y) (u y) +
            c₁ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) +
            c₂ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨W₁, W₀₁, u₁, u₂, hW₁_open, hx₀_W₁, hW₁_sub, hW₀₁_open, hy₀_W₀₁, hW₀₁_sub, hmaps₁,
      hu₁_cmd, hu₂_cmd, hu₁_val, hu₂_val, -, -⟩ :=
    F.exists_tangential_normal_jet_functions hx₀ hf hv
      (contMDiffOn_const (c := (0 : ℝ))) (contMDiffOn_const (c := (0 : ℝ)))
  let Z : Π y : M₀, TangentSpace I₀ y :=
    fun y ↦ F.b 2 y - c₁ y • F.b 0 y - c₂ y • F.b 1 y
  have hZ_cmd : CMDiff[W₀₁] ∞ (T% Z) := by
    have hb2 := (F.isLocalFrameOn_b.contMDiffOn 2).mono hW₀₁_sub
    have hb0 := (hc₁.mono hW₀₁_sub).smul_section ((F.isLocalFrameOn_b.contMDiffOn 0).mono hW₀₁_sub)
    have hb1 := (hc₂.mono hW₀₁_sub).smul_section ((F.isLocalFrameOn_b.contMDiffOn 1).mono hW₀₁_sub)
    exact (hb2.sub_section hb0).sub_section hb1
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
    F.exists_extension_from_tangential_and_transverse_ode hW₁_open hW₀₁_open hW₁_sub hW₀₁_sub
      hmaps₁ hx₀_W₁ hf hZ_cmd hZ_trans hu₁_cmd.contMDiffOn hu₂_cmd.contMDiffOn
      (hc₀.mono hW₀₁_sub) hF_amb hu₁_val hu₂_val
  have hW_sub_U : W ⊆ U := hW_sub_W₁.trans hW₁_sub
  have hW₀'_sub_U₀ : W₀' ⊆ U₀ := hW₀'_sub_W₀₁.trans hW₀₁_sub
  have hpde (y : M₀) (hy : y ∈ W₀') :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) =
        F.alpha 0 y * inner ℝ (F.b 0 y) (u y) +
          F.alpha 1 y * inner ℝ (F.b 1 y) (u y) +
          c₀ y * inner ℝ (F.b 2 y) (u y) +
          c₁ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) +
          c₂ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y) := by
    have hZ_lin : mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (Z y) =
        mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 2 y) -
          c₁ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 0 y) -
          c₂ y * mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) y (F.b 1 y) := by
      simp only [Z, map_sub, map_smul, smul_eq_mul]
    have hode_y := hode y hy
    dsimp only [F_amb] at hode_y
    rw [hZ_lin, ← hu0_eq y hy, ← hu1_eq y hy] at hode_y
    linarith
  let F' := F.restrict hW_open hW₀'_open hW_sub_U hW₀'_sub_U₀ hmaps
  refine ⟨W, W₀', u, hW_open, hx₀_W, hW_sub_U, hW₀'_open, hy₀_W₀', hW₀'_sub_U₀, hmaps,
    hu_cmd, hrel, hpde, ?_⟩
  intro x hx
  have hfx_W₀' : f x ∈ W₀' := hmaps hx
  have hxU : x ∈ U := hW_sub_U hx
  have hv_md : MDiffAt (T% v) x :=
    (hv.contMDiffAt (F.isOpen_dom.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hu_md : MDiffAt (T% u) (f x) := (hu_cmd (f x)).mdifferentiableAt (by simp)
  have hu3_zero_on (z : M) (hz : z ∈ W) : inner ℝ (F.b 2 (f z)) (u (f z)) = 0 := by
    rw [← hrel z hz, F.b2_inner_mfderiv (hW_sub_U hz)]
  have htan_zero (j : Fin 2) :
      mvfderiv I₀ (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) (F.b j.castSucc (f x)) = 0 := by
    have hmd_u3 : MDiffAt (fun z ↦ inner ℝ (F.b 2 z) (u z)) (f x) :=
      MDifferentiableAt.inner_bundle (IB := I₀) (F := E₀)
        (E := fun y : M₀ ↦ TangentSpace I₀ y) (b := id)
        (F.b_mdifferentiableAt (hW₀'_sub_U₀ hfx_W₀') 2) hu_md
    have hev : ((fun z ↦ inner ℝ (F.b 2 z) (u z)) ∘ f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hW_open.mem_nhds hx] with z hz
      exact hu3_zero_on z hz
    rw [← F.tangent_adapted x hxU j,
      ← mvfderiv_comp_apply x hmd_u3 (hf.mdifferentiableAt (by simp) x) (F.bz j x),
      hev.mvfderiv_eq, mvfderiv_const, zero_apply]
  have hiff := F'.divergence_eq_intrinsic_iff hx hf hu_md hv_md hrel
  have hα_eq (j : Fin 2) : F'.alpha j (f x) = F.alpha j (f x) := by
    rw [alpha_def, alpha_def, F'.omega_apply hfx_W₀', F.omega_apply (hW₀'_sub_U₀ hfx_W₀')]
    simp only [F', restrict_b]
  rw [hiff, restrict_b, hα_eq 0, hα_eq 1, hpde (f x) hfx_W₀', hu3_zero_on x hx,
    show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
    htan_zero 0, htan_zero 1]
  ring

end FlowboxExtensions

end AdaptedOrthonormalFrameOn

/-! ### 3. Frame-Free Local Extension Theorems Around Any Point `x₀ : M` -/

section FrameFreeExtensions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
  [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
  [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
  [T2Space M₀]

/-- Around any point `x₀ : M` of a smooth isometric immersion `f : M → M₀` from a `2`-dimensional
smooth Riemannian manifold into a `3`-dimensional smooth Riemannian manifold, every divergence-free
smooth vector field `v` on `M` (`div(v) = 0`) admits a globally smooth compatible ambient extension
`u` on `M₀` whose ambient divergence vanishes throughout an open neighborhood `W₀` of `f x₀`. -/
theorem exists_divergenceFree_compatible_extension
    (hdim : Module.finrank ℝ E = 2) (hdim₀ : Module.finrank ℝ E₀ = 3)
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff ∞ (T% v))
    (hdiv_v : ∀ x : M, divergence I v x = 0) :
    ∃ (W : Set M) (W₀ : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W W₀ ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ y ∈ W₀, divergence I₀ u y = 0) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨U, U₀, hx₀U, ⟨F⟩⟩ := exists_adaptedOrthonormalFrameOn hdim hdim₀ hf x₀
  obtain ⟨W, W₀, u, hW_open, hx₀W, -, hW₀_open, hy₀W₀, -, hmaps, hu_cmd, hrel, hdiv_u, hcompat⟩ :=
    F.exists_divergenceFree_compatible_extension hx₀U hf hv.contMDiffOn fun x _ ↦ hdiv_v x
  exact ⟨W, W₀, u, hW_open, hx₀W, hW₀_open, hy₀W₀, hmaps, hu_cmd, hrel, hdiv_u, hcompat⟩

variable [T2Space M]

/-- Around any point `x₀ : M` of a smooth isometric immersion `f : M → M₀` from a `2`-dimensional
smooth Riemannian manifold into a `3`-dimensional smooth Riemannian manifold, every smooth vector
field `v` on `M` admits a globally smooth ambient extension `u` on `M₀` satisfying `df(v) = u` and
`div(u)(f x) = div(v)(x)` on an open neighborhood `W` of `x₀`. -/
theorem exists_compatible_extension
    (hdim : Module.finrank ℝ E = 2) (hdim₀ : Module.finrank ℝ E₀ = 3)
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M)
    {v : Π x : M, TangentSpace I x} (hv : CMDiff ∞ (T% v)) :
    ∃ (W : Set M) (W₀ : Set M₀) (u : Π y : M₀, TangentSpace I₀ y),
      IsOpen W ∧ x₀ ∈ W ∧ IsOpen W₀ ∧ f x₀ ∈ W₀ ∧ Set.MapsTo f W W₀ ∧
      CMDiff ∞ (T% u) ∧
      (∀ x ∈ W, mfderiv I I₀ f x (v x) = u (f x)) ∧
      (∀ x ∈ W, divergence I₀ u (f x) = divergence I v x) := by
  obtain ⟨U, U₀, hx₀U, ⟨F⟩⟩ := exists_adaptedOrthonormalFrameOn hdim hdim₀ hf x₀
  obtain ⟨W, W₀, u, hW_open, hx₀W, -, hW₀_open, hy₀W₀, -, hmaps, hu_cmd, hrel, hdiv⟩ :=
    F.exists_compatible_extension hx₀U hf hv.contMDiffOn
  exact ⟨W, W₀, u, hW_open, hx₀W, hW₀_open, hy₀W₀, hmaps, hu_cmd, hrel, hdiv⟩

end FrameFreeExtensions

end Papers.arxiv_2405_11562
