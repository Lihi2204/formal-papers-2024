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

public import Papers.arxiv_2405_11562.AdaptedFrame

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Existence of Adapted Orthonormal Moving Frames

This module proves local existence of an adapted orthonormal moving frame `{b^1, b^2, b^3}` on
an ambient neighborhood `U₀ ⊆ M₀` and `{b_z^1, b_z^2}` on `U ⊆ M` around any point `x₀ : M` of a
smooth isometric immersion `f : M² → M₀³` (`exists_adaptedOrthonormalFrameOn`).

## Source correspondence

- `laplace.tex`, Section 2.1 (line 139): local existence of adapted
  orthonormal frames around every point of `M`.
-/

public section

open Bundle FiberBundle Filter Function Manifold Metric Module Set TauCeti
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace Papers.arxiv_2405_11562

section FrameExistence

private lemma gramSchmidtNormed_eq_self_of_orthonormal_prefix {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : Fin 3 → V}
    (h0 : ‖w 0‖ = 1) (h1 : ‖w 1‖ = 1)
    (h01 : inner ℝ (w 0) (w 1) = 0) (i : Fin 2) :
    InnerProductSpace.gramSchmidtNormed ℝ w i.castSucc = w i.castSucc := by
  have hgs0 : InnerProductSpace.gramSchmidt ℝ w 0 = w 0 := by
    rw [InnerProductSpace.gramSchmidt_def ℝ w 0, Finset.sum_eq_zero (fun a ha ↦ by simp at ha),
      sub_zero]
  have hIio : (Finset.Iio (1 : Fin 3)) = {0} := by decide
  have hproj : (ℝ ∙ w 0).starProjection (w 1) = 0 := by
    rw [Submodule.starProjection_unit_singleton ℝ h0 (w 1), h01, zero_smul]
  have hgs1 : InnerProductSpace.gramSchmidt ℝ w 1 = w 1 := by
    rw [InnerProductSpace.gramSchmidt_def ℝ w 1, hIio, Finset.sum_singleton, hgs0, hproj, sub_zero]
  fin_cases i
  · change InnerProductSpace.gramSchmidtNormed ℝ w 0 = w 0
    simp [InnerProductSpace.gramSchmidtNormed, hgs0, h0]
  · change InnerProductSpace.gramSchmidtNormed ℝ w 1 = w 1
    simp [InnerProductSpace.gramSchmidtNormed, hgs1, h1]

private lemma contMDiffOn_symmL_apply {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ ∞ M₀]
    (e₀ : Trivialization E₀ (TotalSpace.proj : TangentBundle I₀ M₀ → M₀))
    [MemTrivializationAtlas e₀]
    {U₀₁ : Set M₀} (hU_open : IsOpen U₀₁) (hU : U₀₁ ⊆ e₀.baseSet)
    {g : M₀ → E₀} (hg : ContMDiffOn I₀ 𝓘(ℝ, E₀) ∞ g U₀₁) :
    CMDiff[U₀₁] ∞ (T% fun y ↦ e₀.symmL ℝ y (g y)) := by
  rw [e₀.contMDiffOn_section_iff hU_open hU]
  refine hg.congr fun y hy ↦ ?_
  have hhy : y ∈ e₀.baseSet := hU hy
  rw [e₀.symmL_apply hhy]
  exact congrArg Prod.snd (e₀.apply_mk_symm hhy (g y))

private lemma continuousOn_continuousLinearMapAt_apply {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ ∞ M₀]
    {e₀ : Trivialization E₀ (TotalSpace.proj : TangentBundle I₀ M₀ → M₀)}
    [MemTrivializationAtlas e₀]
    {U₀₁ : Set M₀} (hU : U₀₁ ⊆ e₀.baseSet)
    {s : Π y : M₀, TangentSpace I₀ y} (hs : CMDiff[U₀₁] ∞ (T% s)) :
    ContinuousOn (fun y ↦ e₀.continuousLinearMapAt ℝ y (s y)) U₀₁ := by
  have hcont : ContinuousOn (fun z : M₀ ↦ (e₀ (TotalSpace.mk' E₀ z (s z))).2) U₀₁ :=
    (continuousOn_snd.comp e₀.continuousOn (fun _ _ ↦ Set.mem_univ _)).comp hs.continuousOn
      fun z hz ↦ e₀.mem_source.mpr (hU hz)
  exact hcont.congr fun z hz ↦ e₀.continuousLinearMapAt_apply_of_mem ℝ (hU hz) (s z)

private lemma contMDiffOn_gramSchmidtNormed_fin3 {E₀ H₀ M₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀]
    [RiemannianBundle (fun y : M₀ ↦ TangentSpace I₀ y)]
    [IsContMDiffRiemannianBundle I₀ ∞ E₀ (fun y : M₀ ↦ TangentSpace I₀ y)]
    {w : Fin 3 → Π y : M₀, TangentSpace I₀ y} {U₀ : Set M₀} (hU₀ : IsOpen U₀)
    (hw_cmd : ∀ i : Fin 3, CMDiff[U₀] ∞ (T% (w i)))
    (hw_li : ∀ y ∈ U₀, LinearIndependent ℝ (fun i ↦ w i y)) (j : Fin 3) :
    CMDiff[U₀] ∞ (T% fun y ↦ InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ w i y) j) := by
  intro y hy
  have hv (i : Fin 3) : CMDiffAt ∞ (T% (w i)) y :=
    (hw_cmd i).contMDiffAt (hU₀.mem_nhds hy)
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.gramSchmidtNormed_bundle (I := I₀) (F := E₀)
    (V := fun y : M₀ ↦ TangentSpace I₀ y) (n := ∞) (v := w) (j := j)
  · exact fun i _ ↦ hv i
  · exact (hw_li y hy).comp (Subtype.val : Iic j → Fin 3) Subtype.val_injective

/-- Around any point `x₀ : M` of a smooth isometric immersion `f : M → M₀` between smooth
Riemannian manifolds of dimensions `2` and `3`, there exists a local adapted orthonormal frame
`{b^1, b^2, b^3}` on an open neighborhood `U₀` of `f x₀` and `{b_z^1, b_z^2}` on an open
neighborhood `U` of `x₀`. -/
theorem exists_adaptedOrthonormalFrameOn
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
    (hdim : Module.finrank ℝ E = 2) (hdim₀ : Module.finrank ℝ E₀ = 3)
    {f : M → M₀} (hf : IsIsometricImmersion I I₀ ∞ f) (x₀ : M) :
    ∃ (U : Set M) (U₀ : Set M₀),
      x₀ ∈ U ∧ Nonempty (AdaptedOrthonormalFrameOn I I₀ f U U₀) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨U₁, hU₁, hx₀U₁, bz_raw, hbz_frame, hbz_orth⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (n := ∞)
      (F := E) (V := fun x : M ↦ TangentSpace I x) x₀
  let bz : Fin 2 → Π x : M, TangentSpace I x := fun i ↦ bz_raw (finCongr hdim.symm i)
  have hbz_cmd (i : Fin 2) : CMDiff[U₁] ∞ (T% (bz i)) :=
    hbz_frame.contMDiffOn (finCongr hdim.symm i)
  have hbz_orth' (x : M) (hx : x ∈ U₁) : Orthonormal ℝ (fun i ↦ bz i x) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    simpa [bz] using (orthonormal_iff_ite.mp (hbz_orth x hx))
      (finCongr hdim.symm i) (finCongr hdim.symm j)
  let y₀ := f x₀
  let φ := extChartAt I x₀
  let χ := extChartAt I₀ y₀
  let ξ₀ := φ x₀
  let γ : E → E₀ := writtenInExtChartAt I I₀ x₀ f
  let W_E : Set E := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' χ.source)
  have hW_E : IsOpen W_E :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) ((isOpen_extChartAt_source y₀).preimage hf.contMDiff.continuous)
  have hξ₀ : ξ₀ ∈ W_E := by
    refine ⟨mem_extChartAt_target x₀, ?_⟩
    rw [mem_preimage, mem_preimage, φ.left_inv (mem_extChartAt_source x₀)]
    exact mem_extChartAt_source y₀
  have hγ_cmd : ContDiffOn ℝ ∞ γ W_E := by
    have h1 : ContMDiffOn I I₀ ∞ f (φ.source ∩ f ⁻¹' χ.source) := hf.contMDiff.contMDiffOn
    have h2 := (contMDiffOn_iff_of_subset_source' (x := x₀) (y := y₀)
      (s := φ.source ∩ f ⁻¹' χ.source) inter_subset_left (fun _ hz ↦ hz.2)).1 h1
    rw [PartialEquiv.image_source_inter_eq'] at h2
    simpa only [γ, writtenInExtChartAt, I.range_eq_univ, inter_univ] using h2
  have hDγ_inj : Function.Injective (fderiv ℝ γ ξ₀) := by
    have hmd : MDiffAt f x₀ := (hf.contMDiff x₀).mdifferentiableAt (by simp)
    have hconj : mfderiv I I₀ f x₀ = fderiv ℝ γ ξ₀ :=
      hmd.mfderiv_eq_fderiv_extChartAt_conj rfl
    intro u₁ u₂ hu
    rw [← hconj] at hu
    exact hf.mfderiv_injective x₀ hu
  -- Pick `n₀ ∉ range (Dγ(ξ₀))` and thicken `γ` to a local diffeomorphism `Φ(ξ, t) = γ(ξ) + t • n₀`.
  have hR_ne_top : LinearMap.range (fderiv ℝ γ ξ₀).toLinearMap ≠ ⊤ := by
    intro htop
    have hle := LinearMap.finrank_range_le (fderiv ℝ γ ξ₀).toLinearMap
    rw [htop, finrank_top, hdim, hdim₀] at hle
    omega
  have hex_n₀ : ∃ n₀ : E₀, n₀ ∉ LinearMap.range (fderiv ℝ γ ξ₀).toLinearMap := by
    by_contra! h
    exact hR_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  let Φ : E × ℝ → E₀ := fun p ↦ γ p.1 + p.2 • n₀
  have hΦ_cmd : ContDiffOn ℝ ∞ Φ (W_E ×ˢ Set.univ) :=
    (hγ_cmd.comp contDiffOn_fst (fun _ hp ↦ (Set.mem_prod.mp hp).1)).add
      (contDiffOn_snd.smul contDiffOn_const)
  let L : E × ℝ →L[ℝ] E₀ :=
    (fderiv ℝ γ ξ₀).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight n₀
  have hΦ_deriv : HasFDerivAt Φ L (ξ₀, (0 : ℝ)) := by
    have hγ_at : HasFDerivAt γ (fderiv ℝ γ ξ₀) ξ₀ :=
      ((hγ_cmd.contDiffAt (hW_E.mem_nhds hξ₀)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hγ_at.comp (ξ₀, (0 : ℝ)) (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun p : E × ℝ ↦ p.2 • n₀)
        ((ContinuousLinearMap.snd ℝ E ℝ).smulRight n₀) (ξ₀, (0 : ℝ)) :=
      ((ContinuousLinearMap.snd ℝ E ℝ).smulRight n₀).hasFDerivAt
    exact h1.add h2
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hut
    have heq : fderiv ℝ γ ξ₀ u + t • n₀ = 0 := hut
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero] at heq
      have hu : u = 0 := hDγ_inj (heq.trans (map_zero _).symm)
      rw [hu, ht]
      rfl
    · exfalso
      apply hn₀
      refine ⟨(-t⁻¹) • u, ?_⟩
      change fderiv ℝ γ ξ₀ ((-t⁻¹) • u) = n₀
      rw [map_smul, show fderiv ℝ γ ξ₀ u = -(t • n₀) from eq_neg_of_add_eq_zero_left heq,
        smul_neg, smul_smul, neg_mul, inv_mul_cancel₀ ht, neg_one_smul, neg_neg]
  have hL_bij : Function.Bijective L := by
    have hfin : Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E₀ := by
      rw [Module.finrank_prod, hdim, Module.finrank_self, hdim₀]
    exact ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hL_inj⟩
  let eL : (E × ℝ) ≃L[ℝ] E₀ :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have heL : (eL : E × ℝ →L[ℝ] E₀) = fderiv ℝ Φ (ξ₀, (0 : ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    rw [hΦ_deriv.fderiv]
    rfl
  obtain ⟨Θ, hΘ_eq, hξ₀_src, hΘ_src, hΘ_inv⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hΦ_cmd (hW_E.prod isOpen_univ) ⟨hξ₀, trivial⟩ (by simp) heL
  -- Local retraction `r y = φ.symm (Θ.symm (χ y)).1` and smooth ambient vector fields `w j`.
  let U₀_pre : Set M₀ := χ.source ∩ χ ⁻¹' Θ.target
  have hU₀_pre : IsOpen U₀_pre :=
    (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) Θ.open_target
  have hχy₀ : χ y₀ = Θ (ξ₀, (0 : ℝ)) := by
    rw [hΘ_eq]
    dsimp only [Φ, γ, writtenInExtChartAt, ξ₀, y₀, φ, χ]
    simp only [Function.comp_apply, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀),
      zero_smul, add_zero]
  have hy₀_pre : y₀ ∈ U₀_pre := by
    refine ⟨mem_extChartAt_source y₀, ?_⟩
    rw [mem_preimage, hχy₀]
    exact Θ.map_source hξ₀_src
  let r : M₀ → M := fun y ↦ φ.symm (Θ.symm (χ y)).1
  have hr_maps : Set.MapsTo r U₀_pre (φ.source ∩ f ⁻¹' χ.source) := by
    intro y hy
    have hmemW : (Θ.symm (χ y)).1 ∈ W_E := (hΘ_src (Θ.map_target hy.2)).1
    refine ⟨?_, hmemW.2⟩
    simpa only [extChartAt_source] using φ.map_target hmemW.1
  have hr_cmd : ContMDiffOn I₀ I ∞ r U₀_pre := by
    have hχ : ContMDiffOn I₀ 𝓘(ℝ, E₀) ∞ χ U₀_pre :=
      contMDiffOn_extChartAt.mono (inter_subset_left.trans (by simp [χ]))
    have h1 : ContMDiffOn I₀ 𝓘(ℝ, E) ∞ (fun y ↦ (Θ.symm (χ y)).1) U₀_pre :=
      (contDiff_fst.comp_contDiffOn hΘ_inv).contMDiffOn.comp hχ inter_subset_right
    exact (contMDiffOn_extChartAt_symm x₀).comp h1 fun y hy ↦ (hΘ_src (Θ.map_target hy.2)).1.1
  let U₀₁ : Set M₀ := U₀_pre ∩ r ⁻¹' U₁
  have hU₀₁ : IsOpen U₀₁ :=
    hr_cmd.continuousOn.isOpen_inter_preimage hU₀_pre hU₁
  have hr_y₀ : r y₀ = x₀ := by
    simp only [r, hχy₀, Θ.left_inv hξ₀_src, ξ₀, φ.left_inv (mem_extChartAt_source x₀)]
  have hy₀₁ : y₀ ∈ U₀₁ := ⟨hy₀_pre, by rwa [mem_preimage, hr_y₀]⟩
  let e₀ := trivializationAt E₀ (TangentSpace I₀) y₀
  have hU₀₁_base : U₀₁ ⊆ e₀.baseSet := fun y hy ↦ by simpa [e₀, χ] using hy.1.1
  let w : Fin 3 → Π y : M₀, TangentSpace I₀ y := fun j y ↦
    match j with
    | ⟨0, _⟩ => e₀.symmL ℝ y (mvfderiv I (χ ∘ f) (r y) (bz 0 (r y)))
    | ⟨1, _⟩ => e₀.symmL ℝ y (mvfderiv I (χ ∘ f) (r y) (bz 1 (r y)))
    | ⟨2, _⟩ => e₀.symmL ℝ y n₀
  have hw_cmd (j : Fin 3) : CMDiff[U₀₁] ∞ (T% (w j)) := by
    have htan (i : Fin 2) :
        ContMDiffOn I₀ I.tangent ∞ (fun y ↦ TotalSpace.mk' E (r y) (bz i (r y))) U₀₁ :=
      fun y hy ↦ (hbz_cmd i (r y) hy.2).comp y (hr_cmd.mono inter_subset_left y hy)
        fun _ hz ↦ hz.2
    have hderiv_at (i : Fin 2) :
        ContMDiffOn I₀ 𝓘(ℝ, E₀) ∞ (fun y ↦ mvfderiv I (χ ∘ f) (r y) (bz i (r y))) U₀₁ := by
      intro y hy
      have hcf_at : ContMDiffAt I 𝓘(ℝ, E₀) ∞ (χ ∘ f) (r y) := by
        have hsrc : f (r y) ∈ χ.source := (hr_maps hy.1).2
        exact (contMDiffAt_extChartAt' (I := I₀) (n := ∞)
          (by simpa [χ] using hsrc)).comp (r y) (hf.contMDiff (r y))
      have happly : ContMDiffAt I.tangent 𝓘(ℝ, E₀) ∞
          (fun q : TangentBundle I M ↦ mvfderiv I (χ ∘ f) q.1 q.2) ⟨r y, bz i (r y)⟩ :=
        hcf_at.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)
      exact happly.comp_contMDiffWithinAt y (htan i y hy)
    fin_cases j
    · exact contMDiffOn_symmL_apply e₀ hU₀₁ hU₀₁_base (hderiv_at 0)
    · exact contMDiffOn_symmL_apply e₀ hU₀₁ hU₀₁_base (hderiv_at 1)
    · exact contMDiffOn_symmL_apply e₀ hU₀₁ hU₀₁_base contMDiffOn_const
  -- Linear independence at `y₀`, propagated to an open neighborhood `U₀ ⊆ U₀₁` by `det ≠ 0`.
  let vE : Fin 3 → M₀ → E₀ := fun j y ↦ e₀.continuousLinearMapAt ℝ y (w j y)
  have hvE_li_y₀ : LinearIndependent ℝ (fun j : Fin 3 ↦ vE j y₀) := by
    have hy₀_base : y₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀
    have hvE0 : vE 0 y₀ = mvfderiv I (χ ∘ f) x₀ (bz 0 x₀) := by
      dsimp only [vE, w]
      rw [e₀.continuousLinearMapAt_symmL hy₀_base, hr_y₀]
    have hvE1 : vE 1 y₀ = mvfderiv I (χ ∘ f) x₀ (bz 1 x₀) := by
      dsimp only [vE, w]
      rw [e₀.continuousLinearMapAt_symmL hy₀_base, hr_y₀]
    have hvE2 : vE 2 y₀ = n₀ := by
      dsimp only [vE, w]
      rw [e₀.continuousLinearMapAt_symmL hy₀_base]
    have hγ_diff : DifferentiableAt ℝ γ ξ₀ :=
      ((hγ_cmd.contDiffAt (hW_E.mem_nhds hξ₀)).differentiableAt (by simp))
    have hconj (u : TangentSpace I x₀) :
        mvfderiv I (χ ∘ f) x₀ u = fderiv ℝ γ ξ₀ (mvfderiv I φ x₀ u) := by
      have h1 : mfderiv I 𝓘(ℝ, E₀) (χ ∘ f) x₀ =
          (fderiv ℝ ((χ ∘ f) ∘ φ.symm) (φ x₀)).comp (mfderiv I 𝓘(ℝ, E) φ x₀) :=
        TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (mem_extChartAt_source x₀) hγ_diff
      exact DFunLike.congr_fun h1 u
    have hT_inj : Function.Injective (mvfderiv I (χ ∘ f) x₀) := by
      have hmd_χ := mdifferentiableAt_extChartAt (I := I₀) (x := y₀) (mem_chart_source H₀ y₀)
      have hmd_f : MDiffAt f x₀ := (hf.contMDiff x₀).mdifferentiableAt (by simp)
      have hinv_χ := isInvertible_mfderiv_extChartAt (I := I₀) (x := y₀) (mem_extChartAt_source y₀)
      change Function.Injective (mfderiv I 𝓘(ℝ, E₀) (χ ∘ f) x₀)
      rw [mfderiv_comp x₀ hmd_χ hmd_f, ContinuousLinearMap.coe_comp]
      exact hinv_χ.injective.comp (hf.mfderiv_injective x₀)
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : mvfderiv I (χ ∘ f) x₀ (c 0 • bz 0 x₀ + c 1 • bz 1 x₀) + c 2 • n₀ = 0 := by
      simpa only [Fin.sum_univ_three, hvE0, hvE1, hvE2, map_add, map_smul] using hc
    have h2_mem : (c 2) • n₀ ∈ LinearMap.range (fderiv ℝ γ ξ₀).toLinearMap := by
      refine ⟨-(mvfderiv I φ x₀ (c 0 • bz 0 x₀ + c 1 • bz 1 x₀)), ?_⟩
      change fderiv ℝ γ ξ₀ (-(mvfderiv I φ x₀ (c 0 • bz 0 x₀ + c 1 • bz 1 x₀))) = c 2 • n₀
      rw [map_neg, ← hconj, eq_neg_of_add_eq_zero_left hsum, neg_neg]
    have hc2 : c 2 = 0 := by
      by_contra hne
      apply hn₀
      exact (Submodule.smul_mem_iff _ hne).mp h2_mem
    have h01 : c 0 • bz 0 x₀ + c 1 • bz 1 x₀ = 0 := by
      rw [hc2, zero_smul, add_zero] at hsum
      exact hT_inj (hsum.trans (map_zero _).symm)
    have hc01 := (Fintype.linearIndependent_iff.mp (hbz_orth' x₀ hx₀U₁).linearIndependent)
      (fun i : Fin 2 ↦ c i.castSucc) (by rw [Fin.sum_univ_two]; exact h01)
    intro j
    fin_cases j
    · exact hc01 0
    · exact hc01 1
    · exact hc2
  let B₀ : Module.Basis (Fin 3) ℝ E₀ := (Module.finBasis ℝ E₀).reindex (finCongr hdim₀)
  let mat : M₀ → Matrix (Fin 3) (Fin 3) ℝ := fun y i j ↦ B₀.repr (vE j y) i
  let detFn : M₀ → ℝ := fun y ↦ (mat y).det
  have hvE_cont (j : Fin 3) : ContinuousOn (vE j) U₀₁ :=
    continuousOn_continuousLinearMapAt_apply hU₀₁_base (hw_cmd j)
  have hdet_cont : ContinuousOn detFn U₀₁ := by
    simp only [detFn, Matrix.det_apply']
    refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul ?_
    exact continuousOn_finsetProd _ fun i _ ↦
      (B₀.coord (σ i)).continuous_of_finiteDimensional.comp_continuousOn (hvE_cont i)
  have hdet_y₀ : detFn y₀ ≠ 0 := by
    have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E₀ := by rw [Fintype.card_fin, hdim₀]
    let B₁ := basisOfLinearIndependentOfCardEqFinrank hvE_li_y₀ hcard
    have hmul := congrArg Matrix.det (B₀.toMatrix_mul_toMatrix_flip B₁)
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    have hmat_inv : (B₀.toMatrix B₁).det ≠ 0 := left_ne_zero_of_mul_eq_one hmul
    have hmat_eq : B₀.toMatrix B₁ = mat y₀ := by
      ext i j
      simp [mat, B₀.toMatrix_apply, B₁, coe_basisOfLinearIndependentOfCardEqFinrank]
    rwa [hmat_eq] at hmat_inv
  let U₀ : Set M₀ := U₀₁ ∩ detFn ⁻¹' {0}ᶜ
  have hU₀ : IsOpen U₀ :=
    hdet_cont.isOpen_inter_preimage hU₀₁ isOpen_compl_singleton
  have hy₀U₀ : y₀ ∈ U₀ := ⟨hy₀₁, hdet_y₀⟩
  have hw_li (y : M₀) (hy : y ∈ U₀) : LinearIndependent ℝ (fun j : Fin 3 ↦ w j y) := by
    have hdet : (mat y).det ≠ 0 := hy.2
    have hvE_li : LinearIndependent ℝ (fun j : Fin 3 ↦ vE j y) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmc : (mat y).mulVec c = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, mat, Pi.zero_apply]
        have := congrArg (B₀.coord i) hc
        simpa [map_sum, map_smul, smul_eq_mul, mul_comm] using this
      exact fun i ↦ congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hmc) i
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmap := congrArg (e₀.continuousLinearMapAt ℝ y) hc
    rw [map_sum, map_zero] at hmap
    simp_rw [map_smul] at hmap
    exact Fintype.linearIndependent_iff.mp hvE_li c hmap
  let U : Set M := U₁ ∩ (φ.source ∩ (fun x ↦ (φ x, (0 : ℝ))) ⁻¹' Θ.source) ∩ f ⁻¹' U₀
  have hU_φΘ : IsOpen (φ.source ∩ (fun x ↦ (φ x, (0 : ℝ))) ⁻¹' Θ.source) :=
    ((continuousOn_extChartAt x₀).prodMk continuousOn_const).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) Θ.open_source
  have hU : IsOpen U :=
    ((hU₁.inter hU_φΘ).inter (hU₀.preimage hf.contMDiff.continuous))
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀U₁, ⟨mem_extChartAt_source x₀, hξ₀_src⟩⟩, hy₀U₀⟩
  have hfU : Set.MapsTo f U U₀ := fun _ hx ↦ hx.2
  -- Orthonormalize `{w 0, w 1, w 2}` on `U₀`.
  let b : Fin 3 → Π y : M₀, TangentSpace I₀ y := fun j y ↦
    InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ w i y) j
  have hb_cmd (j : Fin 3) : CMDiff[U₀] ∞ (T% (b j)) :=
    contMDiffOn_gramSchmidtNormed_fin3 hU₀ (fun i ↦ (hw_cmd i).mono inter_subset_left) hw_li j
  have hb_orth (y : M₀) (hy : y ∈ U₀) : Orthonormal ℝ (fun j ↦ b j y) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (hw_li y hy)
  have hbz_cmd' (i : Fin 2) : CMDiff[U] ∞ (T% (bz i)) :=
    (hbz_cmd i).mono (fun _ hx ↦ hx.1.1)
  have hbz_orth'' (x : M) (hx : x ∈ U) : Orthonormal ℝ (fun i ↦ bz i x) :=
    hbz_orth' x hx.1.1
  have hadapt (x : M) (hx : x ∈ U) (i : Fin 2) :
      mfderiv I I₀ f x (bz i x) = b i.castSucc (f x) := by
    have hx_φ : x ∈ φ.source := hx.1.2.1
    have hx_Θ : (φ x, (0 : ℝ)) ∈ Θ.source := hx.1.2.2
    have hfx_U₀ : f x ∈ U₀ := hx.2
    have hfx_χ : f x ∈ χ.source := hfx_U₀.1.1.1
    have hχfx : χ (f x) = Θ (φ x, (0 : ℝ)) := by
      rw [hΘ_eq]
      change extChartAt I₀ (f x₀) (f x) = Φ (φ x, (0 : ℝ))
      dsimp only [Φ, γ, writtenInExtChartAt, φ]
      simp only [Function.comp_apply, (extChartAt I x₀).left_inv hx_φ, zero_smul, add_zero]
    have hrfx : r (f x) = x := by
      simp [r, hχfx, Θ.left_inv hx_Θ, φ.left_inv hx_φ]
    have hfx_base : f x ∈ e₀.baseSet := by simpa [e₀, χ] using hfx_χ
    have hw_eq (k : Fin 2) : w k.castSucc (f x) = mfderiv I I₀ f x (bz k x) := by
      have hmd_χ : MDiffAt χ (f x) := mdifferentiableAt_extChartAt (by simpa [χ] using hfx_χ)
      have hmd_f : MDiffAt f x := (hf.contMDiff x).mdifferentiableAt (by simp)
      have hclm : e₀.continuousLinearMapAt ℝ (f x) = mfderiv I₀ 𝓘(ℝ, E₀) χ (f x) :=
        TangentBundle.continuousLinearMapAt_trivializationAt (by simpa [χ] using hfx_χ)
      have hwk : w k.castSucc (f x) =
          e₀.symmL ℝ (f x) (mvfderiv I (χ ∘ f) (r (f x)) (bz k (r (f x)))) := by
        fin_cases k <;> rfl
      have hmvf : mvfderiv I (χ ∘ f) (r (f x)) (bz k (r (f x))) =
          e₀.continuousLinearMapAt ℝ (f x) (mfderiv I I₀ f x (bz k x)) := by
        rw [hrfx, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply x hmd_χ hmd_f (bz k x)]
        exact DFunLike.congr_fun hclm.symm (mfderiv I I₀ f x (bz k x))
      have hsymm := e₀.symmL_continuousLinearMapAt (R := ℝ) hfx_base (mfderiv I I₀ f x (bz k x))
      rw [hwk, hmvf, hsymm]
    have hw0 : w 0 (f x) = mfderiv I I₀ f x (bz 0 x) := hw_eq 0
    have hw1 : w 1 (f x) = mfderiv I I₀ f x (bz 1 x) := hw_eq 1
    have h0_norm : ‖w 0 (f x)‖ = 1 := by
      rw [hw0, hf.norm_mfderiv, (hbz_orth'' x hx).norm_eq_one 0]
    have h1_norm : ‖w 1 (f x)‖ = 1 := by
      rw [hw1, hf.norm_mfderiv, (hbz_orth'' x hx).norm_eq_one 1]
    have h01 : inner ℝ (w 0 (f x)) (w 1 (f x)) = 0 := by
      rw [hw0, hw1, hf.inner_mfderiv]
      simpa using (orthonormal_iff_ite.mp (hbz_orth'' x hx)) 0 1
    rw [← hw_eq i]
    exact (gramSchmidtNormed_eq_self_of_orthonormal_prefix (w := fun k ↦ w k (f x))
      h0_norm h1_norm h01 i).symm
  exact ⟨U, U₀, hx₀U, ⟨AdaptedOrthonormalFrameOn.mkOfOrthonormal hdim hdim₀ hU hU₀ hfU b hb_cmd
    hb_orth bz hbz_cmd' hbz_orth'' hadapt⟩⟩

end FrameExistence

end Papers.arxiv_2405_11562
