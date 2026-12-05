module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01101.DistributionalCalculus

import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Pointwise-to-Weak Bridges & Open-Set Green Identities (`arXiv:2402.01101v1`)

Provides continuity of `mgradient`, `affineGrad`, `laplaceBeltrami`, and `affineLaplacian` on open
domains, integrability helpers, pointwise-to-weak bridges for `C²(Ω)` weights
(`isWeakAffineLaplacianLe_of_le`, `isWeakAffineLaplacianGe_of_ge`,
`isWeakNegAffineDivWeightedGradGe_of_ge`), and affine Green's first identity for `ψ ∈ C¹(Ω)` paired
with `φ ∈ C²_c(Ω)`.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section IntegrabilityToolsRiemannian

/-- Integrability of `V^c * η * f` for continuous `u`, compactly supported continuous `η` in `Ω`,
and `f` continuous on `Ω`. -/
theorem integrable_exp_mul_mul_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (c : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u η f : M → ℝ} (hu : Continuous u) (hη : Continuous η)
    (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω) (hf : ContinuousOn f Ω) :
    Integrable (fun x ↦ Real.exp (c * u x) * η x * f x)
      (TauCeti.riemannianVolume I M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
  · have hexp : ContinuousOn (fun x ↦ Real.exp (c * u x)) Ω :=
      (Real.continuous_exp.comp (continuous_const.mul hu)).continuousOn
    exact (hexp.mul hη.continuousOn).mul hf
  · simp [image_eq_zero_of_notMem_tsupport hx]

end IntegrabilityToolsRiemannian

section ContinuityOnOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Continuity of `mgradient I f` as a tangent-bundle section on an open set `Ω` where `f`
is `C¹`. -/
theorem continuousOn_mgradient {Ω : Set M} (hΩ : IsOpen Ω)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f Ω) :
    ContinuousOn (T% (TauCeti.Manifold.mgradient I f)) Ω := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := 1) (by simp)
  intro y hy
  have hf1 : ContMDiffAt I 𝓘(ℝ) (0 + 1) f y := by
    rw [zero_add]
    exact hf.contMDiffAt (hΩ.mem_nhds hy)
  exact (TauCeti.Manifold.contMDiffAt_mgradient (n := 0) hf1).continuousAt.continuousWithinAt

/-- Continuity of `affineGrad I lam mu u w` as a tangent-bundle section on an open set `Ω`
where `u` and `w` are `C¹`. -/
theorem continuousOn_affineGrad (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u w : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) :
    ContinuousOn (T% (affineGrad I lam mu u w)) Ω := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro y hy
  have hu1 : ContMDiffAt I 𝓘(ℝ) 1 u y := hu.contMDiffAt (hΩ.mem_nhds hy)
  have hw1 : ContMDiffAt I 𝓘(ℝ) 1 w y := hw.contMDiffAt (hΩ.mem_nhds hy)
  have hexp : ContMDiffAt I 𝓘(ℝ) 0 (fun z ↦ Real.exp ((mu - lam) * u z)) y :=
    ((Real.contDiff_exp.contDiffAt.of_le le_top).comp_contMDiffAt
      (contMDiffAt_const.mul hu1)).of_le (by simp)
  have hgw : ContMDiffAt I I.tangent 0 (T% (TauCeti.Manifold.mgradient I w)) y := by
    let _ : IsManifold I (0 + 1) M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := 1) (by simp)
    exact TauCeti.Manifold.contMDiffAt_mgradient (n := 0) (by simpa using hw1)
  have hfun : affineGrad I lam mu u w =
      fun z ↦ Real.exp ((mu - lam) * u z) • TauCeti.Manifold.mgradient I w z := by
    funext z; exact affineGrad_def I lam mu u w z
  rw [hfun]
  exact (ContMDiffAt.smul_section hexp hgw).continuousAt.continuousWithinAt

/-- Continuity of `TauCeti.Manifold.laplaceBeltrami I ρ` on an open set `Ω` where `ρ` is `C²`. -/
theorem continuousOn_laplaceBeltrami [T2Space M] {Ω : Set M} (hΩ : IsOpen Ω)
    {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω) :
    ContinuousOn (TauCeti.Manifold.laplaceBeltrami I ρ) Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro y hy
  obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq (n := (2 : ℕ∞))
    (by simpa using hρ) (hΩ.mem_nhds hy)
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.mp hG
  have hG2 : ContMDiff I 𝓘(ℝ) 2 (G : M → ℝ) := by simpa using G.contMDiff
  have hloc : TauCeti.Manifold.laplaceBeltrami I ρ =ᶠ[𝓝 y]
      TauCeti.Manifold.laplaceBeltrami I (G : M → ℝ) := by
    filter_upwards [hUo.mem_nhds hyU] with z hz
    have hgrad_eq : ∀ᶠ w in 𝓝 z,
        TauCeti.Manifold.mgradient I ρ w = TauCeti.Manifold.mgradient I (G : M → ℝ) w := by
      filter_upwards [hUo.mem_nhds hz] with w hw
      have hGw : (G : M → ℝ) =ᶠ[𝓝 w] ρ :=
        Filter.eventually_of_mem (hUo.mem_nhds hw) fun t ht ↦ hUsub ht
      simp [TauCeti.Manifold.mgradient_def, hGw.mvfderiv_eq]
    have hGgrad : ContMDiff I I.tangent 1 (T% (TauCeti.Manifold.mgradient I (G : M → ℝ))) :=
      TauCeti.Manifold.contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
    have hGdiff : MDiffAt (T% (TauCeti.Manifold.mgradient I (G : M → ℝ))) z :=
      (hGgrad z).mdifferentiableAt one_ne_zero
    have hRdiff : MDiffAt (T% (TauCeti.Manifold.mgradient I ρ)) z := by
      refine hGdiff.congr_of_eventuallyEq ?_
      filter_upwards [hgrad_eq] with w hw
      simp [hw]
    rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.laplaceBeltrami_def,
      TauCeti.Manifold.divergence_def, TauCeti.Manifold.divergence_def]
    congr 1
    have hcd :=
      (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    exact congrArg ContinuousLinearMap.toLinearMap
      (hcd.congr_of_eventuallyEq hRdiff hGdiff Filter.univ_mem hgrad_eq)
  have hcontG : ContinuousAt (TauCeti.Manifold.laplaceBeltrami I (G : M → ℝ)) y :=
    (TauCeti.Manifold.continuous_laplaceBeltrami hG2).continuousAt
  exact (hcontG.congr_of_eventuallyEq hloc).continuousWithinAt

/-- Continuity of `affineLaplacian I lam mu u ρ` on an open set `Ω` where `u` is `C¹` and `ρ`
is `C²`. -/
theorem continuousOn_affineLaplacian [T2Space M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u Ω) (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω) :
    ContinuousOn (affineLaplacian I lam mu u ρ) Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hfun : affineLaplacian I lam mu u ρ = fun x ↦
      Real.exp ((mu - lam) * u x) * (TauCeti.Manifold.laplaceBeltrami I ρ x +
        (2 * mu + (Module.finrank ℝ E : ℝ) * lam) *
          inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I ρ x)) := by
    funext x; exact affineLaplacian_def I lam mu u ρ x
  rw [hfun]
  have hexp : ContinuousOn (fun x ↦ Real.exp ((mu - lam) * u x)) Ω :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu.continuousOn)
  have hgu : ContinuousOn (T% (TauCeti.Manifold.mgradient I u)) Ω :=
    continuousOn_mgradient hΩ hu
  have hgρ : ContinuousOn (T% (TauCeti.Manifold.mgradient I ρ)) Ω :=
    continuousOn_mgradient hΩ (hρ.of_le one_le_two)
  exact hexp.mul ((continuousOn_laplaceBeltrami hΩ hρ).add
    (continuousOn_const.mul (hgu.inner_bundle hgρ)))

end ContinuityOnOpen

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem affine_ibp_on_tsupport (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω) :
    ∫ x, Real.exp (affineTau E lam mu * u x) * η x * affineLaplacian I lam mu u ρ x
      ∂TauCeti.riemannianVolume I M =
      -∫ x, inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let Y : Π x : M, TangentSpace I x :=
    fun x ↦ Real.exp (affineTau E lam mu * u x) • (η x • affineGrad I lam mu u ρ x)
  have hYsupp : tsupport (α := E) Y ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦
      hx (show Y x = 0 by simp [Y, h0])) (isClosed_tsupport η)
  have hYc : HasCompactSupport (β := E) Y :=
    hηc.of_isClosed_subset (isClosed_tsupport (α := E) Y) hYsupp
  have hY : ContMDiff I I.tangent 1 (T% Y) := by
    intro x
    by_cases hx : x ∈ Ω
    · have hρ2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) ρ x := by
        rw [one_add_one_eq_two]; exact hρ.contMDiffAt (hΩ.mem_nhds hx)
      have hgradρ := TauCeti.Manifold.contMDiffAt_mgradient hρ2
      have hexp1 : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.exp (affineTau E lam mu * u y)) x :=
        (Real.contDiff_exp.contDiffAt.of_le le_top).comp_contMDiffAt
          (contMDiffAt_const.mul (hu x))
      have hexp2 : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.exp ((mu - lam) * u y)) x :=
        (Real.contDiff_exp.contDiffAt.of_le le_top).comp_contMDiffAt
          (contMDiffAt_const.mul (hu x))
      have hYeq : Y = fun y ↦
          (Real.exp (affineTau E lam mu * u y) * (η y * Real.exp ((mu - lam) * u y))) •
            TauCeti.Manifold.mgradient I ρ y := by
        funext y
        simp only [Y, affineGrad_def, smul_smul]
      rw [hYeq]
      exact ContMDiffAt.smul_section (hexp1.mul ((hη x).mul hexp2)) hgradρ
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      have h0 : ContMDiffAt I I.tangent 1
          (T% (TauCeti.Manifold.mgradient I (fun _ : M ↦ (0 : ℝ)))) x :=
        (TauCeti.Manifold.contMDiff_mgradient (n := 1) (f := fun _ : M ↦ (0 : ℝ))
          contMDiff_const) x
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hxη] with y hy
      have hη0y : η y = 0 := image_eq_zero_of_notMem_tsupport hy
      have hg0 : TauCeti.Manifold.mgradient I (fun _ : M ↦ (0 : ℝ)) y = 0 :=
        congrFun (TauCeti.Manifold.mgradient_const (I := I) 0) y
      simp [Y, hη0y, hg0]
  have hdiv0 := TauCeti.Manifold.integral_divergence_eq_zero hY hYc
  have hpt (x : M) :
      TauCeti.Manifold.divergence I Y x =
        Real.exp (affineTau E lam mu * u x) * η x * affineLaplacian I lam mu u ρ x +
          inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) := by
    by_cases hx : x ∈ Ω
    · have hρ2 : ContMDiffAt I 𝓘(ℝ) (1 + 1) ρ x := by
        rw [one_add_one_eq_two]; exact hρ.contMDiffAt (hΩ.mem_nhds hx)
      have hρgrad : MDiffAt (T% (affineGrad I lam mu u ρ)) x := by
        have hgradρ := TauCeti.Manifold.contMDiffAt_mgradient (n := 1) hρ2
        have hexp2 : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.exp ((mu - lam) * u y)) x :=
          (Real.contDiff_exp.contDiffAt.of_le le_top).comp_contMDiffAt
            (contMDiffAt_const.mul (hu x))
        have hfun : affineGrad I lam mu u ρ =
            fun y ↦ Real.exp ((mu - lam) * u y) • TauCeti.Manifold.mgradient I ρ y := by
          funext y; exact affineGrad_def I lam mu u ρ y
        rw [hfun]
        exact (ContMDiffAt.smul_section hexp2 hgradρ).mdifferentiableAt one_ne_zero
      have heta : MDifferentiableAt I 𝓘(ℝ) η x := (hη x).mdifferentiableAt one_ne_zero
      have hud : MDifferentiableAt I 𝓘(ℝ) u x := (hu x).mdifferentiableAt one_ne_zero
      have hmul : MDiffAt (T% (fun y ↦ η y • affineGrad I lam mu u ρ y)) x :=
        (ContMDiffAt.smul_section (hη x) (by
          have hgradρ := TauCeti.Manifold.contMDiffAt_mgradient (n := 1) hρ2
          have hexp2 : ContMDiffAt I 𝓘(ℝ) 1 (fun y ↦ Real.exp ((mu - lam) * u y)) x :=
            (Real.contDiff_exp.contDiffAt.of_le le_top).comp_contMDiffAt
              (contMDiffAt_const.mul (hu x))
          have hfun : affineGrad I lam mu u ρ =
              fun y ↦ Real.exp ((mu - lam) * u y) • TauCeti.Manifold.mgradient I ρ y := by
            funext y; exact affineGrad_def I lam mu u ρ y
          rw [hfun]
          exact ContMDiffAt.smul_section hexp2 hgradρ)).mdifferentiableAt one_ne_zero
      have hYeq : Y = fun y ↦
          Real.exp (affineTau E lam mu * u y) • (η y • affineGrad I lam mu u ρ y) := rfl
      rw [hYeq, ← exp_mul_affineDiv_eq_divergence I lam mu hud hmul]
      change Real.exp (affineTau E lam mu * u x) *
          affineDiv I lam mu u (η • affineGrad I lam mu u ρ) x = _
      rw [affineDiv_smul_function I lam mu u η (affineGrad I lam mu u ρ) x heta hρgrad]
      have had : affineDiv I lam mu u (affineGrad I lam mu u ρ) x =
          affineLaplacian I lam mu u ρ x := by
        have hlc : TauCeti.Manifold.divergence I (affineGrad I lam mu u ρ) x =
            Real.exp ((mu - lam) * u x) * (TauCeti.Manifold.laplaceBeltrami I ρ x +
              (mu - lam) * inner ℝ (TauCeti.Manifold.mgradient I u x)
                (TauCeti.Manifold.mgradient I ρ x)) := by
          let w : M → ℝ := Real.exp ∘ fun y ↦ (mu - lam) * u y
          have hmu : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (mu - lam) * u y) x :=
            (mdifferentiableAt_const (c := mu - lam)).mul hud
          have hw : MDifferentiableAt I 𝓘(ℝ) w x :=
            Real.differentiable_exp.comp_mdifferentiableAt (I := I) hmu
          have hgradρ := TauCeti.Manifold.contMDiffAt_mgradient (n := 1) hρ2
          have hgradd : MDiffAt (T% (TauCeti.Manifold.mgradient I ρ)) x :=
            hgradρ.mdifferentiableAt one_ne_zero
          have hwgrad : TauCeti.Manifold.mgradient I w x =
              ((mu - lam) * w x) • TauCeti.Manifold.mgradient I u x := by
            have hcomp := TauCeti.Manifold.mgradient_comp_hasDerivAt
              (f := fun y ↦ (mu - lam) * u y) (Real.hasDerivAt_exp ((mu - lam) * u x)) hmu
            have hconst : TauCeti.Manifold.mgradient I (fun y ↦ (mu - lam) * u y) x =
                (mu - lam) • TauCeti.Manifold.mgradient I u x :=
              congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := u) (mu - lam)) x
            rw [show w = Real.exp ∘ fun y ↦ (mu - lam) * u y from rfl, hcomp, hconst, smul_smul,
              mul_comm]
            rfl
          have hsmul : affineGrad I lam mu u ρ = w • TauCeti.Manifold.mgradient I ρ := by
            funext y; exact affineGrad_def I lam mu u ρ y
          rw [hsmul, TauCeti.Manifold.divergence_smul_function I w
            (TauCeti.Manifold.mgradient I ρ) x hw hgradd,
            ← TauCeti.Manifold.laplaceBeltrami_def, ← TauCeti.Manifold.inner_mgradient, hwgrad,
            real_inner_smul_left]
          dsimp only [w, Function.comp_apply]
          ring
        rw [affineDiv_def, hlc, affineGrad_def, real_inner_smul_right, affineLaplacian_def,
          affineTau_def]
        ring
      rw [had, ← TauCeti.Manifold.inner_mgradient]
      ring
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      have hdiv0pt : TauCeti.Manifold.divergence I Y x = 0 :=
        TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport I fun h ↦ hxη (hYsupp h)
      have hη0x : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
      have hgrad0 : TauCeti.Manifold.mgradient I η x = 0 := mgradient_eq_zero_of_notMem_tsupport hxη
      simp [hdiv0pt, hη0x, hgrad0]
  have hint1 := integrable_exp_mul_mul_continuousOn I (affineTau E lam mu) hΩ hu.continuous
    hη.continuous hηc hsupp (continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hρ)
  have hint2 : Integrable (fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I η x)
      (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x))
      (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_mgradient hΩ hη.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn (hρ.of_le one_le_two)
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (h1.inner_bundle h2).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, zero_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hint1 hint2] at hdiv0
  linarith

/-- Pointwise-to-weak bridge for `IsWeakAffineLaplacianLe`: if `ρ ∈ C²(Ω)` satisfies
`affineLaplacian I lam mu u ρ x ≤ f x` everywhere on an open set `Ω`, then
`IsWeakAffineLaplacianLe I lam mu u ρ f Ω` holds. -/
theorem isWeakAffineLaplacianLe_of_le (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω)
    (hf : ContinuousOn f Ω) (hle : ∀ x ∈ Ω, affineLaplacian I lam mu u ρ x ≤ f x) :
    IsWeakAffineLaplacianLe I lam mu u ρ f Ω := by
  rw [isWeakAffineLaplacianLe_def]
  intro η hη hηc hsupp hη0
  rw [← affine_ibp_on_tsupport lam mu hΩ hu hρ hη hηc hsupp]
  have hint1 := integrable_exp_mul_mul_continuousOn I (affineTau E lam mu) hΩ hu.continuous
    hη.continuous hηc hsupp (continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hρ)
  have hint2 := integrable_exp_mul_mul_continuousOn I (affineTau E lam mu) hΩ hu.continuous
    hη.continuous hηc hsupp hf
  refine MeasureTheory.integral_mono hint1 hint2 fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact mul_le_mul_of_nonneg_left (hle x hx) (mul_nonneg (Real.exp_pos _).le (hη0 x))
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    simp [hηx]

/-- Pointwise-to-weak bridge for `IsWeakAffineLaplacianGe`: if `ρ ∈ C²(Ω)` satisfies
`f x ≤ affineLaplacian I lam mu u ρ x` everywhere on an open set `Ω`, then
`IsWeakAffineLaplacianGe I lam mu u ρ f Ω` holds. -/
theorem isWeakAffineLaplacianGe_of_ge (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ f : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 2 ρ Ω)
    (hf : ContinuousOn f Ω) (hge : ∀ x ∈ Ω, f x ≤ affineLaplacian I lam mu u ρ x) :
    IsWeakAffineLaplacianGe I lam mu u ρ f Ω := by
  rw [isWeakAffineLaplacianGe_def]
  intro η hη hηc hsupp hη0
  rw [← affine_ibp_on_tsupport lam mu hΩ hu hρ hη hηc hsupp]
  have hint1 := integrable_exp_mul_mul_continuousOn I (affineTau E lam mu) hΩ hu.continuous
    hη.continuous hηc hsupp hf
  have hint2 := integrable_exp_mul_mul_continuousOn I (affineTau E lam mu) hΩ hu.continuous
    hη.continuous hηc hsupp (continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hρ)
  refine MeasureTheory.integral_mono hint1 hint2 fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact mul_le_mul_of_nonneg_left (hge x hx) (mul_nonneg (Real.exp_pos _).le (hη0 x))
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    simp [hηx]

/-- Pointwise-to-weak bridge for `IsWeakNegAffineDivWeightedGradGe` when `a ∈ C¹(Ω)` and
`w ∈ C²(Ω)`. -/
theorem isWeakNegAffineDivWeightedGradGe_of_ge (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a w g : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω)
    (hw : ContMDiffOn I 𝓘(ℝ) 2 w Ω) (hg : ContinuousOn g Ω)
    (hge : ∀ x ∈ Ω, g x ≤ -(Real.exp (affineTau E lam mu * u x) *
      (a x * affineLaplacian I lam mu u w x +
        mvfderiv I a x (affineGrad I lam mu u w x)))) :
    IsWeakNegAffineDivWeightedGradGe I lam mu u a w g Ω := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  rw [isWeakNegAffineDivWeightedGradGe_def]
  intro η hη hηc hsupp hη0
  let ζ : M → ℝ := fun x ↦ a x * η x
  have hζ : ContMDiff I 𝓘(ℝ) 1 ζ := contMDiff_mul_of_tsupport_subset hΩ ha hη hsupp
  have hζsupp : tsupport ζ ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦ by simp [ζ, h0] at hx)
      (isClosed_tsupport η)
  have hζc : HasCompactSupport ζ := hηc.of_isClosed_subset (isClosed_tsupport ζ) hζsupp
  have hibp := affine_ibp_on_tsupport lam mu hΩ hu hw hζ hζc (hζsupp.trans hsupp)
  have hsplit (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I ζ x) (affineGrad I lam mu u w x) *
          Real.exp (affineTau E lam mu * u x) =
        a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
            Real.exp (affineTau E lam mu * u x) +
          η x * (Real.exp (affineTau E lam mu * u x) *
            mvfderiv I a x (affineGrad I lam mu u w x)) := by
    by_cases hx : x ∈ Ω
    · have hmg : TauCeti.Manifold.mgradient I ζ x =
          a x • TauCeti.Manifold.mgradient I η x + η x • TauCeti.Manifold.mgradient I a x :=
        mgradient_mul_of_mem hΩ ha hη hx
      rw [hmg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient]
      ring
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      have hxζ : x ∉ tsupport ζ := fun h ↦ hxη (hζsupp h)
      rw [image_eq_zero_of_notMem_tsupport hxη,
        mgradient_eq_zero_of_notMem_tsupport hxη,
        mgradient_eq_zero_of_notMem_tsupport hxζ]
      simp
  have hint1 : Integrable (fun x ↦ Real.exp (affineTau E lam mu * u x) * ζ x *
      affineLaplacian I lam mu u w x) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (hexp.mul hζ.continuous.continuousOn).mul
        (continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hw)
    · simp [ζ, image_eq_zero_of_notMem_tsupport hx]
  have hintA : Integrable (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
      (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x))
      (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_mgradient hΩ hη.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn (hw.of_le one_le_two)
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (ha.continuousOn.mul (h1.inner_bundle h2)).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul]
  have hintB : Integrable (fun x ↦ η x * (Real.exp (affineTau E lam mu * u x) *
      mvfderiv I a x (affineGrad I lam mu u w x))) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have ha1 := continuousOn_mgradient hΩ ha
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn (hw.of_le one_le_two)
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      have hmv : ContinuousOn (fun x ↦ mvfderiv I a x (affineGrad I lam mu u w x)) Ω := by
        refine (ha1.inner_bundle h2).congr fun x _ ↦ ?_
        exact (TauCeti.Manifold.inner_mgradient _).symm
      exact hη.continuous.continuousOn.mul (hexp.mul hmv)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_g : Integrable (fun x ↦ η x * g x) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp
      (hη.continuous.continuousOn.mul hg) fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hle_rhs : ∫ x, η x * g x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, -(Real.exp (affineTau E lam mu * u x) * ζ x * affineLaplacian I lam mu u w x +
        η x * (Real.exp (affineTau E lam mu * u x) *
          mvfderiv I a x (affineGrad I lam mu u w x))) ∂TauCeti.riemannianVolume I M := by
    refine MeasureTheory.integral_mono hint_g (hint1.add hintB).neg fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · have h1 := mul_le_mul_of_nonneg_left (hge x hx) (hη0 x)
      refine h1.trans_eq ?_
      dsimp only [ζ]
      ring
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [ζ, hηx]
  rw [MeasureTheory.integral_neg, MeasureTheory.integral_add hint1 hintB] at hle_rhs
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsplit),
    MeasureTheory.integral_add hintA hintB] at hibp
  linarith

/-- Affine Green's first identity when `ψ` is only `C¹` on an open set `Ω` containing
`tsupport φ`, and `φ ∈ C²_c(Ω)`. -/
theorem integral_exp_mul_mul_affineLaplacian_left_of_contMDiffOn (lam mu : ℝ)
    {Ω : Set M} (hΩ : IsOpen Ω) {u ψ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hψ : ContMDiffOn I 𝓘(ℝ) 1 ψ Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, Real.exp (affineTau E lam mu * u x) * ψ x * affineLaplacian I lam mu u φ x
      ∂TauCeti.riemannianVolume I M =
      -∫ x, inner ℝ (TauCeti.Manifold.mgradient I ψ x) (affineGrad I lam mu u φ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨χ, hχ, hχc, hχsupp, _, W, hW, hKW, hχW⟩ :=
    exists_contMDiff_cutoff_of_isCompact_subset_isOpen (I := I) hφc hΩ hφsupp
  let ψt : M → ℝ := fun x ↦ ψ x * χ x
  have hψt : ContMDiff I 𝓘(ℝ) 1 ψt :=
    contMDiff_mul_of_tsupport_subset hΩ hψ (hχ.of_le (by simp)) hχsupp
  have hψtc : HasCompactSupport ψt := hχc.mul_left
  have hG := integral_exp_mul_mul_affineLaplacian_left lam mu hu hψt hψtc hφ
  have hlhs : (fun x ↦ Real.exp (affineTau E lam mu * u x) * ψt x *
        affineLaplacian I lam mu u φ x) =
      fun x ↦ Real.exp (affineTau E lam mu * u x) * ψ x *
        affineLaplacian I lam mu u φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp [ψt, hχW x (hKW hx)]
    · have h0 : affineLaplacian I lam mu u φ x = 0 :=
        affineLaplacian_eq_zero_of_notMem_tsupport lam mu u hx
      simp [h0]
  have hrhs : (fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I ψt x) (affineGrad I lam mu u φ x) *
        Real.exp (affineTau E lam mu * u x)) =
      fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I ψ x) (affineGrad I lam mu u φ x) *
        Real.exp (affineTau E lam mu * u x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have hev : ψt =ᶠ[𝓝 x] ψ := by
        filter_upwards [hW.mem_nhds (hKW hx)] with y hy
        simp [ψt, hχW y hy]
      have hmg : TauCeti.Manifold.mgradient I ψt x = TauCeti.Manifold.mgradient I ψ x := by
        simp [TauCeti.Manifold.mgradient_def, hev.mvfderiv_eq]
      rw [hmg]
    · have h0 : affineGrad I lam mu u φ x = 0 :=
        affineGrad_eq_zero_of_notMem_tsupport lam mu u hx
      simp [h0]
  rw [hlhs, hrhs] at hG
  exact hG

end Bridges

end Papers.arxiv_2402_01101

end
