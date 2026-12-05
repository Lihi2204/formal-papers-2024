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

public import Papers.arxiv_2402_01101.WeightedHardy

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted Affine Rellich Inequalities (`arXiv:2402.01101v1`, Section 4)

Formalizes Theorems 4.1 and 4.2 from Section 4 of Wang and
Chang, *Some Hardy and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`):
* `thm6`: weighted $L^2$ affine Rellich inequality for
  $\Delta^D\rho \geq \frac{C}{\rho}V^{\lambda-\mu}$, $C > 1$, $\alpha < 2$, and
  $C + \alpha - 3 > 0$.
* `thm7_le`: gradient-to-Laplacian weighted affine
  Rellich inequality for $\Delta^D\rho \leq \frac{C}{\rho}V^{\lambda-\mu}$ and
  $2 < \alpha < 3 - C$ (omitting the redundant hypothesis $C < 1$, which follows from
  $2 < \alpha < 3 - C$).
* `thm7_ge`: gradient-to-Laplacian weighted affine
  Rellich inequality for $\Delta^D\rho \geq \frac{C}{\rho}V^{\lambda-\mu}$, $C > 1$, and
  $\frac{7 - C}{3} < \alpha < 2$.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section RellichHelpers

private lemma affineLaplacian_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) (u : M → ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (x : M) :
    affineLaplacian I lam mu u (fun y ↦ φ y ^ 2) x =
      2 * φ x * affineLaplacian I lam mu u φ x +
        2 * ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp ((lam - mu) * u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hsq : (fun y ↦ φ y ^ 2) = φ * φ := by funext y; simp [sq]
  have hexp : Real.exp (2 * (mu - lam) * u x) * Real.exp ((lam - mu) * u x) =
      Real.exp ((mu - lam) * u x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsq, affineLaplacian_mul I lam mu u hφ hφ x, norm_sq_affineGrad, real_inner_self_eq_norm_sq]
  calc φ x * affineLaplacian I lam mu u φ x + φ x * affineLaplacian I lam mu u φ x +
        2 * Real.exp ((mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2
      = 2 * φ x * affineLaplacian I lam mu u φ x +
          2 * (Real.exp ((mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2) := by ring
    _ = _ := by rw [← hexp]; ring

private lemma sq_contMDiff_support
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Ω : Set M} {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ)
    (hφsupp : tsupport φ ⊆ Ω) :
    ContMDiff I 𝓘(ℝ) 2 (fun x ↦ φ x ^ 2) ∧ HasCompactSupport (fun x ↦ φ x ^ 2) ∧
      (tsupport fun x ↦ φ x ^ 2) ⊆ Ω := by
  have hsupp : (tsupport fun x ↦ φ x ^ 2) ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ by simp [h0] at hx)
      (isClosed_tsupport φ)
  exact ⟨hφ.pow 2, hφc.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hφsupp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma rellich_ibp_sq (lam mu α : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    2 * ∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M +
      2 * ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M =
      (α - 2) * (-∫ x, ρ x ^ (α - 3) *
        inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ φ y ^ 2) x)
          (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  let η : M → ℝ := fun x ↦ φ x ^ 2
  obtain ⟨hη, hηc, hηΩ⟩ := sq_contMDiff_support hφ hφc hφsupp
  have hψ : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ (α - 2)) Ω :=
    contMDiffOn_rpow_of_ne (α - 2) hρ fun x hx ↦ (hρpos x hx).ne'
  have hibp := integral_exp_mul_mul_affineLaplacian_left_of_contMDiffOn lam mu hΩ hu hψ hη hηc hηΩ
  have hlhs_pt (x : M) :
      Real.exp (affineTau E lam mu * u x) * ρ x ^ (α - 2) * affineLaplacian I lam mu u η x =
        2 * (ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
            Real.exp (affineTau E lam mu * u x)) +
          2 * (ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    have hexp : Real.exp (affineTau E lam mu * u x) * Real.exp ((lam - mu) * u x) =
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [affineLaplacian_sq lam mu u hφ x]
    calc Real.exp (affineTau E lam mu * u x) * ρ x ^ (α - 2) *
          (2 * φ x * affineLaplacian I lam mu u φ x +
            2 * ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp ((lam - mu) * u x))
        = 2 * (ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
            Real.exp (affineTau E lam mu * u x)) +
          2 * (ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
            (Real.exp (affineTau E lam mu * u x) * Real.exp ((lam - mu) * u x))) := by ring
      _ = _ := by rw [hexp]
  have hrhs_pt (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ ρ y ^ (α - 2)) x)
          (affineGrad I lam mu u η x) * Real.exp (affineTau E lam mu * u x) =
        (α - 2) * (ρ x ^ (α - 3) *
          inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x)) := by
    by_cases hx : x ∈ Ω
    · have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
      have hsymm : inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u η x) =
          inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) := by
        simp only [affineGrad_def, real_inner_smul_right]
        rw [real_inner_comm]
      rw [mgradient_rpow_of_pos (α - 2) hρd (hρpos x hx), real_inner_smul_left, hsymm,
        show α - 2 - 1 = α - 3 by ring]
      ring
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hηΩ h)
      rw [affineGrad_eq_zero_of_notMem_tsupport lam mu u hxη,
        mgradient_eq_zero_of_notMem_tsupport hxη]
      simp
  have hint1 : Integrable (fun x ↦ 2 * (ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
      Real.exp (affineTau E lam mu * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hΔ := continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul
        (((hψ.continuousOn.mul hφ.continuous.continuousOn).mul hΔ).mul hexp)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint2 : Integrable (fun x ↦ 2 * (ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hgφ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn
        (hφ.contMDiffOn.of_le one_le_two)
      have hnorm : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ 2) Ω :=
        (hgφ.inner_bundle hgφ).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul ((hψ.continuousOn.mul hnorm).mul hexp)
    · simp [affineGrad_eq_zero_of_notMem_tsupport lam mu u hx]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hlhs_pt),
    MeasureTheory.integral_add hint1 hint2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hrhs_pt),
    MeasureTheory.integral_const_mul] at hibp
  dsimp only [μ, η] at hibp ⊢
  linarith

private lemma rellich_shared_ge (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hα : α ≤ 2) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M -
      ((α - 2) * (C + α - 3) / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let η : M → ℝ := fun x ↦ φ x ^ 2
  obtain ⟨hη2, hηc, hηΩ⟩ := sq_contMDiff_support hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (α - 3) hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    (hη2.of_le one_le_two) hηc hηΩ (fun _ ↦ sq_nonneg _)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp only [one_mul, hga, inner_zero_left, mul_zero, zero_mul,
    MeasureTheory.integral_zero, add_zero] at hweak
  rw [show α - 3 - 1 = α - 4 by ring] at hweak
  have hmul := mul_le_mul_of_nonneg_left hweak (by linarith [hα] : 0 ≤ 2 - α)
  rw [show (2 - α) * ((C + (α - 3)) * ∫ x, ρ x ^ (α - 4) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M) =
      -((α - 2) * (C + α - 3)) * ∫ x, ρ x ^ (α - 4) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M by ring,
    show (2 - α) * (-∫ x, ρ x ^ (α - 3) *
        inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M) =
      -((α - 2) * (-∫ x, ρ x ^ (α - 3) *
        inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)) by ring] at hmul
  have hibp := rellich_ibp_sq lam mu α hΩ hu hρ hρpos hφ hφc hφsupp
  dsimp only [η] at hmul
  rw [← hibp] at hmul
  linarith

private lemma rellich_shared_le (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hα : 2 ≤ α) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M -
      ((α - 2) * (C + α - 3) / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let η : M → ℝ := fun x ↦ φ x ^ 2
  obtain ⟨hη2, hηc, hηΩ⟩ := sq_contMDiff_support hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le lam mu C (α - 3) hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    (hη2.of_le one_le_two) hηc hηΩ (fun _ ↦ sq_nonneg _)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp only [one_mul, hga, inner_zero_left, mul_zero, zero_mul,
    MeasureTheory.integral_zero, add_zero] at hweak
  rw [show α - 3 - 1 = α - 4 by ring] at hweak
  have hmul := mul_le_mul_of_nonneg_left hweak (by linarith [hα] : 0 ≤ α - 2)
  rw [show (α - 2) * ((C + (α - 3)) * ∫ x, ρ x ^ (α - 4) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M) =
      ((α - 2) * (C + α - 3)) * ∫ x, ρ x ^ (α - 4) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M by ring]
    at hmul
  have hibp := rellich_ibp_sq lam mu α hΩ hu hρ hρpos hφ hφc hφsupp
  dsimp only [η] at hmul
  rw [← hibp] at hmul
  linarith

omit [I.Boundaryless] in
private lemma rellich_young_bound (lam mu α ε : ℝ) (hε : 0 < ε)
    {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    -∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
          Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M ≤
      ε * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        (1 / (4 * ε)) * ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  have hpt (x : M) :
      -(ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
          Real.exp (affineTau E lam mu * u x)) ≤
        ε * (ρ x ^ (α - 4) * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)) +
          (1 / (4 * ε)) * (ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
            Real.exp ((affineTau E lam mu + mu - lam) * u x)) := by
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      let a : ℝ := ρ x ^ ((α - 4) / 2) * φ x *
        Real.exp (((affineTau E lam mu + lam - mu) / 2) * u x)
      let b : ℝ := ρ x ^ (α / 2) * affineLaplacian I lam mu u φ x *
        Real.exp (((affineTau E lam mu + mu - lam) / 2) * u x)
      have hsq : 0 ≤ (2 * ε * a + b) ^ 2 / (4 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have hid : (2 * ε * a + b) ^ 2 / (4 * ε) = ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 + a * b := by
        field_simp; ring
      have hyoung : -(a * b) ≤ ε * a ^ 2 + (1 / (4 * ε)) * b ^ 2 := by linarith
      have hab : a * b = ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
          Real.exp (affineTau E lam mu * u x) := by
        have hr : ρ x ^ ((α - 4) / 2) * ρ x ^ (α / 2) = ρ x ^ (α - 2) := by
          rw [← Real.rpow_add hρx]; congr 1; ring
        have he : Real.exp (((affineTau E lam mu + lam - mu) / 2) * u x) *
            Real.exp (((affineTau E lam mu + mu - lam) / 2) * u x) =
            Real.exp (affineTau E lam mu * u x) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp [a, b]
        calc ρ x ^ ((α - 4) / 2) * φ x * Real.exp (((affineTau E lam mu + lam - mu) / 2) * u x) *
              (ρ x ^ (α / 2) * affineLaplacian I lam mu u φ x *
                Real.exp (((affineTau E lam mu + mu - lam) / 2) * u x))
            = (ρ x ^ ((α - 4) / 2) * ρ x ^ (α / 2)) * φ x * affineLaplacian I lam mu u φ x *
                (Real.exp (((affineTau E lam mu + lam - mu) / 2) * u x) *
                  Real.exp (((affineTau E lam mu + mu - lam) / 2) * u x)) := by ring
          _ = _ := by rw [hr, he]
      have ha2 : a ^ 2 = ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        have hr : (ρ x ^ ((α - 4) / 2)) ^ 2 = ρ x ^ (α - 4) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hρx.le]; congr 1; ring
        have he : Real.exp (((affineTau E lam mu + lam - mu) / 2) * u x) ^ 2 =
            Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        dsimp [a]
        rw [mul_pow, mul_pow, hr, he]
      have hb2 : b ^ 2 = ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) := by
        have hr : (ρ x ^ (α / 2)) ^ 2 = ρ x ^ α := by
          rw [← Real.rpow_two, ← Real.rpow_mul hρx.le]; congr 1; ring
        have he : Real.exp (((affineTau E lam mu + mu - lam) / 2) * u x) ^ 2 =
            Real.exp ((affineTau E lam mu + mu - lam) * u x) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        dsimp [b]
        rw [mul_pow, mul_pow, hr, he]
      rwa [hab, ha2, hb2] at hyoung
    · have hxφ : x ∉ tsupport φ := fun h ↦ hx (hφsupp h)
      rw [image_eq_zero_of_notMem_tsupport hxφ,
        affineLaplacian_eq_zero_of_notMem_tsupport lam mu u hxφ]
      simp
  have hintL : Integrable (fun x ↦ -(ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
      Real.exp (affineTau E lam mu * u x))) μ := by
    refine (integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_).neg
    · have hρ2 := (contMDiffOn_rpow_of_ne (α - 2) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hΔ := continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact ((hρ2.mul hφ.continuous.continuousOn).mul hΔ).mul hexp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hintR1 : Integrable (fun x ↦ ε * (ρ x ^ (α - 4) * φ x ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hρ4 := (contMDiffOn_rpow_of_ne (α - 4) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul ((hρ4.mul (hφ.continuous.pow 2).continuousOn).mul hexp)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hintR2 : Integrable (fun x ↦ (1 / (4 * ε)) * (ρ x ^ α *
      affineLaplacian I lam mu u φ x ^ 2 *
      Real.exp ((affineTau E lam mu + mu - lam) * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hρα := (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hΔ2 := (continuousOn_affineLaplacian lam mu hΩ hu.contMDiffOn hφ.contMDiffOn).pow 2
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + mu - lam) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul ((hρα.mul hΔ2).mul hexp)
    · simp [affineLaplacian_eq_zero_of_notMem_tsupport lam mu u hx]
  have hmono := MeasureTheory.integral_mono hintL (hintR1.add hintR2) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_neg, MeasureTheory.integral_add hintR1 hintR2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  exact hmono

end RellichHelpers

/-! ### Weighted Affine Rellich Inequalities (`thm6`, `thm7`) -/

section RellichTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Weighted $L^2$ affine Rellich inequality** (`thm6`): when
$\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda - \mu}$, $|\nabla^D \rho| = 1$ on $\Omega$,
$C > 1$, $\alpha < 2$, and $C + \alpha - 3 > 0$,
$$\frac{(C + \alpha - 3)^2 (C - \alpha + 1)^2}{16}
\int_M \rho^{\alpha - 4}\phi^2 V^{\tau + \lambda - \mu}\,dv_g \leq
\int_M \rho^\alpha (\Delta^D \phi)^2 V^{\tau + \mu - \lambda}\,dv_g.$$ -/
theorem thm6 (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hC : 1 < C) (hα : α < 2) (hCα : 0 < C + α - 3)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α - 3) ^ 2 * (C - α + 1) ^ 2 / 16) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
  have hCα1 : 0 < C - α + 1 := by linarith only [hC, hα]
  let K : ℝ := (C + α - 3) * (C - α + 1) / 4
  have hK : 0 < K := by dsimp [K]; positivity
  have hshared := rellich_shared_ge lam mu α C hΩ hα.le hu hρ hρpos hgrad1 hΔ hφ hφc hφsupp
  have hcor := cor01 lam mu (α - 2) C hΩ hu hρ hρpos hgrad1 hΔ (by linarith : 0 < C + (α - 2) - 1)
    (hφ.of_le one_le_two) hφc hφsupp
  rw [show α - 2 - 2 = α - 4 by ring] at hcor
  have hKbd : K * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
    have hcoeff : ((C + (α - 2) - 1) / 2) ^ 2 - (α - 2) * (C + α - 3) / 2 = K := by
      dsimp [K]; ring
    have hsub : ((C + (α - 2) - 1) / 2) ^ 2 * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M -
        ((α - 2) * (C + α - 3) / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
        -∫ x, ρ x ^ (α - 2) * φ x * affineLaplacian I lam mu u φ x *
          Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by linarith
    rwa [← sub_mul, hcoeff] at hsub
  have hyoung := rellich_young_bound lam mu α (K / 2) (by positivity) hΩ hu hρ hρpos hφ hφc hφsupp
  have hmid : (K / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (1 / (4 * (K / 2))) * ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
    have htr := sub_le_sub_right (hKbd.trans hyoung) ((K / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M)
    rw [← sub_mul, show K - K / 2 = K / 2 by ring, add_sub_cancel_left] at htr
    exact htr
  have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2 * K)
  have hlhs_c : 2 * K * (K / 2) = (C + α - 3) ^ 2 * (C - α + 1) ^ 2 / 16 := by
    dsimp [K]; ring
  have hrhs_c : 2 * K * (1 / (4 * (K / 2))) = 1 := by
    have hKne : K ≠ 0 := hK.ne'
    field_simp; ring
  rw [← mul_assoc, hlhs_c, ← mul_assoc, hrhs_c, one_mul] at hmul
  exact hmul

/-- **Gradient-to-Laplacian weighted affine Rellich inequality**, subharmonic weight case
(`thm7(i)`): when $\Delta^D \rho \leq \frac{C}{\rho} V^{\lambda - \mu}$,
$|\nabla^D \rho| = 1$ on $\Omega$, and $2 < \alpha < 3 - C$ (note that $2 < \alpha < 3 - C$
implies the source condition $C < 1$),
$$2(\alpha - 2)(3 - \alpha - C) \int_M \rho^{\alpha - 2} |\nabla^D \phi|^2
V^{\tau + \lambda - \mu}\,dv_g \leq
\int_M \rho^\alpha (\Delta^D \phi)^2 V^{\tau + \mu - \lambda}\,dv_g.$$ -/
theorem thm7_le (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hα1 : 2 < α) (hα2 : α < 3 - C)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    2 * (α - 2) * (3 - α - C) * ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
  let ε : ℝ := (α - 2) * (3 - α - C) / 2
  have hε : 0 < ε := by
    have ha : 0 < α - 2 := by linarith
    have hb : 0 < 3 - α - C := by linarith
    dsimp [ε]; positivity
  have hshared := rellich_shared_le lam mu α C hΩ hα1.le hu hρ hρpos hgrad1 hΔ hφ hφc hφsupp
  have hyoung := rellich_young_bound lam mu α ε hε hΩ hu hρ hρpos hφ hφc hφsupp
  have hneg : -((α - 2) * (C + α - 3) / 2) = ε := by dsimp [ε]; ring
  rw [sub_eq_add_neg, ← neg_mul, hneg] at hshared
  have hcomb : ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (1 / (4 * ε)) * ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 4 * ε)
  have hlhs_c : 4 * ε = 2 * (α - 2) * (3 - α - C) := by dsimp [ε]; ring
  have hrhs_c : 4 * ε * (1 / (4 * ε)) = 1 := by
    have hεne : ε ≠ 0 := hε.ne'
    field_simp
  rw [← mul_assoc (4 * ε), hrhs_c, one_mul, hlhs_c] at hmul
  exact hmul

/-- **Gradient-to-Laplacian weighted affine Rellich inequality**, superharmonic weight case
(`thm7(ii)`): when $\Delta^D \rho \geq \frac{C}{\rho} V^{\lambda - \mu}$,
$|\nabla^D \rho| = 1$ on $\Omega$, $C > 1$, and $\frac{7 - C}{3} < \alpha < 2$,
$$\frac{(C - \alpha + 1)^2}{4} \int_M \rho^{\alpha - 2} |\nabla^D \phi|^2
V^{\tau + \lambda - \mu}\,dv_g \leq
\int_M \rho^\alpha (\Delta^D \phi)^2 V^{\tau + \mu - \lambda}\,dv_g.$$ -/
theorem thm7_ge (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hC : 1 < C) (hα1 : (7 - C) / 3 < α) (hα2 : α < 2)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C - α + 1) ^ 2 / 4) * ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
  have hCα : 0 < C + α - 3 := by linarith
  have hCα1 : 0 < C - α + 1 := by linarith
  have h7 : 0 < C + 3 * α - 7 := by linarith
  let ε : ℝ := (C + α - 3) * (C - α + 1) / 8
  let B : ℝ := ε + (α - 2) * (C + α - 3) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hB_eq : B = (C + α - 3) * (C + 3 * α - 7) / 8 := by dsimp [B, ε]; ring
  have hB : 0 < B := by rw [hB_eq]; positivity
  have hshared := rellich_shared_ge lam mu α C hΩ hα2.le hu hρ hρpos hgrad1 hΔ hφ hφc hφsupp
  have hyoung := rellich_young_bound lam mu α ε hε hΩ hu hρ hρpos hφ hφc hφsupp
  have h6 := thm6 lam mu α C hΩ hC hα2 hCα hu hρ hρpos hgrad1 hΔ hφ hφc hφsupp
  let K2 : ℝ := (C + α - 3) ^ 2 * (C - α + 1) ^ 2 / 16
  have hK2 : 0 < K2 := by dsimp [K2]; positivity
  have h6' : ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (16 / ((C + α - 3) ^ 2 * (C - α + 1) ^ 2)) *
        ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
    have hmul := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 1 / K2)
    have h1 : (1 / K2) * K2 = 1 := by
      have hne : K2 ≠ 0 := hK2.ne'
      field_simp
    have h2 : 1 / K2 = 16 / ((C + α - 3) ^ 2 * (C - α + 1) ^ 2) := by
      dsimp [K2]; field_simp
    rw [← mul_assoc, h1, one_mul, h2] at hmul
    exact hmul
  have hB6 := mul_le_mul_of_nonneg_left h6' hB.le
  have htr : ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (ε * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        ((α - 2) * (C + α - 3) / 2) * ∫ x, ρ x ^ (α - 4) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M) +
        (1 / (4 * ε)) * ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
    linarith
  rw [← add_mul] at htr
  have hcomb : ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      (B * (16 / ((C + α - 3) ^ 2 * (C - α + 1) ^ 2)) + 1 / (4 * ε)) *
        ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
    have hB_def : ε + (α - 2) * (C + α - 3) / 2 = B := rfl
    rw [hB_def] at htr
    have hsum : ∫ x, ρ x ^ (α - 2) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
        B * ((16 / ((C + α - 3) ^ 2 * (C - α + 1) ^ 2)) *
          ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
            Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M) +
        (1 / (4 * ε)) * ∫ x, ρ x ^ α * affineLaplacian I lam mu u φ x ^ 2 *
          Real.exp ((affineTau E lam mu + mu - lam) * u x) ∂TauCeti.riemannianVolume I M := by
      linarith
    rwa [← mul_assoc B, ← add_mul] at hsum
  have hid : B * (16 / ((C + α - 3) ^ 2 * (C - α + 1) ^ 2)) + 1 / (4 * ε) =
      4 / (C - α + 1) ^ 2 := by
    have h1 : C + α - 3 ≠ 0 := hCα.ne'
    have h2 : C - α + 1 ≠ 0 := hCα1.ne'
    dsimp [B, ε]
    field_simp
    ring
  rw [hid] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (C - α + 1) ^ 2 / 4)
  have hcancel : (C - α + 1) ^ 2 / 4 * (4 / (C - α + 1) ^ 2) = 1 := by
    have h2 : C - α + 1 ≠ 0 := hCα1.ne'
    field_simp
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

end RellichTheorems

end Papers.arxiv_2402_01101

end
