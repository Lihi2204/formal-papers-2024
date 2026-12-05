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

public import Papers.arxiv_2402_01101.RadialIdentities

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# $L^2$ Affine Hardy Inequalities (`arXiv:2402.01101v1`, Section 3)

Formalizes the $L^2$ Hardy inequalities from Section 3 of Wang and Chang, *Some Hardy and Rellich
type inequalities for affine connections* (`arXiv:2402.01101v1`):
* `integral_a_mul_rpow_sq_affineGrad`: ground-state decomposition for `φ = ρ^γ ψ` against weight
  `a * ρ^α`.
* `thm1_le` and `thm1_ge`: $L^2$ affine Hardy inequalities without remainder, handled uniformly
  for all `C : ℝ` including `C = 1`.
* `thm4` and `thm4_drop_remainder`: $L^2$ two-weight affine Hardy inequality with nonnegative
  remainder.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma integrable_mul_sq_exp (c : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u f φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hf : ContinuousOn f Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    Integrable (fun x ↦ f x * φ x ^ 2 * Real.exp (c * u x))
      (TauCeti.riemannianVolume I M) := by
  refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
  · have hexp : ContinuousOn (fun x ↦ Real.exp (c * u x)) Ω :=
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    exact (hf.mul (hφ.continuous.pow 2).continuousOn).mul hexp
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma integrable_a_norm_sq_affineGrad (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    Integrable (fun x ↦ a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x)) (TauCeti.riemannianVolume I M) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
  · have hgw := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
    have hnorm : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ 2) Ω :=
      (hgw.inner_bundle hgw).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
    have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    exact (ha.mul hnorm).mul hexp
  · rw [affineGrad_eq_zero_of_notMem_tsupport lam mu u hx]; simp

omit [T2Space M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma integral_mul_norm_sq_affineGrad_div_nonneg (lam mu : ℝ) {Ω : Set M} (u : M → ℝ)
    {c d φ : M → ℝ} (hc0 : ∀ x ∈ Ω, 0 ≤ c x) (hφsupp : tsupport φ ⊆ Ω) :
    0 ≤ ∫ x, c x * ‖affineGrad I lam mu u (fun y ↦ φ y / d y) x‖ ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  refine MeasureTheory.integral_nonneg fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact mul_nonneg (mul_nonneg (hc0 x hx) (sq_nonneg _)) (Real.exp_pos _).le
  · have h0 : affineGrad I lam mu u (fun y ↦ φ y / d y) x = 0 := by
      apply affineGrad_eq_zero_of_notMem_tsupport lam mu u
      intro hmem
      have hsub : (tsupport fun y ↦ φ y / d y) ⊆ Ω :=
        (closure_minimal (fun y hy ↦ subset_tsupport φ fun h0 ↦ by simp [h0] at hy)
          (isClosed_tsupport φ)).trans hφsupp
      exact hx (hsub hmem)
    simp [h0]

/-- Ground-state integral decomposition for `φ = ρ^γ ψ` against weight `a * ρ^α` on `Ω`. -/
theorem integral_a_mul_rpow_sq_affineGrad (lam mu α γ : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a ρ φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    let ψ : M → ℝ := fun x ↦ φ x / ρ x ^ γ
    let η : M → ℝ := fun x ↦ ψ x ^ 2
    ContMDiff I 𝓘(ℝ) 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧ (∀ x, 0 ≤ η x) ∧
      (∀ x, ρ x ^ γ * ψ x = φ x) ∧
      ∫ x, a x * ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M =
        ∫ x, a x * ρ x ^ (α + 2 * γ) * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
          γ ^ 2 * ∫ x, a x * ρ x ^ (α - 2) * φ x ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
          γ * ∫ x, a x * ρ x ^ (α + 2 * γ - 1) *
            inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro ψ η
  have hρa : ContinuousOn (fun x ↦ a x * ρ x ^ α) Ω :=
    ha.mul (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
  have hw : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ γ) Ω :=
    contMDiffOn_rpow_of_ne γ hρ fun x hx ↦ (hρpos x hx).ne'
  have hwne : ∀ x ∈ Ω, ρ x ^ γ ≠ 0 := fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) γ).ne'
  obtain ⟨hψ, hψc, hψsupp, _, _, hWsupp, hwψ, _, hint⟩ :=
    weighted_affineGrad_sq_decomposition lam mu hΩ hu hρa hw hwne hφ hφc hφsupp
  have hη : ContMDiff I 𝓘(ℝ) 1 η := hψ.pow 2
  have hηsupp : tsupport η ⊆ tsupport ψ :=
    closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ by simp [η, h0] at hx)
      (isClosed_tsupport ψ)
  have hηΩ : tsupport η ⊆ Ω := hηsupp.trans hψsupp
  have hηc : HasCompactSupport η := hψc.of_isClosed_subset (isClosed_tsupport η) hηsupp
  have hpt1 (x : M) :
      a x * ρ x ^ α * (ρ x ^ γ) ^ 2 * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) =
        a x * ρ x ^ (α + 2 * γ) * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    by_cases hx : x ∈ Ω
    · have hmul : ρ x ^ α * (ρ x ^ γ) ^ 2 = ρ x ^ (α + 2 * γ) := by
        rw [← Real.rpow_two (ρ x ^ γ), ← Real.rpow_mul (hρpos x hx).le,
          ← Real.rpow_add (hρpos x hx)]
        congr 1; ring
      rw [mul_assoc (a x) (ρ x ^ α), hmul]
    · have h0 : affineGrad I lam mu u ψ x = 0 :=
        affineGrad_eq_zero_of_notMem_tsupport lam mu u fun h ↦ hx (hψsupp h)
      simp [h0]
  have hpt2 (x : M) :
      a x * ρ x ^ α * inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ ρ y ^ γ * ψ y ^ 2) x)
          (affineGrad I lam mu u (fun y ↦ ρ y ^ γ) x) * Real.exp (affineTau E lam mu * u x) =
        γ ^ 2 * (a x * ρ x ^ (α - 2) * φ x ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)) +
          γ * (a x * ρ x ^ (α + 2 * γ - 1) *
            inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x)) := by
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
      have hgW : TauCeti.Manifold.mgradient I (fun y ↦ ρ y ^ γ * ψ y ^ 2) x =
          ρ x ^ γ • TauCeti.Manifold.mgradient I η x +
            ψ x ^ 2 • ((γ * ρ x ^ (γ - 1)) • TauCeti.Manifold.mgradient I ρ x) := by
        have hm := mgradient_mul_of_mem hΩ hw hη hx
        rwa [mgradient_rpow_of_pos γ hρd hρx] at hm
      have hag : affineGrad I lam mu u (fun y ↦ ρ y ^ γ) x =
          (γ * ρ x ^ (γ - 1)) • affineGrad I lam mu u ρ x :=
        affineGrad_rpow_of_pos lam mu γ hρd hρx
      have hr1 : ρ x ^ α * ρ x ^ γ * (γ * ρ x ^ (γ - 1)) = γ * ρ x ^ (α + 2 * γ - 1) := by
        have hadd : ρ x ^ α * ρ x ^ γ * ρ x ^ (γ - 1) = ρ x ^ (α + 2 * γ - 1) := by
          rw [← Real.rpow_add hρx, ← Real.rpow_add hρx]; congr 1; ring
        calc ρ x ^ α * ρ x ^ γ * (γ * ρ x ^ (γ - 1))
            = γ * (ρ x ^ α * ρ x ^ γ * ρ x ^ (γ - 1)) := by ring
          _ = γ * ρ x ^ (α + 2 * γ - 1) := by rw [hadd]
      have hr2 : ρ x ^ α * ψ x ^ 2 * (γ * ρ x ^ (γ - 1)) * (γ * ρ x ^ (γ - 1)) =
          γ ^ 2 * (ρ x ^ (α - 2) * φ x ^ 2) := by
        have hadd : ρ x ^ α * ρ x ^ (γ - 1) * ρ x ^ (γ - 1) =
            ρ x ^ (α - 2) * (ρ x ^ γ) ^ 2 := by
          rw [← Real.rpow_two (ρ x ^ γ), ← Real.rpow_mul hρx.le,
            ← Real.rpow_add hρx, ← Real.rpow_add hρx, ← Real.rpow_add hρx]
          congr 1; ring
        have hsqφ : (ρ x ^ γ) ^ 2 * ψ x ^ 2 = φ x ^ 2 := by rw [← mul_pow, hwψ x]
        calc ρ x ^ α * ψ x ^ 2 * (γ * ρ x ^ (γ - 1)) * (γ * ρ x ^ (γ - 1))
            = γ ^ 2 * ((ρ x ^ α * ρ x ^ (γ - 1) * ρ x ^ (γ - 1)) * ψ x ^ 2) := by ring
          _ = γ ^ 2 * (ρ x ^ (α - 2) * ((ρ x ^ γ) ^ 2 * ψ x ^ 2)) := by rw [hadd]; ring
          _ = γ ^ 2 * (ρ x ^ (α - 2) * φ x ^ 2) := by rw [hsqφ]
      rw [hgW, hag, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
      calc a x * ρ x ^ α * (ρ x ^ γ * ((γ * ρ x ^ (γ - 1)) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x)) +
            ψ x ^ 2 * (γ * ρ x ^ (γ - 1) * (γ * ρ x ^ (γ - 1) *
              inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x)))) *
              Real.exp (affineTau E lam mu * u x)
          = a x * (ρ x ^ α * ρ x ^ γ * (γ * ρ x ^ (γ - 1))) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
              Real.exp (affineTau E lam mu * u x) +
            a x * (ρ x ^ α * ψ x ^ 2 * (γ * ρ x ^ (γ - 1)) * (γ * ρ x ^ (γ - 1))) *
              (inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x) *
                Real.exp (affineTau E lam mu * u x)) := by ring
        _ = a x * (γ * ρ x ^ (α + 2 * γ - 1)) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
              Real.exp (affineTau E lam mu * u x) +
            a x * (γ ^ 2 * (ρ x ^ (α - 2) * φ x ^ 2)) *
              Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
            rw [hr1, hr2, inner_mgradient_affineGrad_rho_mul_exp lam mu (hgrad1 x hx)]
        _ = _ := by ring
    · have hxφ : x ∉ tsupport φ := fun h ↦ hx (hφsupp h)
      have hxη : x ∉ tsupport η := fun h ↦ hx (hηΩ h)
      have hxW : x ∉ tsupport (fun y ↦ ρ y ^ γ * ψ y ^ 2) := fun h ↦ hx (hWsupp h)
      rw [image_eq_zero_of_notMem_tsupport hxφ, mgradient_eq_zero_of_notMem_tsupport hxη,
        mgradient_eq_zero_of_notMem_tsupport hxW]
      simp
  have hint_phi2 : Integrable (fun x ↦ γ ^ 2 * (a x * ρ x ^ (α - 2) * φ x ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) (TauCeti.riemannianVolume I M) := by
    have hρ2 : ContinuousOn (fun x ↦ a x * ρ x ^ (α - 2)) Ω :=
      ha.mul (contMDiffOn_rpow_of_ne (α - 2) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
    exact (integrable_mul_sq_exp (affineTau E lam mu + lam - mu) hΩ hu hρ2 hφ hφc
      hφsupp).const_mul (γ ^ 2)
  have hint_eta : Integrable (fun x ↦ γ * (a x * ρ x ^ (α + 2 * γ - 1) *
      inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
      Real.exp (affineTau E lam mu * u x))) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hηΩ ?_ fun x hx ↦ ?_
    · have hρb : ContinuousOn (fun x ↦ ρ x ^ (α + 2 * γ - 1)) Ω :=
        (contMDiffOn_rpow_of_ne (α + 2 * γ - 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have h1 := continuousOn_mgradient hΩ hη.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul (((ha.mul hρb).mul (h1.inner_bundle h2)).mul hexp)
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul, mul_zero]
  refine ⟨hη, hηc, hηΩ, fun x ↦ sq_nonneg _, hwψ, ?_⟩
  have h1 := MeasureTheory.integral_congr_ae (μ := TauCeti.riemannianVolume I M)
    (Filter.Eventually.of_forall hpt1)
  have h2 := MeasureTheory.integral_congr_ae (μ := TauCeti.riemannianVolume I M)
    (Filter.Eventually.of_forall hpt2)
  rw [MeasureTheory.integral_add hint_phi2 hint_eta,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h2
  rw [hint, h1, h2]
  ring

end SharedHelpers

/-! ### 1. $L^2$ Affine Hardy Inequality (`thm1`) -/

section Thm1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
private lemma thm1_weak_rhs_zero (lam mu α C : ℝ) (u ρ η : M → ℝ) :
    (C + (α + 2 * ((1 - α - C) / 2) - 1)) * ∫ x, 1 * ρ x ^ (α + 2 * ((1 - α - C) / 2) - 1 - 1) *
        η x * Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
      ∫ x, ρ x ^ (α + 2 * ((1 - α - C) / 2) - 1) * η x *
        inner ℝ (affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x) (affineGrad I lam mu u ρ x) *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hCβ : C + (α + 2 * ((1 - α - C) / 2) - 1) = 0 := by ring
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp [hCβ, hga]

private lemma thm1_finish (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω)
    (hrem : ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∀ x, 0 ≤ η x) →
      0 ≤ ((1 - α - C) / 2) * ∫ x, ρ x ^ (α + 2 * ((1 - α - C) / 2) - 1) *
        inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M) :
    ((1 - α - C) / 2) ^ 2 * ∫ x, ρ x ^ (α - 2) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let γ : ℝ := (1 - α - C) / 2
  obtain ⟨hη, hηc, hηΩ, hη0, _, hid⟩ := integral_a_mul_rpow_sq_affineGrad lam mu α γ hΩ hu
    (continuousOn_const (c := (1 : ℝ))) hρ hρpos hgrad1 hφ hφc hφsupp
  simp only [one_mul] at hid
  have hterm1 := integral_mul_norm_sq_affineGrad_div_nonneg (I := I) lam mu u
    (c := fun x ↦ ρ x ^ (α + 2 * γ)) (d := fun x ↦ ρ x ^ γ)
    (fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) _).le) hφsupp
  have hterm3 := hrem hη hηc hηΩ hη0
  rw [hid]
  dsimp only [γ] at hterm1 hterm3 ⊢
  linarith

/-- **Affine $L^2$-Hardy inequality**, subharmonic weight case (`thm1(i)`): when $\Delta^D \rho
\leq \frac{C}{\rho}V^{\lambda-\mu}$ and
$1 - \alpha - C > 0$,
$$\int_M \rho^\alpha |\nabla^D \phi|^2 V^{\tau+\lambda-\mu}\,dv_g \geq
\left(\frac{1-\alpha-C}{2}\right)^2 \int_M \rho^{\alpha-2}\phi^2 V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm1_le (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hCα : 0 < 1 - α - C)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((1 - α - C) / 2) ^ 2 * ∫ x, ρ x ^ (α - 2) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  refine thm1_finish lam mu α C hΩ hu hρ hρpos hgrad1 hφ hφc hφsupp fun {η} hη hηc hηΩ hη0 ↦ ?_
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le lam mu C
    (α + 2 * ((1 - α - C) / 2) - 1) hΩ hu (contMDiffOn_const (c := (1 : ℝ)))
    (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ hη hηc hηΩ hη0
  rw [thm1_weak_rhs_zero lam mu α C u ρ η] at hweak
  simp only [one_mul] at hweak
  exact mul_nonneg (by linarith) (by linarith)

/-- **Affine $L^2$-Hardy inequality**, superharmonic weight case (`thm1(ii)`): when $\Delta^D
\rho \geq \frac{C}{\rho}V^{\lambda-\mu}$ and
$\alpha + C - 1 > 0$,
$$\int_M \rho^\alpha |\nabla^D \phi|^2 V^{\tau+\lambda-\mu}\,dv_g \geq
\left(\frac{\alpha+C-1}{2}\right)^2 \int_M \rho^{\alpha-2}\phi^2 V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm1_ge (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hCα : 0 < α + C - 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((α + C - 1) / 2) ^ 2 * ∫ x, ρ x ^ (α - 2) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  have hsq : ((1 - α - C) / 2) ^ 2 = ((α + C - 1) / 2) ^ 2 := by ring
  rw [← hsq]
  refine thm1_finish lam mu α C hΩ hu hρ hρpos hgrad1 hφ hφc hφsupp fun {η} hη hηc hηΩ hη0 ↦ ?_
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C
    (α + 2 * ((1 - α - C) / 2) - 1) hΩ hu (contMDiffOn_const (c := (1 : ℝ)))
    (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ hη hηc hηΩ hη0
  rw [thm1_weak_rhs_zero lam mu α C u ρ η] at hweak
  simp only [one_mul] at hweak
  have hneg := mul_nonneg (show 0 ≤ -((1 - α - C) / 2) by linarith) hweak
  linarith

end Thm1

/-! ### 2. Two-Weight Affine Hardy Inequality (`thm4`) -/

section Thm4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Two-weight $L^2$ affine Hardy inequality with remainder** (`thm4`):
for weights $a, b$ and positive $w \in C^1(\Omega)$ satisfying
$-V^\tau \mathrm{div}^D(a\nabla^D w) \geq b w V^{\tau+\mu-\lambda}$ weakly on $\Omega$,
$$\int_M \bigl(a|\nabla^D\phi|^2 V^{\tau+\lambda-\mu} - b\phi^2 V^{\tau+\mu-\lambda}\bigr)\,dv_g
\geq \int_M a w^2 \left|\nabla^D\left(\frac{\phi}{w}\right)\right|^2
V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm4 (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a b w φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω)
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) (hwpos : ∀ x ∈ Ω, 0 < w x)
    (hw_ineq : IsWeakNegAffineDivWeightedGradGe I lam mu u a w
      (fun x ↦ b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, a x * w x ^ 2 * ‖affineGrad I lam mu u (fun y ↦ φ y / w y) x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, (a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) -
        b x * φ x ^ 2 * Real.exp ((affineTau E lam mu + mu - lam) * u x))
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨_, _, _, hη, hηc, hηsupp, hwψ, _, hid⟩ :=
    weighted_affineGrad_sq_decomposition lam mu hΩ hu ha hw (fun x hx ↦ (hwpos x hx).ne')
      hφ hφc hφsupp
  have hη0 : ∀ x, 0 ≤ w x * (φ x / w x) ^ 2 := fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (hwpos x hx).le (sq_nonneg _)
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0]
  rw [isWeakNegAffineDivWeightedGradGe_def] at hw_ineq
  have hweak := hw_ineq hη hηc hηsupp hη0
  have hlhs_eq : (fun x ↦ (w x * (φ x / w x) ^ 2) *
      (b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x))) =
      fun x ↦ b x * φ x ^ 2 * Real.exp ((affineTau E lam mu + mu - lam) * u x) := by
    funext x
    have hsq : w x ^ 2 * (φ x / w x) ^ 2 = φ x ^ 2 := by rw [← mul_pow, hwψ x]
    calc (w x * (φ x / w x) ^ 2) *
          (b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x))
        = b x * (w x ^ 2 * (φ x / w x) ^ 2) *
            Real.exp ((affineTau E lam mu + mu - lam) * u x) := by ring
      _ = _ := by rw [hsq]
  rw [hlhs_eq] at hweak
  have hint1 := integrable_a_norm_sq_affineGrad lam mu hΩ hu ha hφ hφc hφsupp
  have hint2 := integrable_mul_sq_exp (affineTau E lam mu + mu - lam) hΩ hu hb hφ hφc hφsupp
  rw [MeasureTheory.integral_sub hint1 hint2]
  linarith

/-- **Two-weight $L^2$ affine Hardy inequality** without remainder (`thm4`):
under the hypotheses of `thm4` with $a \geq 0$ on $\Omega$, dropping the nonnegative remainder
yields
$$\int_M b\phi^2 V^{\tau+\mu-\lambda}\,dv_g \leq
\int_M a|\nabla^D\phi|^2 V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm4_drop_remainder (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a b w φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hb : ContinuousOn b Ω) (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) (hwpos : ∀ x ∈ Ω, 0 < w x)
    (hw_ineq : IsWeakNegAffineDivWeightedGradGe I lam mu u a w
      (fun x ↦ b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ∫ x, b x * φ x ^ 2 * Real.exp ((affineTau E lam mu + mu - lam) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  have h4 := thm4 lam mu hΩ hu ha hb hw hwpos hw_ineq hφ hφc hφsupp
  have hrem := integral_mul_norm_sq_affineGrad_div_nonneg (I := I) lam mu u
    (c := fun x ↦ a x * w x ^ 2) (d := w)
    (fun x hx ↦ mul_nonneg (ha0 x hx) (sq_nonneg _)) hφsupp
  rw [MeasureTheory.integral_sub (integrable_a_norm_sq_affineGrad lam mu hΩ hu ha hφ hφc hφsupp)
    (integrable_mul_sq_exp (affineTau E lam mu + mu - lam) hΩ hu hb hφ hφc hφsupp)] at h4
  linarith

end Thm4

end Papers.arxiv_2402_01101

end
