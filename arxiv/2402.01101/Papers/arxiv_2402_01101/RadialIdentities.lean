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

public import Papers.arxiv_2402_01101.WeakBridges

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Radial & Ground-State Affine Identities (`arXiv:2402.01101v1`)

Provides the weighted ground-state expansion `weighted_affineGrad_sq_decomposition`, the radial
test-function identity `integral_mul_rpow_inner_mgradient_affineGrad_rho`, and its weak-Laplacian
consequences `neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le` / `_ge` used across
Sections 3–5 of Wang and Chang (`arXiv:2402.01101v1`).
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section RadialHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- When `‖∇^D ρ‖ = 1` at `x`, `⟨∇ρ, ∇^D ρ⟩ V^τ = V^{τ+λ-μ}` at `x`. -/
theorem inner_mgradient_affineGrad_rho_mul_exp (lam mu : ℝ) {u ρ : M → ℝ}
    {x : M} (hgrad1 : ‖affineGrad I lam mu u ρ x‖ = 1) :
    inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) =
      Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hnorm := congrArg (· ^ 2) hgrad1
  rw [norm_sq_affineGrad, one_pow] at hnorm
  have hmul : Real.exp (2 * (mu - lam) * u x) =
      Real.exp ((mu - lam) * u x) * Real.exp ((mu - lam) * u x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul1 : Real.exp ((mu - lam) * u x) *
      (Real.exp ((mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ 2) = 1 := by
    rw [← mul_assoc, ← hmul, hnorm]
  have hsq : Real.exp ((mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I ρ x‖ ^ 2 =
      Real.exp ((lam - mu) * u x) := by
    rw [eq_inv_of_mul_eq_one_right hmul1, ← Real.exp_neg]; congr 1; ring
  have h1 : inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x) =
      Real.exp ((lam - mu) * u x) := by
    rw [affineGrad_def, real_inner_smul_right, real_inner_self_eq_norm_sq, hsq]
  rw [h1, ← Real.exp_add]; congr 1; ring

/-- Continuity of `x ↦ ‖∇^D φ x‖` on `M` when `u ∈ C¹(M)` and `φ ∈ C¹_c(Ω)`. -/
theorem continuous_norm_affineGrad_of_tsupport_subset
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφsupp : tsupport φ ⊆ Ω) :
    Continuous (fun x ↦ ‖affineGrad I lam mu u φ x‖) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hgw := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
  have hsq_on : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ 2) Ω :=
    (hgw.inner_bundle hgw).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hcont_sq : Continuous (fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hsq_on.continuousAt (hΩ.mem_nhds (hφsupp hx))
    · have hev : (fun y ↦ ‖affineGrad I lam mu u φ y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [affineGrad_eq_zero_of_notMem_tsupport lam mu u hy]
      exact continuousAt_const.congr hev.symm
  exact hcont_sq.sqrt.congr fun x ↦ Real.sqrt_sq (norm_nonneg _)

end RadialHelpers

/-- Weight identity `V^{2(λ-μ)} * V^{τ+μ-λ} = V^{τ+λ-μ}`. -/
theorem exp_two_sub_mul_exp_add_sub {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam mu : ℝ) (u : M → ℝ) (x : M) :
    Real.exp (2 * (lam - mu) * u x) * Real.exp ((affineTau E lam mu + mu - lam) * u x) =
      Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
  rw [← Real.exp_add]; congr 1; ring

section HardyIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise and integral ground-state expansion `φ = w * ψ` for `φ ∈ C¹_c(Ω)` and `0 < w ∈ C¹(Ω)`:
`a V^{τ+λ-μ} |∇^D φ|² = a w² V^{τ+λ-μ} |∇^D ψ|² + a V^τ ⟨∇(w ψ²), ∇^D w⟩`. -/
theorem weighted_affineGrad_sq_decomposition (lam mu : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a w φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω)
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) (hwne : ∀ x ∈ Ω, w x ≠ 0)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    let ψ : M → ℝ := fun x ↦ φ x / w x
    let η : M → ℝ := fun x ↦ w x * ψ x ^ 2
    ContMDiff I 𝓘(ℝ) 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      ContMDiff I 𝓘(ℝ) 1 η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ω ∧
      (∀ x, w x * ψ x = φ x) ∧
      (∀ x, a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) =
        a x * w x ^ 2 * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) +
          a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
            Real.exp (affineTau E lam mu * u x)) ∧
      (∫ x, a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M =
        ∫ x, a x * w x ^ 2 * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
          ∫ x, a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro ψ η
  obtain ⟨hψ, hψc, hψsupp, hwψ⟩ :=
    contMDiff_div_of_tsupport_subset hΩ hw hwne hφ hφc hφsupp
  have hηsupp : tsupport η ⊆ tsupport ψ :=
    closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ by simp [η, h0] at hx)
      (isClosed_tsupport ψ)
  have hηc : HasCompactSupport η := hψc.of_isClosed_subset (isClosed_tsupport η) hηsupp
  have hsq_supp : tsupport (fun x ↦ ψ x ^ 2) ⊆ Ω :=
    (closure_minimal (fun x hx ↦ subset_tsupport ψ fun h0 ↦ by simp [h0] at hx)
      (isClosed_tsupport ψ)).trans hψsupp
  have hη : ContMDiff I 𝓘(ℝ) 1 η :=
    contMDiff_mul_of_tsupport_subset hΩ hw (hψ.pow 2) hsq_supp
  have hηΩ : tsupport η ⊆ Ω := hηsupp.trans hψsupp
  have hpt (x : M) :
      a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) =
        a x * w x ^ 2 * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) +
          a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
            Real.exp (affineTau E lam mu * u x) := by
    by_cases hx : x ∈ Ω
    · have hφeq : φ = fun y ↦ w y * ψ y := funext fun y ↦ (hwψ y).symm
      have hgφ : TauCeti.Manifold.mgradient I φ x =
          w x • TauCeti.Manifold.mgradient I ψ x + ψ x • TauCeti.Manifold.mgradient I w x := by
        rw [hφeq]
        exact mgradient_mul_of_mem hΩ hw hψ hx
      have hsq : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ψ y ^ 2) := hψ.pow 2
      have hgη : TauCeti.Manifold.mgradient I η x =
          w x • TauCeti.Manifold.mgradient I (fun y ↦ ψ y ^ 2) x +
            ψ x ^ 2 • TauCeti.Manifold.mgradient I w x :=
        mgradient_mul_of_mem hΩ hw hsq hx
      have hgψ2 : TauCeti.Manifold.mgradient I (fun y ↦ ψ y ^ 2) x =
          (2 * ψ x) • TauCeti.Manifold.mgradient I ψ x := by
        have hcomp := TauCeti.Manifold.mgradient_comp_hasDerivAt (I := I) (f := ψ)
          (hasDerivAt_pow 2 (ψ x)) ((hψ x).mdifferentiableAt one_ne_zero)
        rw [show (fun y ↦ ψ y ^ 2) = (fun t : ℝ ↦ t ^ 2) ∘ ψ from rfl, hcomp]
        simp
      rw [hgψ2] at hgη
      have hnormφ : ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 =
          w x ^ 2 * ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2 +
            inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I w x) := by
        simp only [hgφ, hgη, norm_add_sq_real, inner_add_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      have hexp1 : Real.exp (2 * (mu - lam) * u x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) =
          Real.exp ((affineTau E lam mu + mu - lam) * u x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp ((mu - lam) * u x) * Real.exp (affineTau E lam mu * u x) =
          Real.exp ((affineTau E lam mu + mu - lam) * u x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [norm_sq_affineGrad, norm_sq_affineGrad, affineGrad_def, real_inner_smul_right, hnormφ]
      calc
        a x * (Real.exp (2 * (mu - lam) * u x) *
            (w x ^ 2 * ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2 +
              inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I w x))) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)
          = a x * w x ^ 2 * (Real.exp (2 * (mu - lam) * u x) *
              ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2) *
              Real.exp ((affineTau E lam mu + lam - mu) * u x) +
            a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I w x) *
              (Real.exp (2 * (mu - lam) * u x) *
                Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by ring
        _ = a x * w x ^ 2 * (Real.exp (2 * (mu - lam) * u x) *
              ‖TauCeti.Manifold.mgradient I ψ x‖ ^ 2) *
              Real.exp ((affineTau E lam mu + lam - mu) * u x) +
            a x * (Real.exp ((mu - lam) * u x) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (TauCeti.Manifold.mgradient I w x)) *
              Real.exp (affineTau E lam mu * u x) := by
            rw [hexp1.trans hexp2.symm]; ring
    · have hxφ : x ∉ tsupport φ := fun h ↦ hx (hφsupp h)
      have hxψ : x ∉ tsupport ψ := fun h ↦ hx (hψsupp h)
      have hxη : x ∉ tsupport η := fun h ↦ hx (hηΩ h)
      rw [affineGrad_eq_zero_of_notMem_tsupport lam mu u hxφ,
        affineGrad_eq_zero_of_notMem_tsupport lam mu u hxψ,
        mgradient_eq_zero_of_notMem_tsupport hxη]
      simp
  have hint_t1 : Integrable (fun x ↦ a x * w x ^ 2 * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x)) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hψc hΩ hψsupp ?_ fun x hx ↦ ?_
    · have hw2 : ContinuousOn (fun x ↦ w x ^ 2) Ω := hw.continuousOn.pow 2
      have hgw := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hψ.contMDiffOn
      have hnorm : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u ψ x‖ ^ 2) Ω :=
        (hgw.inner_bundle hgw).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact ((ha.mul hw2).mul hnorm).mul hexp
    · rw [affineGrad_eq_zero_of_notMem_tsupport lam mu u hx]
      simp
  have hint_t2 : Integrable (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
      (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x))
      (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hηΩ ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_mgradient hΩ hη.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hw
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (ha.mul (h1.inner_bundle h2)).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul]
  refine ⟨hψ, hψc, hψsupp, hη, hηc, hηΩ, hwψ, hpt, ?_⟩
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_add hint_t1 hint_t2]

/-- Weighted radial test-function identity for `ρ ∈ C¹(Ω)`, `0 < ρ` on `Ω`, `‖∇^D ρ‖ = 1` on `Ω`,
`a ∈ C¹(Ω)`, and `η ∈ C¹_c(Ω)`. -/
theorem integral_mul_rpow_inner_mgradient_affineGrad_rho (lam mu β : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a ρ η : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω) :
    let ζ : M → ℝ := fun x ↦ a x * ρ x ^ β * η x
    ContMDiff I 𝓘(ℝ) 1 ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Ω ∧
      (∫ x, a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
          (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
          ∂TauCeti.riemannianVolume I M =
        ∫ x, inner ℝ (TauCeti.Manifold.mgradient I ζ x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M -
          β * ∫ x, a x * ρ x ^ (β - 1) * η x *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M -
          ∫ x, ρ x ^ β * η x *
            inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro ζ
  have hρβ : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ β) Ω :=
    contMDiffOn_rpow_of_ne β hρ fun x hx ↦ (hρpos x hx).ne'
  have haρ : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ a x * ρ x ^ β) Ω := ha.mul hρβ
  have hζsupp : tsupport ζ ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun h0 ↦ hx (by simp [ζ, h0]))
      (isClosed_tsupport η)
  have hζΩ : tsupport ζ ⊆ Ω := hζsupp.trans hsupp
  have hζc : HasCompactSupport ζ := hηc.of_isClosed_subset (isClosed_tsupport ζ) hζsupp
  have hζcont : ContMDiff I 𝓘(ℝ) 1 ζ := contMDiff_mul_of_tsupport_subset hΩ haρ hη hsupp
  have hpt (x : M) :
      a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x) =
        inner ℝ (TauCeti.Manifold.mgradient I ζ x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) -
          β * (a x * ρ x ^ (β - 1) * η x *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)) -
          ρ x ^ β * η x *
            inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    by_cases hx : x ∈ Ω
    · have hgζ : TauCeti.Manifold.mgradient I ζ x =
          (a x * ρ x ^ β) • TauCeti.Manifold.mgradient I η x +
            η x • TauCeti.Manifold.mgradient I (fun y ↦ a y * ρ y ^ β) x :=
        mgradient_mul_of_mem hΩ haρ hη hx
      have ha_diff : MDifferentiableAt I 𝓘(ℝ) a x :=
        mdifferentiableAt_of_contMDiffOn hΩ ha le_rfl hx
      have hρ_diff : MDifferentiableAt I 𝓘(ℝ) ρ x :=
        mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
      have hρβ_diff : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ρ y ^ β) x :=
        mdifferentiableAt_of_contMDiffOn hΩ hρβ le_rfl hx
      have hgaρ : TauCeti.Manifold.mgradient I (fun y ↦ a y * ρ y ^ β) x =
          a x • ((β * ρ x ^ (β - 1)) • TauCeti.Manifold.mgradient I ρ x) +
            ρ x ^ β • TauCeti.Manifold.mgradient I a x := by
        rw [← mgradient_rpow_of_pos β hρ_diff (hρpos x hx),
          TauCeti.Manifold.mgradient_def, mvfderiv_fun_mul ha_diff hρβ_diff,
          map_add, map_smul, map_smul, ← TauCeti.Manifold.mgradient_def,
          ← TauCeti.Manifold.mgradient_def]
      have hρ_inner := inner_mgradient_affineGrad_rho_mul_exp lam mu (hgrad1 x hx)
      have ha_inner : inner ℝ (TauCeti.Manifold.mgradient I a x) (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x) =
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
            Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [affineGrad_def I lam mu u a x, real_inner_smul_left, mul_comm (Real.exp _),
          mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hR : inner ℝ (TauCeti.Manifold.mgradient I ζ x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) =
          a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
              (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x) +
            β * (a x * ρ x ^ (β - 1) * η x *
              Real.exp ((affineTau E lam mu + lam - mu) * u x)) +
            ρ x ^ β * η x * inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
              Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [hgζ, hgaρ]
        simp only [smul_add, inner_add_left, real_inner_smul_left]
        calc (a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
                (affineGrad I lam mu u ρ x) +
              (η x * (a x * (β * ρ x ^ (β - 1) *
                inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x))) +
              η x * (ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I a x)
                (affineGrad I lam mu u ρ x)))) * Real.exp (affineTau E lam mu * u x)
            = a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
                (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x) +
              β * a x * ρ x ^ (β - 1) * η x *
                (inner ℝ (TauCeti.Manifold.mgradient I ρ x) (affineGrad I lam mu u ρ x) *
                  Real.exp (affineTau E lam mu * u x)) +
              ρ x ^ β * η x * (inner ℝ (TauCeti.Manifold.mgradient I a x)
                (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)) := by ring
          _ = _ := by rw [hρ_inner, ha_inner]; ring
      rw [hR]
      ring
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      have hxζ : x ∉ tsupport ζ := fun h ↦ hxη (hζsupp h)
      rw [image_eq_zero_of_notMem_tsupport hxη,
        mgradient_eq_zero_of_notMem_tsupport hxη,
        mgradient_eq_zero_of_notMem_tsupport hxζ]
      simp
  have hint_ζ : Integrable (fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I ζ x)
      (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x))
      (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hζc hΩ hζΩ ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_mgradient hΩ hζcont.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact (h1.inner_bundle h2).mul hexp
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, zero_mul]
  have hint_mid : Integrable (fun x ↦ β * (a x * ρ x ^ (β - 1) * η x *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have hρb : ContinuousOn (fun x ↦ ρ x ^ (β - 1)) Ω :=
        (contMDiffOn_rpow_of_ne (β - 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul
        (((ha.continuousOn.mul hρb).mul hη.continuous.continuousOn).mul hexp)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_a : Integrable (fun x ↦ ρ x ^ β * η x *
      inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
      Real.exp ((affineTau E lam mu + lam - mu) * u x)) (TauCeti.riemannianVolume I M) := by
    refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn ha
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact ((hρβ.continuousOn.mul hη.continuous.continuousOn).mul (h1.inner_bundle h2)).mul hexp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨hζcont, hζc, hζΩ, ?_⟩
  have hsub1 := MeasureTheory.integral_sub (hint_ζ.sub hint_mid) hint_a
  dsimp only [Pi.sub_apply] at hsub1
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt), hsub1,
    MeasureTheory.integral_sub hint_ζ hint_mid, MeasureTheory.integral_const_mul]

end HardyIdentities

private lemma neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_aux
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    (lam mu C β : ℝ) {Ω : Set M} {u a ρ η : M → ℝ}
    (ha0 : ∀ x ∈ Ω, 0 ≤ a x) (hρpos : ∀ x ∈ Ω, 0 < ρ x) (hsupp : tsupport η ⊆ Ω)
    (hη0 : ∀ x, 0 ≤ η x) :
    (∀ x, 0 ≤ a x * ρ x ^ β * η x) ∧
      (fun x ↦ Real.exp (affineTau E lam mu * u x) * (a x * ρ x ^ β * η x) *
          (C / ρ x * Real.exp ((lam - mu) * u x))) =
        fun x ↦ C * (a x * ρ x ^ (β - 1) * η x *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
  classical
  refine ⟨fun x ↦ ?_, funext fun x ↦ ?_⟩
  · by_cases hx : x ∈ Ω
    · exact mul_nonneg (mul_nonneg (ha0 x hx) (Real.rpow_pos_of_pos (hρpos x hx) β).le) (hη0 x)
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [hηx]
  · by_cases hx : x ∈ Ω
    · have hρ0 : ρ x ≠ 0 := (hρpos x hx).ne'
      have hexp : Real.exp (affineTau E lam mu * u x) * Real.exp ((lam - mu) * u x) =
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrpow : ρ x ^ β / ρ x = ρ x ^ (β - 1) := by
        rw [Real.rpow_sub (hρpos x hx), Real.rpow_one]
      calc Real.exp (affineTau E lam mu * u x) * (a x * ρ x ^ β * η x) *
            (C / ρ x * Real.exp ((lam - mu) * u x))
          = C * (a x * (ρ x ^ β / ρ x) * η x *
              (Real.exp (affineTau E lam mu * u x) * Real.exp ((lam - mu) * u x))) := by
            field_simp [hρ0]
        _ = C * (a x * ρ x ^ (β - 1) * η x *
              Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by rw [hrpow, hexp]
    · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [hηx]

section WeakRadialConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Weak `Δ^D ρ ≤ (C/ρ) V^{λ-μ}` consequence for radial test function `a * ρ^β * η`. -/
theorem neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_le (lam mu C β : ℝ)
    {Ω : Set M} (hΩ : IsOpen Ω) {u a ρ η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianLe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω)
    (hη0 : ∀ x, 0 ≤ η x) :
    -∫ x, a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
        (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
        ∂TauCeti.riemannianVolume I M ≤
      (C + β) * ∫ x, a x * ρ x ^ (β - 1) * η x *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        ∫ x, ρ x ^ β * η x *
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨hζcont, hζc, hζΩ, hid⟩ :=
    integral_mul_rpow_inner_mgradient_affineGrad_rho lam mu β hΩ hu ha hρ hρpos hgrad1 hη hηc hsupp
  obtain ⟨hζ0, hrhs_eq⟩ := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_aux
    (E := E) lam mu C β ha0 hρpos hsupp hη0
  rw [isWeakAffineLaplacianLe_def] at hΔ
  have hweak := hΔ hζcont hζc hζΩ hζ0
  rw [hrhs_eq, MeasureTheory.integral_const_mul] at hweak
  rw [hid]
  linarith

/-- Weak `Δ^D ρ ≥ (C/ρ) V^{λ-μ}` consequence for radial test function `a * ρ^β * η`. -/
theorem neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge (lam mu C β : ℝ)
    {Ω : Set M} (hΩ : IsOpen Ω) {u a ρ η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω)
    (hη0 : ∀ x, 0 ≤ η x) :
    (C + β) * ∫ x, a x * ρ x ^ (β - 1) * η x *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        ∫ x, ρ x ^ β * η x *
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, a x * ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x)
        (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  obtain ⟨hζcont, hζc, hζΩ, hid⟩ :=
    integral_mul_rpow_inner_mgradient_affineGrad_rho lam mu β hΩ hu ha hρ hρpos hgrad1 hη hηc hsupp
  obtain ⟨hζ0, hlhs_eq⟩ := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_aux
    (E := E) lam mu C β ha0 hρpos hsupp hη0
  rw [isWeakAffineLaplacianGe_def] at hΔ
  have hweak := hΔ hζcont hζc hζΩ hζ0
  rw [hlhs_eq, MeasureTheory.integral_const_mul] at hweak
  rw [hid]
  linarith

end WeakRadialConsequences

end Papers.arxiv_2402_01101

end
