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

public import Papers.arxiv_2402_01101.AffineConnection

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Distributional Affine Differential Inequalities & Regularity Tools (`arXiv:2402.01101v1`)

Provides the distributional (weak) differential inequality predicates and first-order regularity,
chain-rule, support, integrability, and cutoff tools needed for Sections 3–5 of Wang and Chang
(`arXiv:2402.01101v1`):
* `IsWeakAffineLaplacianLe` / `IsWeakAffineLaplacianGe`: weak interpretations of
  $\Delta^{D^{\lambda,\mu}}\rho \leq f$ and $\Delta^{D^{\lambda,\mu}}\rho \geq f$ on an open
  domain $\Omega \subseteq M$ against nonnegative $C^1_c(\Omega)$ test functions;
* `IsWeakNegAffineDivWeightedGradGe`: weak interpretation of
  $-V^\tau\mathrm{div}^{D^{\lambda,\mu}}(a\nabla^{D^{\lambda,\mu}} w) \geq g$ on $\Omega$;
* $C^1$ regularity and gradients (`mgradient_abs_rpow`, `mgradient_rpow_of_pos`,
  `mgradient_log_of_pos`) for $|\phi|^p$ ($p > 1$), $\rho^s$, $\ln\rho$, and products
  with functions supported in $\Omega$;
* `integrable_of_continuousOn_of_eq_zero_outside` and
  `exists_contMDiff_cutoff_of_isCompact_subset_isOpen`.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

/-! ### 1. Distributional differential inequality predicates -/

section WeakPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Distributional interpretation of $\Delta^{D^{\lambda,\mu}}\rho \leq f$ on an open set
$\Omega \subseteq M$: for every nonnegative $\eta \in C^1_c(\Omega)$,
$-\int_M \langle\nabla\eta, \nabla^{D^{\lambda,\mu}}\rho\rangle V^\tau\,dv_g \leq
\int_M V^\tau\,\eta\,f\,dv_g$. -/
def IsWeakAffineLaplacianLe (lam mu : ℝ) (u ρ f : M → ℝ) (Ω : Set M) : Prop :=
  ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ x, 0 ≤ η x) →
    -∫ x, inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, Real.exp (affineTau E lam mu * u x) * η x * f x
        ∂TauCeti.riemannianVolume I M

/-- Definitional expansion of `IsWeakAffineLaplacianLe`. -/
theorem isWeakAffineLaplacianLe_def (lam mu : ℝ) (u ρ f : M → ℝ) (Ω : Set M) :
    IsWeakAffineLaplacianLe I lam mu u ρ f Ω ↔
      ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
        (∀ x, 0 ≤ η x) →
        -∫ x, inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M ≤
          ∫ x, Real.exp (affineTau E lam mu * u x) * η x * f x
            ∂TauCeti.riemannianVolume I M := by
  rw [IsWeakAffineLaplacianLe]

/-- Distributional interpretation of $\Delta^{D^{\lambda,\mu}}\rho \geq f$ on an open set
$\Omega \subseteq M$: for every nonnegative $\eta \in C^1_c(\Omega)$,
$\int_M V^\tau\,\eta\,f\,dv_g \leq
-\int_M \langle\nabla\eta, \nabla^{D^{\lambda,\mu}}\rho\rangle V^\tau\,dv_g$. -/
def IsWeakAffineLaplacianGe (lam mu : ℝ) (u ρ f : M → ℝ) (Ω : Set M) : Prop :=
  ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ x, 0 ≤ η x) →
    ∫ x, Real.exp (affineTau E lam mu * u x) * η x * f x
        ∂TauCeti.riemannianVolume I M ≤
      -∫ x, inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M

/-- Definitional expansion of `IsWeakAffineLaplacianGe`. -/
theorem isWeakAffineLaplacianGe_def (lam mu : ℝ) (u ρ f : M → ℝ) (Ω : Set M) :
    IsWeakAffineLaplacianGe I lam mu u ρ f Ω ↔
      ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
        (∀ x, 0 ≤ η x) →
        ∫ x, Real.exp (affineTau E lam mu * u x) * η x * f x
            ∂TauCeti.riemannianVolume I M ≤
          -∫ x, inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  rw [IsWeakAffineLaplacianGe]

/-- Distributional interpretation of
$-V^\tau\,\mathrm{div}^{D^{\lambda,\mu}}(a\nabla^{D^{\lambda,\mu}} w) \geq g$ on $\Omega$:
for every nonnegative $\eta \in C^1_c(\Omega)$,
$\int_M \eta\,g\,dv_g \leq
\int_M a\,\langle\nabla\eta, \nabla^{D^{\lambda,\mu}} w\rangle V^\tau\,dv_g$. -/
def IsWeakNegAffineDivWeightedGradGe (lam mu : ℝ) (u a w g : M → ℝ) (Ω : Set M) : Prop :=
  ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
    (∀ x, 0 ≤ η x) →
    ∫ x, η x * g x ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M

/-- Definitional expansion of `IsWeakNegAffineDivWeightedGradGe`. -/
theorem isWeakNegAffineDivWeightedGradGe_def (lam mu : ℝ) (u a w g : M → ℝ) (Ω : Set M) :
    IsWeakNegAffineDivWeightedGradGe I lam mu u a w g Ω ↔
      ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
        (∀ x, 0 ≤ η x) →
        ∫ x, η x * g x ∂TauCeti.riemannianVolume I M ≤
          ∫ x, a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
            Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  rw [IsWeakNegAffineDivWeightedGradGe]

end WeakPredicates

/-! ### 2. Open-support regularity, chain rules, and support properties -/

section RegularityReal

/-- For `1 < p`, the map `x ↦ |x| ^ p` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ p) := by
  rw [contDiff_one_iff_deriv]
  have hdiff : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ |t| ^ p) (p * |x| ^ (p - 2) * x) x :=
    fun x ↦ hasDerivAt_abs_rpow x hp
  refine ⟨fun x ↦ (hdiff x).differentiableAt, ?_⟩
  have hderiv : deriv (fun t : ℝ ↦ |t| ^ p) = fun x ↦ p * |x| ^ (p - 2) * x :=
    funext fun x ↦ (hdiff x).deriv
  rw [hderiv, continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, mul_zero, Metric.tendsto_nhds]
    intro ε hε
    have hpos : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hexp : Filter.Tendsto (fun y : ℝ ↦ p * |y| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have ht : Filter.Tendsto (fun y : ℝ ↦ |y| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have h0 : ContinuousAt (fun y : ℝ ↦ |y| ^ (p - 1)) 0 :=
          (continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hp1.le)
        rw [ContinuousAt, abs_zero, Real.zero_rpow hp1.ne'] at h0
        exact h0
      simpa [mul_zero] using ht.const_mul p
    filter_upwards [hexp (Metric.ball_mem_nhds 0 hε)] with y hy
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    rw [Real.dist_eq, sub_zero]
    have hnorm : |p * |y| ^ (p - 2) * y| = p * |y| ^ (p - 1) := by
      by_cases hy0 : y = 0
      · simp [hy0, Real.zero_rpow hp1.ne']
      · have hypos : 0 < |y| := abs_pos.mpr hy0
        rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (Real.rpow_pos_of_pos hypos _),
          mul_assoc, ← Real.rpow_add_one hypos.ne']
        congr 2
        ring
    rw [hnorm]
    exact (le_abs_self _).trans_lt hy
  · have hc1 : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 2)) x :=
      continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx))
    exact (continuousAt_const.mul hc1).mul continuousAt_id

end RegularityReal

section RegularityAndChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If `φ` is `C¹` on `M` and `1 < p`, then `x ↦ |φ x| ^ p` is `C¹` on `M`. -/
theorem contMDiff_abs_rpow {φ : M → ℝ} {p : ℝ} (hp : 1 < p) (hφ : ContMDiff I 𝓘(ℝ) 1 φ) :
    ContMDiff I 𝓘(ℝ) 1 (fun x ↦ |φ x| ^ p) :=
  (contDiff_abs_rpow hp).comp_contMDiff hφ

/-- Compact support is preserved by `x ↦ |φ x| ^ p` when `p ≠ 0`. -/
theorem hasCompactSupport_abs_rpow {φ : M → ℝ} {p : ℝ} (hp : p ≠ 0)
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ |φ x| ^ p) := by
  refine hφ.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_)
    (isClosed_tsupport _))
  exact subset_tsupport φ fun h0 ↦ hx (by simp [h0, Real.zero_rpow hp])

/-- Pointwise manifold differentiability of a function that is `C^n` (`1 ≤ n`) on an open set. -/
theorem mdifferentiableAt_of_contMDiffOn {n : ℕ∞ω} {Ω : Set M} (hΩ : IsOpen Ω)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) n f Ω) (hn : 1 ≤ n) {x : M} (hx : x ∈ Ω) :
    MDifferentiableAt I 𝓘(ℝ) f x :=
  (hf.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt (lt_of_lt_of_le zero_lt_one hn).ne'

/-- Multiplying a `C^n` function on an open set `Ω` by a globally `C^n` function supported inside
`Ω` produces a globally `C^n` function on `M`. -/
theorem contMDiff_mul_of_tsupport_subset {n : ℕ∞ω} {Ω : Set M} (hΩ : IsOpen Ω)
    {f g : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) n f Ω) (hg : ContMDiff I 𝓘(ℝ) n g)
    (hsupp : tsupport g ⊆ Ω) :
    ContMDiff I 𝓘(ℝ) n (fun x ↦ f x * g x) := by
  intro x
  by_cases hx : x ∈ tsupport g
  · exact (hf.contMDiffAt (hΩ.mem_nhds (hsupp hx))).mul (hg x)
  · have hev : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- Same as `contMDiff_mul_of_tsupport_subset` when the factor on `Ω` is continuous on `Ω`. -/
theorem continuous_mul_of_tsupport_subset {Ω : Set M} (hΩ : IsOpen Ω)
    {f g : M → ℝ} (hf : ContinuousOn f Ω) (hg : Continuous g) (hsupp : tsupport g ⊆ Ω) :
    Continuous (fun x ↦ f x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport g
  · exact (hf.continuousAt (hΩ.mem_nhds (hsupp hx))).mul hg.continuousAt
  · have hev : (fun y ↦ f y * g y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

/-- Regularity of real powers `ρ ^ s` on an open set where `ρ ≠ 0`. -/
theorem contMDiffOn_rpow_of_ne {n : ℕ∞ω} {Ω : Set M} (s : ℝ)
    {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) n ρ Ω) (hne : ∀ x ∈ Ω, ρ x ≠ 0) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ ρ x ^ s) Ω := fun x hx ↦
  ((Real.contDiffAt_rpow_const_of_ne (n := (⊤ : ℕ∞ω)) (hne x hx)).of_le
    le_top).comp_contMDiffWithinAt (hρ x hx)

/-- Regularity of `log ∘ ρ` on an open set where `ρ ≠ 0`. -/
theorem contMDiffOn_log_of_ne {n : ℕ∞ω} {Ω : Set M}
    {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) n ρ Ω) (hne : ∀ x ∈ Ω, ρ x ≠ 0) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ Real.log (ρ x)) Ω := fun x hx ↦
  ((Real.contDiffAt_log (n := (⊤ : ℕ∞ω)).mpr (hne x hx)).of_le
    le_top).comp_contMDiffWithinAt (hρ x hx)

/-- Quotient `ψ := fun x ↦ φ x / w x` is globally `C¹` with compact support in `Ω`. -/
theorem contMDiff_div_of_tsupport_subset {Ω : Set M} (hΩ : IsOpen Ω)
    {w φ : M → ℝ} (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) (hwne : ∀ x ∈ Ω, w x ≠ 0)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    let ψ : M → ℝ := fun x ↦ φ x / w x
    ContMDiff I 𝓘(ℝ) 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      (∀ x, w x * ψ x = φ x) := by
  intro ψ
  have hts : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx ?_) (isClosed_tsupport φ)
    simp only [ψ, h0, zero_div]
  have hc : ContMDiff I 𝓘(ℝ) 1 ψ := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hxΩ : x ∈ Ω := hsupp hx
      exact (hφ x).div₀ (hw.contMDiffAt (hΩ.mem_nhds hxΩ)) (hwne x hxΩ)
    · have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hcomp : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hts
  refine ⟨hc, hcomp, hts.trans hsupp, fun x ↦ ?_⟩
  by_cases hx : x ∈ Ω
  · simp [ψ, mul_div_cancel₀ _ (hwne x hx)]
  · have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
    simp [ψ, hx0]

/-- `mvfderiv` vanishes at any point outside the topological support of `f`. -/
theorem mvfderiv_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    mvfderiv I f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.mvfderiv_eq]
  ext v
  simp

section GradientOps

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Gradient of `x ↦ |φ x| ^ p` for `1 < p` and differentiable `φ`. -/
theorem mgradient_abs_rpow {φ : M → ℝ} {p : ℝ} (hp : 1 < p) {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) :
    TauCeti.Manifold.mgradient I (fun y ↦ |φ y| ^ p) x =
      (p * |φ x| ^ (p - 2) * φ x) • TauCeti.Manifold.mgradient I φ x :=
  TauCeti.Manifold.mgradient_comp_hasDerivAt (f := φ) (hasDerivAt_abs_rpow (φ x) hp) hφ

/-- Gradient of `x ↦ ρ x ^ s` at points where `0 < ρ x` and `ρ` is differentiable. -/
theorem mgradient_rpow_of_pos (s : ℝ) {ρ : M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x) (hpos : 0 < ρ x) :
    TauCeti.Manifold.mgradient I (fun y ↦ ρ y ^ s) x =
      (s * ρ x ^ (s - 1)) • TauCeti.Manifold.mgradient I ρ x :=
  TauCeti.Manifold.mgradient_comp_hasDerivAt (f := ρ) (Real.hasDerivAt_rpow_const (Or.inl hpos.ne'))
    hρ

/-- Gradient of `x ↦ Real.log (ρ x)` at points where `0 < ρ x` and `ρ` is differentiable. -/
theorem mgradient_log_of_pos {ρ : M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x) (hpos : 0 < ρ x) :
    TauCeti.Manifold.mgradient I (fun y ↦ Real.log (ρ y)) x =
      (ρ x)⁻¹ • TauCeti.Manifold.mgradient I ρ x :=
  TauCeti.Manifold.mgradient_comp_hasDerivAt (f := ρ) (Real.hasDerivAt_log hpos.ne') hρ

/-- Product rule for `mgradient` on `f * g` at points of an open set `Ω` where `f` and `g`
are differentiable. -/
theorem mgradient_mul_of_mem {Ω : Set M} (hΩ : IsOpen Ω)
    {f g : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f Ω) (hg : ContMDiff I 𝓘(ℝ) 1 g)
    {x : M} (hx : x ∈ Ω) :
    TauCeti.Manifold.mgradient I (fun y ↦ f y * g y) x =
      f x • TauCeti.Manifold.mgradient I g x + g x • TauCeti.Manifold.mgradient I f x := by
  have hfx : MDifferentiableAt I 𝓘(ℝ) f x :=
    mdifferentiableAt_of_contMDiffOn hΩ hf le_rfl hx
  have hgx : MDifferentiableAt I 𝓘(ℝ) g x := (hg x).mdifferentiableAt one_ne_zero
  rw [TauCeti.Manifold.mgradient_def, mvfderiv_fun_mul hfx hgx, map_add, map_smul, map_smul,
    ← TauCeti.Manifold.mgradient_def, ← TauCeti.Manifold.mgradient_def]

/-- `mgradient` vanishes at any point outside the topological support of `f`. -/
theorem mgradient_eq_zero_of_notMem_tsupport {f : M → ℝ} {x : M} (hx : x ∉ tsupport f) :
    TauCeti.Manifold.mgradient I f x = 0 := by
  have hgrad : mvfderiv I f x = 0 := mvfderiv_eq_zero_of_notMem_tsupport hx
  simp [TauCeti.Manifold.mgradient_def, hgrad]

/-- `tsupport` of `mgradient I f` is contained in `tsupport f`. -/
theorem tsupport_mgradient_subset (f : M → ℝ) :
    tsupport (α := E) (TauCeti.Manifold.mgradient I f) ⊆ tsupport f :=
  closure_minimal (fun x hx ↦ by_contra fun hn ↦
    hx (mgradient_eq_zero_of_notMem_tsupport (x := x) hn)) (isClosed_tsupport f)

end GradientOps

section AffineGradientOps

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Affine gradient of `x ↦ ρ x ^ s` at points where `0 < ρ x` and `ρ` is differentiable. -/
theorem affineGrad_rpow_of_pos (lam mu s : ℝ) {u ρ : M → ℝ} {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ) ρ x) (hpos : 0 < ρ x) :
    affineGrad I lam mu u (fun y ↦ ρ y ^ s) x =
      (s * ρ x ^ (s - 1)) • affineGrad I lam mu u ρ x := by
  rw [affineGrad_def, affineGrad_def, mgradient_rpow_of_pos s hρ hpos, smul_comm]

/-- `affineGrad` vanishes off `tsupport φ`. -/
theorem affineGrad_eq_zero_of_notMem_tsupport (lam mu : ℝ) (u : M → ℝ)
    {φ : M → ℝ} {x : M} (hx : x ∉ tsupport φ) :
    affineGrad I lam mu u φ x = 0 := by
  rw [affineGrad_def, mgradient_eq_zero_of_notMem_tsupport hx, smul_zero]

end AffineGradientOps

section AffineLaplacianOps

variable [IsManifold I 2 M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- `affineLaplacian` vanishes off `tsupport φ`. -/
theorem affineLaplacian_eq_zero_of_notMem_tsupport
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) (u : M → ℝ) {φ : M → ℝ} {x : M} (hx : x ∉ tsupport φ) :
    affineLaplacian I lam mu u φ x = 0 := by
  have hg : TauCeti.Manifold.mgradient I φ x = 0 := mgradient_eq_zero_of_notMem_tsupport hx
  have hmem : x ∉ tsupport (α := E) (TauCeti.Manifold.mgradient I φ) :=
    fun h ↦ hx (tsupport_mgradient_subset φ h)
  have hdiv : TauCeti.Manifold.laplaceBeltrami I φ x = 0 := by
    rw [TauCeti.Manifold.laplaceBeltrami_def]
    exact TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport I hmem
  rw [affineLaplacian_def, hdiv, hg]
  simp

end AffineLaplacianOps

end RegularityAndChainRule

/-! ### 3. Integrability and smooth cutoffs on open sets -/

section IntegrabilityTools

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M]

/-- A function that is continuous on an open set `Ω` and vanishes off a compact `K ⊆ Ω` is
integrable against any measure finite on compact sets. -/
theorem integrable_of_continuousOn_of_eq_zero_outside
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {f : M → ℝ} (hf : ContinuousOn f Ω) (hzero : ∀ x ∉ K, f x = 0) :
    Integrable f μ := by
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · exact hf.continuousAt (hΩ.mem_nhds (hKΩ hx))
    · have h0 : ContinuousAt (fun _ : M ↦ (0 : ℝ)) x := continuousAt_const
      refine h0.congr ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (hzero y hy).symm
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hzero)

end IntegrabilityTools

section Cutoffs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth compactly supported cutoff equal to `1` on an open neighborhood of a compact set `K`
inside an open set `Ω`. -/
theorem exists_contMDiff_cutoff_of_isCompact_subset_isOpen
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hU' : IsOpen (interior K' ∩ Ω) := isOpen_interior.inter hΩ
  have hKU' : K ⊆ interior K' ∩ Ω := subset_inter hKK' hKΩ
  obtain ⟨V, hV, hKV, hVcl⟩ := hK.exists_isOpen_closure_subset (hU'.mem_nhdsSet.mpr hKU')
  obtain ⟨W, hW, hKW, hWcl⟩ := hK.exists_isOpen_closure_subset (hV.mem_nhdsSet.mpr hKV)
  obtain ⟨χ, hχ, hχrange, hχsupp, hχone⟩ :=
    _root_.IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) isClosed_closure hV hWcl
  have hχK' : tsupport χ ⊆ K' :=
    hχsupp.trans (subset_closure.trans (hVcl.trans (inter_subset_left.trans interior_subset)))
  refine ⟨χ, hχ, hK'.of_isClosed_subset (isClosed_tsupport χ) hχK',
    hχsupp.trans (subset_closure.trans (hVcl.trans inter_subset_right)), hχrange,
    W, hW, hKW, fun x hx ↦ (hχone x).mp (subset_closure hx)⟩

end Cutoffs

end Papers.arxiv_2402_01101

end
