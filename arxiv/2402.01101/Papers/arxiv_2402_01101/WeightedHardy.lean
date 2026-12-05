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

public import Papers.arxiv_2402_01101.Hardy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Weighted Affine Hardy Corollaries (`arXiv:2402.01101v1`, Section 3)

Formalizes Corollaries `cor01`–`cor04` from Section 3 of Wang and Chang, *Some Hardy and Rellich
type inequalities for affine connections* (`arXiv:2402.01101v1`), derived from the two-weight
$L^2$ affine Hardy inequality `thm4_drop_remainder`:
* `cor01`: power-weighted affine Hardy inequality; omits the unused
  hypothesis $C > 1$ while retaining $C + \alpha - 1 > 0$.
* `cor02`: quadratic power-weighted affine Hardy inequality; omits the
  unused hypothesis $C > 1$ while retaining $C + \alpha - 1 > 0$.
* `cor03`: Ghoussoub–Moradifam weighted affine Hardy inequality for
  $c, d > 0$, $\alpha\beta > 0$, and $C - 2m - 1 \geq 0$; omits the unused hypothesis $C > 1$.
* `cor04`: polynomial-weighted affine Hardy inequality for $\alpha > 1$;
  omits the unused hypotheses $C > 1$ and $C + \alpha - 1 > 0$.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section WeightedHardyHelpers

private lemma mul_exp_two_sub_mul_exp {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam mu c : ℝ) (u f g : M → ℝ) (x : M) :
    (c * f x * Real.exp (2 * (lam - mu) * u x)) * g x *
        Real.exp ((affineTau E lam mu + mu - lam) * u x) =
      c * (f x * g x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
  calc (c * f x * Real.exp (2 * (lam - mu) * u x)) * g x *
        Real.exp ((affineTau E lam mu + mu - lam) * u x)
      = c * (f x * g x * (Real.exp (2 * (lam - mu) * u x) *
          Real.exp ((affineTau E lam mu + mu - lam) * u x))) := by ring
    _ = _ := by rw [exp_two_sub_mul_exp_add_sub]

private lemma contMDiffOn_one_add_sq_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (s : ℝ) {Ω : Set M} {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) :
    ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ (1 + ρ x ^ 2) ^ s) Ω :=
  contMDiffOn_rpow_of_ne s (contMDiffOn_const.add (hρ.pow 2)) fun x _ ↦ by positivity

private lemma affineGrad_one_add_sq_rpow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (lam mu s : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) {x : M} (hx : x ∈ Ω) :
    affineGrad I lam mu u (fun y ↦ (1 + ρ y ^ 2) ^ s) x =
      (2 * s * ρ x * (1 + ρ x ^ 2) ^ (s - 1)) • affineGrad I lam mu u ρ x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have h1ρ : 0 < 1 + ρ x ^ 2 := by positivity
  have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ s)
      (s * (1 + ρ x ^ 2) ^ (s - 1) * (2 * ρ x)) (ρ x) := by
    have hp2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * ρ x) (ρ x) := by
      simpa using (hasDerivAt_pow 2 (ρ x)).const_add (1 : ℝ)
    convert hp2.rpow_const (Or.inl h1ρ.ne') using 1
    ring
  have hmg := TauCeti.Manifold.mgradient_comp_hasDerivAt (f := ρ) hd hρd
  rw [affineGrad_def, affineGrad_def,
    show (fun y ↦ (1 + ρ y ^ 2) ^ s) = (fun t : ℝ ↦ (1 + t ^ 2) ^ s) ∘ ρ from rfl,
    hmg, smul_comm]
  congr 1
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma neg_integral_rpow_inner_mgradient_affineGrad_rho_ge
    (lam mu C β : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ η : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hη : ContMDiff I 𝓘(ℝ) 1 η) (hηc : HasCompactSupport η) (hsupp : tsupport η ⊆ Ω)
    (hη0 : ∀ x, 0 ≤ η x) :
    (C + β) * ∫ x, ρ x ^ (β - 1) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, ρ x ^ β * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C β hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    hη hηc hsupp hη0
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simpa [one_mul, hga] using hweak

private lemma thm4_drop_remainder_const
    (lam mu c : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a f w φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hf : ContinuousOn f Ω) (hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω) (hwpos : ∀ x ∈ Ω, 0 < w x)
    (hw_ineq : ∀ {η : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∀ x, 0 ≤ η x) →
      c * ∫ x, f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M ≤
        ∫ x, a x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u w x) *
          Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    c * ∫ x, f x * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let b : M → ℝ := fun x ↦ c * f x * Real.exp (2 * (lam - mu) * u x)
  have hb : ContinuousOn b Ω :=
    (continuousOn_const.mul hf).mul
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
  have hweak : IsWeakNegAffineDivWeightedGradGe I lam mu u a w
      (fun x ↦ b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x)) Ω := by
    rw [isWeakNegAffineDivWeightedGradGe_def]
    intro η hη hηc hsupp hη0
    have hlhs : (fun x ↦ η x * (b x * w x * Real.exp ((affineTau E lam mu + mu - lam) * u x))) =
        fun x ↦ c * (f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
      funext x
      dsimp [b]
      rw [show η x * (c * f x * Real.exp (2 * (lam - mu) * u x) * w x *
            Real.exp ((affineTau E lam mu + mu - lam) * u x)) =
          (c * f x * Real.exp (2 * (lam - mu) * u x)) * (w x * η x) *
            Real.exp ((affineTau E lam mu + mu - lam) * u x) by ring,
        mul_exp_two_sub_mul_exp lam mu c u f (fun y ↦ w y * η y) x]
      simp only [mul_assoc]
    rw [hlhs, MeasureTheory.integral_const_mul]
    exact hw_ineq hη hηc hsupp hη0
  have hres := thm4_drop_remainder lam mu hΩ hu ha ha0 hb hw hwpos hweak hφ hφc hφsupp
  have hbeq : (fun x ↦ b x * φ x ^ 2 * Real.exp ((affineTau E lam mu + mu - lam) * u x)) =
      fun x ↦ c * (f x * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    funext x
    exact mul_exp_two_sub_mul_exp lam mu c u f (fun y ↦ φ y ^ 2) x
  rwa [hbeq, MeasureTheory.integral_const_mul] at hres

end WeightedHardyHelpers

/-! ### Weighted Affine Hardy Corollaries (`cor01`–`cor04`) -/

section Corollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Power-weighted $L^2$ affine Hardy inequality** (`cor01`): for
$\alpha \in \mathbb{R}$ with $C + \alpha - 1 > 0$ (generalizing the source statement by omitting
the unused hypothesis $C > 1$),
$$\int_M \rho^\alpha |\nabla^D\phi|^2 V^{\tau+\lambda-\mu}\,dv_g \geq
\left(\frac{C+\alpha-1}{2}\right)^2 \int_M \rho^{\alpha-2}\phi^2 V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem cor01 (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hCα : 0 < C + α - 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α - 1) / 2) ^ 2 * ∫ x, ρ x ^ (α - 2) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let γ : ℝ := -((C + α - 1) / 2)
  let a : M → ℝ := fun x ↦ ρ x ^ α
  let w : M → ℝ := fun x ↦ ρ x ^ γ
  let f : M → ℝ := fun x ↦ ρ x ^ (α - 2)
  have ha : ContinuousOn a Ω :=
    (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
  have hf : ContinuousOn f Ω :=
    (contMDiffOn_rpow_of_ne (α - 2) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
  have hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω := contMDiffOn_rpow_of_ne γ hρ fun x hx ↦ (hρpos x hx).ne'
  refine thm4_drop_remainder_const lam mu (((C + α - 1) / 2) ^ 2) hΩ hu ha
    (fun x hx ↦ Real.rpow_nonneg (hρpos x hx).le _) hf hw
    (fun x hx ↦ Real.rpow_pos_of_pos (hρpos x hx) _) ?_ hφ hφc hφsupp
  intro η hη hηc hsupp hη0
  have hweak := neg_integral_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (α + γ - 1)
    hΩ hu hρ hρpos hgrad1 hΔ hη hηc hsupp hη0
  have hmul := mul_le_mul_of_nonneg_left hweak (by dsimp [γ]; linarith [hCα] : 0 ≤ -γ)
  have hrhs_eq : (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
      (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x)) =
      fun x ↦ (-γ) * -(ρ x ^ (α + γ - 1) *
        inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x)) := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
      rw [affineGrad_rpow_of_pos lam mu γ hρd hρx, real_inner_smul_right]
      have hadd : ρ x ^ α * ρ x ^ (γ - 1) = ρ x ^ (α + γ - 1) := by
        rw [← Real.rpow_add hρx]; congr 1; ring
      calc a x * (γ * ρ x ^ (γ - 1) * inner ℝ (TauCeti.Manifold.mgradient I η x)
            (affineGrad I lam mu u ρ x)) * Real.exp (affineTau E lam mu * u x)
          = (-γ) * -((ρ x ^ α * ρ x ^ (γ - 1)) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
              Real.exp (affineTau E lam mu * u x)) := by dsimp [a]; ring
        _ = _ := by rw [hadd]
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      simp [mgradient_eq_zero_of_notMem_tsupport hxη]
  have hlhs_eq : (fun x ↦ f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
      fun x ↦ ρ x ^ (α + γ - 1 - 1) * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · have hrpow : ρ x ^ (α - 2) * ρ x ^ γ = ρ x ^ (α + γ - 1 - 1) := by
        rw [← Real.rpow_add (hρpos x hx)]; congr 1; ring
      dsimp [f, w]
      rw [hrpow]
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [h0]
  have hconst : ((C + α - 1) / 2) ^ 2 = -γ * (C + (α + γ - 1)) := by dsimp [γ]; ring
  rw [hrhs_eq, MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, hlhs_eq, hconst,
    mul_assoc]
  exact hmul

/-- **Weighted quadratic affine Hardy inequality** (`cor02`): for
$\alpha \in \mathbb{R}$ with $C + \alpha - 1 > 0$ (generalizing the source statement by omitting
the unused hypothesis $C > 1$),
$$\int_M \rho^\alpha |\nabla^D\phi|^2 V^{\tau+\lambda-\mu}\,dv_g \geq
(C+\alpha-1)(C+\alpha+1) \int_M \rho^\alpha \frac{|\phi|^2}{(1+\rho^2)^2}
V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem cor02 (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hCα : 0 < C + α - 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    (C + α - 1) * (C + α + 1) * ∫ x, ρ x ^ α * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let γ : ℝ := -((C + α - 1) / 2)
  let a : M → ℝ := fun x ↦ ρ x ^ α
  let w : M → ℝ := fun x ↦ (1 + ρ x ^ 2) ^ γ
  let f : M → ℝ := fun x ↦ ρ x ^ α * (1 + ρ x ^ 2) ^ (-2 : ℝ)
  have ha : ContinuousOn a Ω :=
    (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
  have hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω := contMDiffOn_one_add_sq_rpow γ hρ
  have ha0 : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ (1 + ρ x ^ 2) ^ (γ - 1)) Ω :=
    contMDiffOn_one_add_sq_rpow (γ - 1) hρ
  have hf : ContinuousOn f Ω := ha.mul (contMDiffOn_one_add_sq_rpow (-2) hρ).continuousOn
  have hres := thm4_drop_remainder_const lam mu ((C + α - 1) * (C + α + 1)) hΩ hu ha
    (fun x hx ↦ Real.rpow_nonneg (hρpos x hx).le _) hf hw
    (fun x _ ↦ Real.rpow_pos_of_pos (by positivity) _) ?_ hφ hφc hφsupp
  · have hfeq : (fun x ↦ f x * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ ρ x ^ α * (|φ x| ^ 2 / (1 + ρ x ^ 2) ^ 2) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      funext x
      have hdiv : (1 + ρ x ^ 2) ^ (-2 : ℝ) = ((1 + ρ x ^ 2) ^ 2)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
      dsimp [f]
      rw [hdiv, sq_abs, div_eq_mul_inv]
      ring
    rwa [hfeq] at hres
  · intro η hη hηc hsupp hη0
    have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (α + 1)
      hΩ hu ha0 (fun x _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le) hρ hρpos hgrad1 hΔ
      hη hηc hsupp hη0
    have hmul := mul_le_mul_of_nonneg_left hweak (by dsimp [γ]; linarith [hCα] : 0 ≤ -(2 * γ))
    have hrhs_eq : (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
        (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x)) =
        fun x ↦ -(2 * γ) * -((1 + ρ x ^ 2) ^ (γ - 1) * ρ x ^ (α + 1) *
          inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x)) := by
      funext x
      by_cases hx : x ∈ Ω
      · have hadd : ρ x ^ α * ρ x = ρ x ^ (α + 1) := (Real.rpow_add_one (hρpos x hx).ne' α).symm
        rw [affineGrad_one_add_sq_rpow lam mu γ hΩ hρ hx, real_inner_smul_right]
        calc a x * (2 * γ * ρ x * (1 + ρ x ^ 2) ^ (γ - 1) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x)) *
              Real.exp (affineTau E lam mu * u x)
            = -(2 * γ) * -((1 + ρ x ^ 2) ^ (γ - 1) * (ρ x ^ α * ρ x) *
                inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
                Real.exp (affineTau E lam mu * u x)) := by dsimp [a]; ring
          _ = _ := by rw [hadd]
      · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
        simp [mgradient_eq_zero_of_notMem_tsupport hxη]
    have hlhs_eq : (fun x ↦ -(2 * γ) * ((C + (α + 1)) * ((1 + ρ x ^ 2) ^ (γ - 1) *
        ρ x ^ (α + 1 - 1) * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) +
        ρ x ^ (α + 1) * η x * inner ℝ (affineGrad I lam mu u
          (fun y ↦ (1 + ρ y ^ 2) ^ (γ - 1)) x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x))) =
        fun x ↦ (C + α - 1) * (C + α + 1) *
          (f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
      funext x
      by_cases hx : x ∈ Ω
      · have hρx := hρpos x hx
        have h1ρ : (0 : ℝ) < 1 + ρ x ^ 2 := by positivity
        have hρ2 : ρ x ^ (α + 1) * ρ x = ρ x ^ α * ρ x ^ 2 := by
          rw [← Real.rpow_add_one hρx.ne', ← Real.rpow_two (ρ x), ← Real.rpow_add hρx]
          congr 1; ring
        have h1m1 : (1 + ρ x ^ 2) ^ (γ - 1) = (1 + ρ x ^ 2) * (1 + ρ x ^ 2) ^ (γ - 2) := by
          rw [mul_comm, ← Real.rpow_add_one h1ρ.ne']; congr 1; ring
        have h1g : (1 + ρ x ^ 2) ^ (-2 : ℝ) * (1 + ρ x ^ 2) ^ γ =
            (1 + ρ x ^ 2) ^ (γ - 2) := by
          rw [← Real.rpow_add h1ρ]; congr 1; ring
        have hconst : -(2 * γ) = C + α - 1 := by dsimp [γ]; ring
        have hconst2 : 2 * (γ - 1) = -(C + α + 1) := by dsimp [γ]; ring
        rw [affineGrad_one_add_sq_rpow lam mu (γ - 1) hΩ hρ hx, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hgrad1 x hx, one_pow, mul_one,
          show γ - 1 - 1 = γ - 2 by ring]
        have halg : (C + (α + 1)) * ((1 + ρ x ^ 2) ^ (γ - 1) * ρ x ^ (α + 1 - 1)) +
              (ρ x ^ (α + 1) * (2 * (γ - 1) * ρ x * (1 + ρ x ^ 2) ^ (γ - 2))) =
            (C + α + 1) * ρ x ^ α * (1 + ρ x ^ 2) ^ (γ - 2) := by
          have hsub : ρ x ^ (α + 1 - 1) = ρ x ^ α := by ring_nf
          rw [hsub, h1m1,
            show ρ x ^ (α + 1) * (2 * (γ - 1) * ρ x * (1 + ρ x ^ 2) ^ (γ - 2)) =
              (2 * (γ - 1)) * (ρ x ^ (α + 1) * ρ x) * (1 + ρ x ^ 2) ^ (γ - 2) by ring,
            hρ2, hconst2]
          ring
        dsimp [f, w]
        calc -(2 * γ) * ((C + (α + 1)) * ((1 + ρ x ^ 2) ^ (γ - 1) * ρ x ^ (α + 1 - 1) * η x *
                Real.exp ((affineTau E lam mu + lam - mu) * u x)) +
              ρ x ^ (α + 1) * η x * (2 * (γ - 1) * ρ x * (1 + ρ x ^ 2) ^ (γ - 2)) *
                Real.exp ((affineTau E lam mu + lam - mu) * u x))
            = -(2 * γ) * ((C + (α + 1)) * ((1 + ρ x ^ 2) ^ (γ - 1) * ρ x ^ (α + 1 - 1)) +
                (ρ x ^ (α + 1) * (2 * (γ - 1) * ρ x * (1 + ρ x ^ 2) ^ (γ - 2)))) * η x *
                Real.exp ((affineTau E lam mu + lam - mu) * u x) := by ring
          _ = (C + α - 1) * ((C + α + 1) * ρ x ^ α * (1 + ρ x ^ 2) ^ (γ - 2)) * η x *
                Real.exp ((affineTau E lam mu + lam - mu) * u x) := by rw [halg, hconst]
          _ = _ := by rw [← h1g]; ring
      · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
        simp [h0]
    rw [hrhs_eq, MeasureTheory.integral_const_mul, MeasureTheory.integral_neg]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add] at hmul
    · rw [← MeasureTheory.integral_const_mul, hlhs_eq, MeasureTheory.integral_const_mul] at hmul
      exact hmul
    · refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
      · have hρa1 : ContinuousOn (fun x ↦ ρ x ^ (α + 1 - 1)) Ω :=
          (contMDiffOn_rpow_of_ne (α + 1 - 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
        have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
          (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
        exact continuousOn_const.mul
          (((ha0.continuousOn.mul hρa1).mul hη.continuous.continuousOn).mul hexp)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · refine integrable_of_continuousOn_of_eq_zero_outside hηc hΩ hsupp ?_ fun x hx ↦ ?_
      · have hρa1 : ContinuousOn (fun x ↦ ρ x ^ (α + 1)) Ω :=
          (contMDiffOn_rpow_of_ne (α + 1) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
        have h1 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn ha0
        have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
        have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
          (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
        exact ((hρa1.mul hη.continuous.continuousOn).mul (h1.inner_bundle h2)).mul hexp
      · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Ghoussoub–Moradifam weighted affine Hardy inequality** (`cor03`):
for $c, d > 0$, $\alpha\beta > 0$, and $C - 2m - 1 \geq 0$ (generalizing the source statement by
omitting the unused hypothesis $C > 1$),
$$\int_M \frac{(c + d\rho^\alpha)^\beta}{\rho^{2m}}|\nabla^D\phi|^2 V^{\tau+\lambda-\mu}\,dv_g
\geq \left(\frac{C-2m-1}{2}\right)^2
\int_M \frac{(c + d\rho^\alpha)^\beta}{\rho^{2m+2}}\phi^2 V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem cor03 (lam mu α β m c d C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hc : 0 < c) (hd : 0 < d) (hαβ : 0 < α * β) (hCm : 0 ≤ C - 2 * m - 1)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C - 2 * m - 1) / 2) ^ 2 *
        ∫ x, (c + d * ρ x ^ α) ^ β / ρ x ^ (2 * m + 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, (c + d * ρ x ^ α) ^ β / ρ x ^ (2 * m) * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let γ : ℝ := -((C - 2 * m - 1) / 2)
  let a0 : M → ℝ := fun x ↦ (c + d * ρ x ^ α) ^ β
  let a : M → ℝ := fun x ↦ a0 x / ρ x ^ (2 * m)
  let w : M → ℝ := fun x ↦ ρ x ^ γ
  let f : M → ℝ := fun x ↦ a0 x / ρ x ^ (2 * m + 2)
  have hcd_pos : ∀ x ∈ Ω, 0 < c + d * ρ x ^ α := fun x hx ↦
    add_pos hc (mul_pos hd (Real.rpow_pos_of_pos (hρpos x hx) α))
  have ha0C : ContMDiffOn I 𝓘(ℝ) 1 a0 Ω :=
    contMDiffOn_rpow_of_ne β (contMDiffOn_const.add (contMDiffOn_const.mul
      (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne')))
      fun x hx ↦ (hcd_pos x hx).ne'
  have ha : ContinuousOn a Ω := ha0C.continuousOn.div
    ((contMDiffOn_rpow_of_ne (2 * m) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn)
    fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) (2 * m)).ne'
  have hf : ContinuousOn f Ω := ha0C.continuousOn.div
    ((contMDiffOn_rpow_of_ne (2 * m + 2) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn)
    fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) _).ne'
  have hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω := contMDiffOn_rpow_of_ne γ hρ fun x hx ↦ (hρpos x hx).ne'
  refine thm4_drop_remainder_const lam mu (((C - 2 * m - 1) / 2) ^ 2) hΩ hu ha
    (fun x hx ↦ div_nonneg (Real.rpow_pos_of_pos (hcd_pos x hx) _).le
      (Real.rpow_pos_of_pos (hρpos x hx) _).le)
    hf hw (fun x hx ↦ Real.rpow_pos_of_pos (hρpos x hx) _) ?_ hφ hφc hφsupp
  intro η hη hηc hsupp hη0
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C
    (γ - 2 * m - 1) hΩ hu ha0C (fun x hx ↦ (Real.rpow_pos_of_pos (hcd_pos x hx) β).le)
    hρ hρpos hgrad1 hΔ hη hηc hsupp hη0
  have ha0_inner {x : M} (hx : x ∈ Ω) :
      0 ≤ inner ℝ (affineGrad I lam mu u a0 x) (affineGrad I lam mu u ρ x) := by
    have hρx := hρpos x hx
    have hρd := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
    have hd_a0 : HasDerivAt (fun t : ℝ ↦ (c + d * t ^ α) ^ β)
        (β * (c + d * ρ x ^ α) ^ (β - 1) * (d * (α * ρ x ^ (α - 1)))) (ρ x) := by
      have hinner : HasDerivAt (fun t : ℝ ↦ c + d * t ^ α) (d * (α * ρ x ^ (α - 1))) (ρ x) :=
        ((Real.hasDerivAt_rpow_const (Or.inl hρx.ne')).const_mul d).const_add c
      convert hinner.rpow_const (Or.inl (hcd_pos x hx).ne') using 1
      ring
    have hmg := TauCeti.Manifold.mgradient_comp_hasDerivAt (f := ρ) hd_a0 hρd
    have hgrad : affineGrad I lam mu u a0 x =
        (β * (c + d * ρ x ^ α) ^ (β - 1) * (d * (α * ρ x ^ (α - 1)))) •
          affineGrad I lam mu u ρ x := by
      rw [affineGrad_def, affineGrad_def,
        show a0 = (fun t : ℝ ↦ (c + d * t ^ α) ^ β) ∘ ρ from rfl, hmg, smul_comm]
    rw [hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq, hgrad1 x hx, one_pow, mul_one,
      show β * (c + d * ρ x ^ α) ^ (β - 1) * (d * (α * ρ x ^ (α - 1))) =
        (α * β) * (d * (c + d * ρ x ^ α) ^ (β - 1) * ρ x ^ (α - 1)) by ring]
    exact mul_nonneg hαβ.le (mul_nonneg (mul_nonneg hd.le
      (Real.rpow_pos_of_pos (hcd_pos x hx) _).le) (Real.rpow_pos_of_pos hρx _).le)
  have hint_rem : 0 ≤ ∫ x, ρ x ^ (γ - 2 * m - 1) * η x *
      inner ℝ (affineGrad I lam mu u a0 x) (affineGrad I lam mu u ρ x) *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hρpos x hx) _).le
        (hη0 x)) (ha0_inner hx)) (Real.exp_pos _).le
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [h0]
  have hweak' : (C + (γ - 2 * m - 1)) * ∫ x, a0 x * ρ x ^ (γ - 2 * m - 1 - 1) * η x *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      -∫ x, a0 x * ρ x ^ (γ - 2 * m - 1) * inner ℝ (TauCeti.Manifold.mgradient I η x)
        (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
        ∂TauCeti.riemannianVolume I M := by linarith
  have hmul := mul_le_mul_of_nonneg_left hweak' (by dsimp [γ]; linarith [hCm] : 0 ≤ -γ)
  have hrhs_eq : (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
      (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x)) =
      fun x ↦ (-γ) * -(a0 x * ρ x ^ (γ - 2 * m - 1) *
        inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
        Real.exp (affineTau E lam mu * u x)) := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hρd := mdifferentiableAt_of_contMDiffOn hΩ hρ le_rfl hx
      have hdiv : (ρ x ^ (2 * m))⁻¹ * ρ x ^ (γ - 1) = ρ x ^ (γ - 2 * m - 1) := by
        rw [← Real.rpow_neg hρx.le, ← Real.rpow_add hρx]; congr 1; ring
      rw [affineGrad_rpow_of_pos lam mu γ hρd hρx, real_inner_smul_right]
      dsimp [a]
      rw [div_eq_mul_inv]
      calc a0 x * (ρ x ^ (2 * m))⁻¹ * (γ * ρ x ^ (γ - 1) *
            inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x)) *
            Real.exp (affineTau E lam mu * u x)
          = (-γ) * -(a0 x * ((ρ x ^ (2 * m))⁻¹ * ρ x ^ (γ - 1)) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
              Real.exp (affineTau E lam mu * u x)) := by ring
        _ = _ := by rw [hdiv]
    · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
      simp [mgradient_eq_zero_of_notMem_tsupport hxη]
  have hlhs_eq : (fun x ↦ f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
      fun x ↦ a0 x * ρ x ^ (γ - 2 * m - 1 - 1) * η x *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hdiv : (ρ x ^ (2 * m + 2))⁻¹ * ρ x ^ γ = ρ x ^ (γ - 2 * m - 1 - 1) := by
        rw [← Real.rpow_neg hρx.le, ← Real.rpow_add hρx]; congr 1; ring
      dsimp [f, w]
      rw [div_eq_mul_inv, mul_assoc (a0 x), hdiv]
    · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
      simp [h0]
  have hconst : ((C - 2 * m - 1) / 2) ^ 2 = -γ * (C + (γ - 2 * m - 1)) := by dsimp [γ]; ring
  rw [hrhs_eq, MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, hlhs_eq, hconst,
    mul_assoc]
  exact hmul

/-- **Polynomial-weighted affine Hardy inequality** (`cor04`): for
$\alpha > 1$ (generalizing the source statement by omitting the unused hypotheses $C > 1$ and
$C + \alpha - 1 > 0$),
$$\int_M \frac{|\nabla^D\phi|^2}{(1+\rho^2)^{-\alpha}} V^{\tau+\lambda-\mu}\,dv_g \geq
2(\alpha-1)(C+1) \int_M \frac{|\phi|^2}{(1+\rho^2)^{1-\alpha}} V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem cor04 (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hα : 1 < α)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    2 * (α - 1) * (C + 1) *
        ∫ x, |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - α) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, ‖affineGrad I lam mu u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-α) *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let a : M → ℝ := fun x ↦ (1 + ρ x ^ 2) ^ α
  let w : M → ℝ := fun x ↦ (1 + ρ x ^ 2) ^ (1 - α)
  let f : M → ℝ := fun x ↦ (1 + ρ x ^ 2) ^ (α - 1)
  have ha : ContinuousOn a Ω := (contMDiffOn_one_add_sq_rpow α hρ).continuousOn
  have hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω := contMDiffOn_one_add_sq_rpow (1 - α) hρ
  have hf : ContinuousOn f Ω := (contMDiffOn_one_add_sq_rpow (α - 1) hρ).continuousOn
  have hres := thm4_drop_remainder_const lam mu (2 * (α - 1) * (C + 1)) hΩ hu ha
    (fun x _ ↦ Real.rpow_nonneg (by positivity) _) hf hw
    (fun x _ ↦ Real.rpow_pos_of_pos (by positivity) _) ?_ hφ hφc hφsupp
  · have haeq : (fun x ↦ a x * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ ‖affineGrad I lam mu u φ x‖ ^ 2 / (1 + ρ x ^ 2) ^ (-α) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      funext x
      have hdiv : ((1 + ρ x ^ 2) ^ (-α))⁻¹ = a x := by
        dsimp [a]; rw [Real.rpow_neg (by positivity), inv_inv]
      rw [div_eq_mul_inv, hdiv, mul_comm (a x)]
    have hfeq : (fun x ↦ f x * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ |φ x| ^ 2 / (1 + ρ x ^ 2) ^ (1 - α) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      funext x
      have hdiv : (1 + ρ x ^ 2) ^ (α - 1) = ((1 + ρ x ^ 2) ^ (1 - α))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]; congr 1; ring
      dsimp [f]
      rw [hdiv, sq_abs, div_eq_mul_inv, mul_comm (φ x ^ 2)]
    rwa [haeq, hfeq] at hres
  · intro η hη hηc hsupp hη0
    have hweak := neg_integral_rpow_inner_mgradient_affineGrad_rho_ge lam mu C 1
      hΩ hu hρ hρpos hgrad1 hΔ hη hηc hsupp hη0
    simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul] at hweak
    have hmul := mul_le_mul_of_nonneg_left hweak (by linarith [hα] : 0 ≤ 2 * (α - 1))
    have hrhs_eq : (fun x ↦ a x * inner ℝ (TauCeti.Manifold.mgradient I η x)
        (affineGrad I lam mu u w x) * Real.exp (affineTau E lam mu * u x)) =
        fun x ↦ 2 * (α - 1) * -(ρ x * inner ℝ (TauCeti.Manifold.mgradient I η x)
          (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)) := by
      funext x
      by_cases hx : x ∈ Ω
      · have hcancel : (1 + ρ x ^ 2) ^ α * (1 + ρ x ^ 2) ^ (-α) = 1 := by
          rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        rw [affineGrad_one_add_sq_rpow lam mu (1 - α) hΩ hρ hx, show 1 - α - 1 = -α by ring,
          real_inner_smul_right]
        dsimp [a]
        calc (1 + ρ x ^ 2) ^ α * (2 * (1 - α) * ρ x * (1 + ρ x ^ 2) ^ (-α) *
              inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x)) *
              Real.exp (affineTau E lam mu * u x)
            = 2 * (1 - α) * ((1 + ρ x ^ 2) ^ α * (1 + ρ x ^ 2) ^ (-α)) * (ρ x *
                inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
                Real.exp (affineTau E lam mu * u x)) := by ring
          _ = _ := by rw [hcancel]; ring
      · have hxη : x ∉ tsupport η := fun h ↦ hx (hsupp h)
        simp [mgradient_eq_zero_of_notMem_tsupport hxη]
    have hlhs_eq : (fun x ↦ f x * w x * η x * Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ η x * Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      funext x
      have hcancel : (1 + ρ x ^ 2) ^ (α - 1) * (1 + ρ x ^ 2) ^ (1 - α) = 1 := by
        rw [← Real.rpow_add (by positivity), show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
      dsimp [f, w]
      rw [hcancel, one_mul]
    rw [hrhs_eq, MeasureTheory.integral_const_mul, MeasureTheory.integral_neg, hlhs_eq]
    linarith

end Corollaries

end Papers.arxiv_2402_01101

end
