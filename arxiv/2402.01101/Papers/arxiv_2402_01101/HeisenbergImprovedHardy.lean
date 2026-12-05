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
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Affine Heisenberg-Pauli-Weyl and Improved Hardy Inequalities (`arXiv:2402.01101v1`, Section 5)

Formalizes Theorems 5.3 and 5.4 from Section 5 of Wang and
Chang, *Some Hardy and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`):
* `thm10_one`: first-order affine Heisenberg-Pauli-Weyl uncertainty inequality, proved for all
  `0 < C + 1` (generalizing `C > 0`).
* `thm10_two`: second-order affine Heisenberg-Pauli-Weyl uncertainty inequality, proved for all
  `0 < C + 1` (generalizing `C > 1`) directly from
  `thm10_one`, affine integration by parts, and Cauchy-Schwarz.
* `thm11` and `thm11_drop_remainder`: weighted affine $L^2$-Hardy inequality with remainder
  terms, proved for all `0 < C + α - 1` (generalizing `C > 1`).

## Formalization Notes

- In the source proof of `thm10(2)` (`\label{07Sec2thm10}`, `main.tex:1364-1368`), the second-order
  Rellich inequality `thm7(ii)` at $\alpha = 0$ is invoked under $C > 1$, whereas `thm7(ii)`
  requires $C > 7$ at $\alpha = 0$. The statement `thm10_two` nevertheless holds for all
  $0 < C + 1$ by combining `thm10_one` with Green's first identity and Cauchy-Schwarz.
-/

public section

open Bundle FiberBundle Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

section SharedHelpers

private lemma exp_half_sq (c u : ℝ) :
    Real.exp ((c / 2) * u) ^ 2 = Real.exp (c * u) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma exp_half_mul_exp_half (c u : ℝ) :
    Real.exp ((c / 2) * u) * Real.exp ((c / 2) * u) = Real.exp (c * u) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma continuous_hasCompactSupport_mul_abs_mul_exp {M : Type*} [TopologicalSpace M]
    {Ω : Set M} (hΩ : IsOpen Ω) {k u φ : M → ℝ} (c : ℝ)
    (hk : ContinuousOn k Ω) (hu : Continuous u) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    Continuous (fun x ↦ k x * |φ x| * Real.exp (c * u x)) ∧
      HasCompactSupport (fun x ↦ k x * |φ x| * Real.exp (c * u x)) := by
  have hpre : ContinuousOn (fun x ↦ k x * Real.exp (c * u x)) Ω :=
    hk.mul (Real.continuous_exp.comp (continuous_const.mul hu)).continuousOn
  have heq : (fun x ↦ k x * |φ x| * Real.exp (c * u x)) =
      fun x ↦ (k x * Real.exp (c * u x)) * |φ x| := by funext x; ring
  have habs_supp : tsupport (fun x ↦ |φ x|) ⊆ Ω :=
    (closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ by simp [h0] at hx)
      (isClosed_tsupport φ)).trans hφsupp
  rw [heq]
  exact ⟨continuous_mul_of_tsupport_subset hΩ hpre hφ.abs habs_supp, hφc.abs.mul_left⟩

private lemma l2_cauchy_schwarz_sq {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {f g : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hf_mem : MemLp f (ENNReal.ofReal 2) μ := hf_cont.memLp_of_hasCompactSupport hf_cs
  have hg_mem : MemLp g (ENNReal.ofReal 2) μ := hg_cont.memLp_of_hasCompactSupport hg_cs
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hf_mem hg_mem
  simp only [Real.rpow_two] at hhold
  have hI : 0 ≤ ∫ x, f x * g x ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x)
  have hF : 0 ≤ ∫ x, f x ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hG : 0 ≤ ∫ x, g x ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  calc (∫ x, f x * g x ∂μ) ^ 2
      ≤ ((∫ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI hhold 2
    _ = ((∫ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 * ((∫ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by
        rw [mul_pow]
    _ = (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
        rw [← Real.rpow_natCast ((∫ x, f x ^ 2 ∂μ) ^ _), ← Real.rpow_mul hF,
          ← Real.rpow_natCast ((∫ x, g x ^ 2 ∂μ) ^ _), ← Real.rpow_mul hG]
        norm_num

private lemma inner_mgradient_affineGrad_self_mul_exp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) (u f : M → ℝ) (x : M) :
    inner ℝ (TauCeti.Manifold.mgradient I f x) (affineGrad I lam mu u f x) *
        Real.exp (affineTau E lam mu * u x) =
      ‖affineGrad I lam mu u f x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hgrad_rel : TauCeti.Manifold.mgradient I f x =
      Real.exp ((lam - mu) * u x) • affineGrad I lam mu u f x := by
    rw [affineGrad_def, smul_smul, ← Real.exp_add,
      show (lam - mu) * u x + (mu - lam) * u x = 0 by ring, Real.exp_zero, one_smul]
  have hexp : Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x) =
      Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hgrad_rel, real_inner_smul_left, real_inner_self_eq_norm_sq]
  calc Real.exp ((lam - mu) * u x) * ‖affineGrad I lam mu u f x‖ ^ 2 *
          Real.exp (affineTau E lam mu * u x)
      = ‖affineGrad I lam mu u f x‖ ^ 2 *
          (Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x)) := by ring
    _ = _ := by rw [hexp]

end SharedHelpers

/-! ### 1. First-Order Affine Heisenberg-Pauli-Weyl Inequality (`thm10_one`) -/

section Thm10One

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **First-order affine Heisenberg-Pauli-Weyl uncertainty inequality** (`thm10(1)`): when
$\Delta^D \rho \geq \frac{C}{\rho}V^{\lambda-\mu}$,
$|\nabla^D \rho| = 1$ on $\Omega$, and $C + 1 > 0$,
$$\frac{(C+1)^2}{4}\left(\int_M \phi^2 V^{\tau+\lambda-\mu}\,dv_g\right)^2 \leq
\left(\int_M \rho^2 \phi^2 V^{\tau+\lambda-\mu}\,dv_g\right)
\left(\int_M |\nabla^D \phi|^2 V^{\tau+\lambda-\mu}\,dv_g\right).$$
(Generalizes the source condition $C > 0$ to $C + 1 > 0$.) -/
theorem thm10_one (lam mu C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hC : 0 < C + 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + 1) ^ 2 / 4) * (∫ x, φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M) ^ 2 ≤
      (∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ 2 *
            Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let μ := TauCeti.riemannianVolume I M
  let η : M → ℝ := fun x ↦ φ x ^ 2
  have hη : ContMDiff I 𝓘(ℝ) 1 η := hφ.pow 2
  have hηsupp : tsupport η ⊆ tsupport φ :=
    closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ by simp [η, h0] at hx)
      (isClosed_tsupport φ)
  have hηΩ : tsupport η ⊆ Ω := hηsupp.trans hφsupp
  have hηc : HasCompactSupport η := hφc.of_isClosed_subset (isClosed_tsupport η) hηsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C 1 hΩ hu
    (contMDiffOn_const (c := (1 : ℝ))) (fun _ _ ↦ zero_le_one) hρ hρpos hgrad1 hΔ
    hη hηc hηΩ (fun x ↦ sq_nonneg _)
  have hga : ∀ x, affineGrad I lam mu u (fun _ : M ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    simp [affineGrad_def, TauCeti.Manifold.mgradient_const]
  simp only [one_mul, sub_self, Real.rpow_zero, Real.rpow_one, hga, inner_zero_left, mul_zero,
    zero_mul, MeasureTheory.integral_zero, add_zero] at hweak
  have hrhs_pt (x : M) :
      ρ x * inner ℝ (TauCeti.Manifold.mgradient I η x) (affineGrad I lam mu u ρ x) *
          Real.exp (affineTau E lam mu * u x) =
        2 * (ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    have hcomp := TauCeti.Manifold.mgradient_comp_hasDerivAt (I := I) (f := φ)
      (hasDerivAt_pow 2 (φ x)) ((hφ x).mdifferentiableAt one_ne_zero)
    have hmη : TauCeti.Manifold.mgradient I η x =
        (2 * φ x) • TauCeti.Manifold.mgradient I φ x := by
      rw [show η = (fun t : ℝ ↦ t ^ 2) ∘ φ from rfl, hcomp]; simp
    have hgrad_rel : TauCeti.Manifold.mgradient I φ x =
        Real.exp ((lam - mu) * u x) • affineGrad I lam mu u φ x := by
      rw [affineGrad_def, smul_smul, ← Real.exp_add,
        show (lam - mu) * u x + (mu - lam) * u x = 0 by ring, Real.exp_zero, one_smul]
    have hexp : Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x) =
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmη, hgrad_rel, real_inner_smul_left, real_inner_smul_left]
    calc ρ x * ((2 * φ x) * (Real.exp ((lam - mu) * u x) *
            inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x))) *
          Real.exp (affineTau E lam mu * u x)
        = 2 * (ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
            (Real.exp ((lam - mu) * u x) * Real.exp (affineTau E lam mu * u x))) := by ring
      _ = _ := by rw [hexp]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hrhs_pt),
    MeasureTheory.integral_const_mul] at hweak
  let c : ℝ := affineTau E lam mu + lam - mu
  let f : M → ℝ := fun x ↦ ρ x * |φ x| * Real.exp ((c / 2) * u x)
  let g : M → ℝ := fun x ↦ ‖affineGrad I lam mu u φ x‖ * Real.exp ((c / 2) * u x)
  obtain ⟨hf_cont, hf_cs⟩ := continuous_hasCompactSupport_mul_abs_mul_exp hΩ (c / 2)
    hρ.continuousOn hu.continuous hφ.continuous hφc hφsupp
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (mul_nonneg (hρpos x hx).le (abs_nonneg _)) (Real.exp_pos _).le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [f, h0]
  have hg_cont : Continuous g :=
    (continuous_norm_affineGrad_of_tsupport_subset lam mu hΩ hu hφ hφsupp).mul
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous))
  have hg_cs : HasCompactSupport g := by
    have hnc : HasCompactSupport (fun x ↦ ‖affineGrad I lam mu u φ x‖) := by
      refine (hasCompactSupport_affineGrad I lam mu u hφc).of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun x hx ↦ subset_tsupport _ fun h0 ↦
          hx (by dsimp; rw [h0]; exact norm_zero)) (isClosed_tsupport _))
    exact hnc.mul_right
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hpt_le (x : M) :
      ‖ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
          Real.exp (c * u x)‖ ≤ f x * g x := by
    by_cases hx : x ∈ Ω
    · have hcs := abs_real_inner_le_norm (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x)
      rw [hgrad1 x hx, mul_one] at hcs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hρpos x hx),
        abs_of_pos (Real.exp_pos _)]
      have hfg : f x * g x = ρ x * |φ x| * ‖affineGrad I lam mu u φ x‖ * Real.exp (c * u x) := by
        dsimp [f, g]
        calc ρ x * |φ x| * Real.exp ((c / 2) * u x) *
              (‖affineGrad I lam mu u φ x‖ * Real.exp ((c / 2) * u x))
            = ρ x * |φ x| * ‖affineGrad I lam mu u φ x‖ *
                (Real.exp ((c / 2) * u x) * Real.exp ((c / 2) * u x)) := by ring
          _ = _ := by rw [exp_half_mul_exp_half]
      rw [hfg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcs (mul_nonneg (hρpos x hx).le (abs_nonneg _)))
        (Real.exp_pos _).le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [f, g, h0]
  have hint_inn : Integrable (fun x ↦ ρ x * φ x *
      inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) * Real.exp (c * u x)) μ := by
    have hpre : ContinuousOn (fun x ↦ ρ x *
        inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
        Real.exp (c * u x)) Ω := by
      have hgφ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hφ.contMDiffOn
      have hgρ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hρ
      exact (hρ.continuousOn.mul (hgφ.inner_bundle hgρ)).mul
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
    have heq : (fun x ↦ ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x)
          (affineGrad I lam mu u ρ x) * Real.exp (c * u x)) =
        fun x ↦ (ρ x * inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ρ x) *
          Real.exp (c * u x)) * φ x := by funext x; ring
    rw [heq]
    exact (continuous_mul_of_tsupport_subset hΩ hpre hφ.continuous
      hφsupp).integrable_of_hasCompactSupport hφc.mul_left
  have hint_fg : Integrable (fun x ↦ f x * g x) μ :=
    (hf_cont.mul hg_cont).integrable_of_hasCompactSupport hf_cs.mul_right
  have hnorm_bd : -∫ x, ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x)
        (affineGrad I lam mu u ρ x) * Real.exp (c * u x) ∂μ ≤ ∫ x, f x * g x ∂μ := by
    have h1 := neg_le_abs (∫ x, ρ x * φ x * inner ℝ (affineGrad I lam mu u φ x)
      (affineGrad I lam mu u ρ x) * Real.exp (c * u x) ∂μ)
    rw [← Real.norm_eq_abs] at h1
    exact h1.trans ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint_inn.norm hint_fg hpt_le))
  have hcomb : (C + 1) * ∫ x, η x * Real.exp (c * u x) ∂μ ≤ 2 * ∫ x, f x * g x ∂μ := by
    dsimp only [c] at hnorm_bd ⊢; linarith
  have hA0 : 0 ≤ ∫ x, η x * Real.exp (c * u x) ∂μ :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hsq := pow_le_pow_left₀ (mul_nonneg hC.le hA0) hcomb 2
  have hcs := l2_cauchy_schwarz_sq μ hf_cont hf_cs hf0 hg_cont hg_cs hg0
  have hf2 : (fun x ↦ f x ^ 2) = fun x ↦ ρ x ^ 2 * φ x ^ 2 * Real.exp (c * u x) := by
    funext x; dsimp [f]; rw [mul_pow, mul_pow, sq_abs, exp_half_sq]
  have hg2 : (fun x ↦ g x ^ 2) = fun x ↦
      ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp (c * u x) := by
    funext x; dsimp [g]; rw [mul_pow, exp_half_sq]
  rw [hf2, hg2] at hcs
  have h4 : (2 * ∫ x, f x * g x ∂μ) ^ 2 ≤
      4 * ((∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp (c * u x) ∂μ) *
        (∫ x, ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp (c * u x) ∂μ)) := by
    calc (2 * ∫ x, f x * g x ∂μ) ^ 2 = 4 * (∫ x, f x * g x ∂μ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (by norm_num)
  have hsq' := hsq.trans h4
  dsimp only [η, c] at hsq'
  linarith

end Thm10One

/-! ### 2. Second-Order Affine Heisenberg-Pauli-Weyl Inequality (`thm10_two`) -/

section Thm10Two

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Second-order affine Heisenberg-Pauli-Weyl uncertainty inequality** (`thm10(2)`): when
$\Delta^D \rho \geq \frac{C}{\rho}V^{\lambda-\mu}$,
$|\nabla^D \rho| = 1$ on $\Omega$, and $C + 1 > 0$,
$$\frac{(C+1)^4}{16}\left(\int_M \phi^2 V^{\tau+\lambda-\mu}\,dv_g\right)^2 \leq
\left(\int_M \rho^4 \phi^2 V^{\tau+\lambda-\mu}\,dv_g\right)
\left(\int_M (\Delta^D \phi)^2 V^{\tau+\mu-\lambda}\,dv_g\right).$$
(Generalizes the source condition $C > 1$ to $C + 1 > 0$ and avoids the source proof's invalid
`thm7(ii)` appeal at $\alpha = 0$.) -/
theorem thm10_two (lam mu C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u ρ φ : M → ℝ}
    (hC : 0 < C + 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + 1) ^ 4 / 16) * (∫ x, φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)
        ∂TauCeti.riemannianVolume I M) ^ 2 ≤
      (∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp ((affineTau E lam mu + lam - mu) * u x)
          ∂TauCeti.riemannianVolume I M) *
        (∫ x, affineLaplacian I lam mu u φ x ^ 2 *
            Real.exp ((affineTau E lam mu + mu - lam) * u x)
          ∂TauCeti.riemannianVolume I M) := by
  let μ := TauCeti.riemannianVolume I M
  let c1 : ℝ := affineTau E lam mu + lam - mu
  let c2 : ℝ := affineTau E lam mu + mu - lam
  let A : ℝ := ∫ x, φ x ^ 2 * Real.exp (c1 * u x) ∂μ
  let B : ℝ := ∫ x, ρ x ^ 2 * φ x ^ 2 * Real.exp (c1 * u x) ∂μ
  let D : ℝ := ∫ x, ρ x ^ 4 * φ x ^ 2 * Real.exp (c1 * u x) ∂μ
  let G : ℝ := ∫ x, ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp (c1 * u x) ∂μ
  let L : ℝ := ∫ x, affineLaplacian I lam mu u φ x ^ 2 * Real.exp (c2 * u x) ∂μ
  have hA0 : 0 ≤ A :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hD0 : 0 ≤ D := MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.exp_pos _).le
  have hG0 : 0 ≤ G :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hL0 : 0 ≤ L :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have h10 := thm10_one lam mu C hΩ hC hu hρ hρpos hgrad1 hΔ (hφ.of_le one_le_two) hφc hφsupp
  have h10_sq : ((C + 1) ^ 4 / 16) * A ^ 4 ≤ B ^ 2 * G ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
      (sq_nonneg A)) h10 2
    calc ((C + 1) ^ 4 / 16) * A ^ 4 = (((C + 1) ^ 2 / 4) * A ^ 2) ^ 2 := by ring
      _ ≤ (B * G) ^ 2 := hsq
      _ = B ^ 2 * G ^ 2 := by ring
  have hB2 : B ^ 2 ≤ D * A := by
    let f1 : M → ℝ := fun x ↦ ρ x ^ 2 * |φ x| * Real.exp ((c1 / 2) * u x)
    let g1 : M → ℝ := fun x ↦ |φ x| * Real.exp ((c1 / 2) * u x)
    obtain ⟨hf1_cont, hf1_cs⟩ := continuous_hasCompactSupport_mul_abs_mul_exp hΩ (c1 / 2)
      (k := fun x ↦ ρ x ^ 2) (hρ.continuousOn.pow 2) hu.continuous hφ.continuous hφc hφsupp
    have hf1_0 : ∀ x, 0 ≤ f1 x := fun x ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
    have hg1_cont : Continuous g1 :=
      hφ.continuous.abs.mul (Real.continuous_exp.comp (continuous_const.mul hu.continuous))
    have hg1_cs : HasCompactSupport g1 := hφc.abs.mul_right
    have hg1_0 : ∀ x, 0 ≤ g1 x := fun x ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hcs := l2_cauchy_schwarz_sq μ hf1_cont hf1_cs hf1_0 hg1_cont hg1_cs hg1_0
    have hfg1 : (fun x ↦ f1 x * g1 x) = fun x ↦ ρ x ^ 2 * φ x ^ 2 * Real.exp (c1 * u x) := by
      funext x; dsimp [f1, g1]
      calc ρ x ^ 2 * |φ x| * Real.exp ((c1 / 2) * u x) * (|φ x| * Real.exp ((c1 / 2) * u x))
          = ρ x ^ 2 * (|φ x| * |φ x|) *
              (Real.exp ((c1 / 2) * u x) * Real.exp ((c1 / 2) * u x)) := by ring
        _ = _ := by rw [← sq, sq_abs, exp_half_mul_exp_half]
    have hf1_2 : (fun x ↦ f1 x ^ 2) = fun x ↦ ρ x ^ 4 * φ x ^ 2 * Real.exp (c1 * u x) := by
      funext x; dsimp [f1]; rw [mul_pow, mul_pow, sq_abs, exp_half_sq]; ring
    have hg1_2 : (fun x ↦ g1 x ^ 2) = fun x ↦ φ x ^ 2 * Real.exp (c1 * u x) := by
      funext x; dsimp [g1]; rw [mul_pow, sq_abs, exp_half_sq]
    rwa [hfg1, hf1_2, hg1_2] at hcs
  have hG2 : G ^ 2 ≤ A * L := by
    have hibp := integral_exp_mul_mul_affineLaplacian_left lam mu hu (hφ.of_le one_le_two) hφc hφ
    have hpt_G (x : M) :
        inner ℝ (TauCeti.Manifold.mgradient I φ x) (affineGrad I lam mu u φ x) *
            Real.exp (affineTau E lam mu * u x) =
          ‖affineGrad I lam mu u φ x‖ ^ 2 * Real.exp (c1 * u x) :=
      inner_mgradient_affineGrad_self_mul_exp I lam mu u φ x
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt_G)] at hibp
    have hG_eq : G = -∫ x, Real.exp (affineTau E lam mu * u x) * φ x *
        affineLaplacian I lam mu u φ x ∂μ := by linarith
    let f2 : M → ℝ := fun x ↦ |φ x| * Real.exp ((c1 / 2) * u x)
    let g2 : M → ℝ := fun x ↦ |affineLaplacian I lam mu u φ x| * Real.exp ((c2 / 2) * u x)
    have hf2_cont : Continuous f2 :=
      hφ.continuous.abs.mul (Real.continuous_exp.comp (continuous_const.mul hu.continuous))
    have hf2_cs : HasCompactSupport f2 := hφc.abs.mul_right
    have hf2_0 : ∀ x, 0 ≤ f2 x := fun x ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hΔ_cont : Continuous (affineLaplacian I lam mu u φ) :=
      continuousOn_univ.mp (continuousOn_affineLaplacian lam mu isOpen_univ hu.contMDiffOn
        hφ.contMDiffOn)
    have hΔ_cs : HasCompactSupport (affineLaplacian I lam mu u φ) := by
      let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      exact hasCompactSupport_affineLaplacian I lam mu u hφc
    have hg2_cont : Continuous g2 :=
      hΔ_cont.abs.mul (Real.continuous_exp.comp (continuous_const.mul hu.continuous))
    have hg2_cs : HasCompactSupport g2 := hΔ_cs.abs.mul_right
    have hg2_0 : ∀ x, 0 ≤ g2 x := fun x ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hfg2 : (fun x ↦ f2 x * g2 x) = fun x ↦
        ‖Real.exp (affineTau E lam mu * u x) * φ x * affineLaplacian I lam mu u φ x‖ := by
      funext x
      have hexp2 : Real.exp ((c1 / 2) * u x) * Real.exp ((c2 / 2) * u x) =
          Real.exp (affineTau E lam mu * u x) := by
        rw [← Real.exp_add]; congr 1; dsimp [c1, c2]; ring
      dsimp only [f2, g2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |φ x| * Real.exp ((c1 / 2) * u x) *
            (|affineLaplacian I lam mu u φ x| * Real.exp ((c2 / 2) * u x))
          = (Real.exp ((c1 / 2) * u x) * Real.exp ((c2 / 2) * u x)) *
              |φ x| * |affineLaplacian I lam mu u φ x| := by ring
        _ = _ := by rw [hexp2]
    have hG_le : G ≤ ∫ x, f2 x * g2 x ∂μ := by
      rw [hG_eq]
      have h1 := neg_le_abs (∫ x, Real.exp (affineTau E lam mu * u x) * φ x *
        affineLaplacian I lam mu u φ x ∂μ)
      rw [← Real.norm_eq_abs] at h1
      refine h1.trans ((MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_)
      rw [← hfg2]
    have hcs := l2_cauchy_schwarz_sq μ hf2_cont hf2_cs hf2_0 hg2_cont hg2_cs hg2_0
    have hf2_2 : (fun x ↦ f2 x ^ 2) = fun x ↦ φ x ^ 2 * Real.exp (c1 * u x) := by
      funext x; dsimp [f2]; rw [mul_pow, sq_abs, exp_half_sq]
    have hg2_2 : (fun x ↦ g2 x ^ 2) = fun x ↦
        affineLaplacian I lam mu u φ x ^ 2 * Real.exp (c2 * u x) := by
      funext x; dsimp [g2]; rw [mul_pow, sq_abs, exp_half_sq]
    rw [hf2_2, hg2_2] at hcs
    exact (pow_le_pow_left₀ hG0 hG_le 2).trans hcs
  have hBG : B ^ 2 * G ^ 2 ≤ (D * L) * A ^ 2 := by
    calc B ^ 2 * G ^ 2 ≤ (D * A) * (A * L) :=
          mul_le_mul hB2 hG2 (sq_nonneg _) (mul_nonneg hD0 hA0)
      _ = (D * L) * A ^ 2 := by ring
  have hA4 : ((C + 1) ^ 4 / 16) * A ^ 4 ≤ (D * L) * A ^ 2 := h10_sq.trans hBG
  change ((C + 1) ^ 4 / 16) * A ^ 2 ≤ D * L
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · rw [← hA_eq]
    simp [mul_nonneg hD0 hL0]
  · have hA2_pos : 0 < A ^ 2 := pow_pos hA_pos 2
    have hA4' : (((C + 1) ^ 4 / 16) * A ^ 2) * A ^ 2 ≤ (D * L) * A ^ 2 := by linarith
    exact le_of_mul_le_mul_right hA4' hA2_pos

end Thm10Two

/-! ### 3. Weighted Affine $L^2$-Hardy Inequality with Remainders (`thm11`) -/

section Thm11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma thm11_delta_bound (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω)
    {u a δ ρ φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (ha : ContinuousOn a Ω)
    (ha0 : ∀ x ∈ Ω, 0 ≤ a x) (hδ : ContMDiffOn I 𝓘(ℝ) 1 δ Ω) (hδpos : ∀ x ∈ Ω, 0 < δ x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hδ_ineq : IsWeakNegAffineDivWeightedGradGe I lam mu u
      (fun x ↦ a x * ρ x ^ (1 - C)) δ 0 Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    let γ : ℝ := (1 - α - C) / 2
    let ψ : M → ℝ := fun x ↦ φ x / ρ x ^ γ
    (1 / 4) * ∫ x, a x * ρ x ^ α * (‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ (α + 2 * γ) * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  intro γ ψ
  let μ := TauCeti.riemannianVolume I M
  let a' : M → ℝ := fun x ↦ a x * ρ x ^ (1 - C)
  let w : M → ℝ := fun x ↦ δ x ^ (1 / 2 : ℝ)
  have ha' : ContinuousOn a' Ω :=
    ha.mul (contMDiffOn_rpow_of_ne (1 - C) hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
  have hw : ContMDiffOn I 𝓘(ℝ) 1 w Ω :=
    contMDiffOn_rpow_of_ne (1 / 2 : ℝ) hδ fun x hx ↦ (hδpos x hx).ne'
  have hwne : ∀ x ∈ Ω, w x ≠ 0 := fun x hx ↦ (Real.rpow_pos_of_pos (hδpos x hx) (1 / 2)).ne'
  obtain ⟨hψ, hψc, hψsupp, hρψ⟩ := contMDiff_div_of_tsupport_subset hΩ
    (contMDiffOn_rpow_of_ne γ hρ fun x hx ↦ (hρpos x hx).ne')
    (fun x hx ↦ (Real.rpow_pos_of_pos (hρpos x hx) γ).ne') hφ hφc hφsupp
  obtain ⟨hχ, hχc, hχsupp, _, _, _, hwχ, _, hdec⟩ :=
    weighted_affineGrad_sq_decomposition lam mu hΩ hu ha' hw hwne hψ hψc hψsupp
  let χ : M → ℝ := fun x ↦ ψ x / w x
  let η' : M → ℝ := fun x ↦ w x * χ x ^ 2
  let η'' : M → ℝ := fun x ↦ χ x ^ 2
  have hη'' : ContMDiff I 𝓘(ℝ) 1 η'' := hχ.pow 2
  have hη''supp_χ : tsupport η'' ⊆ tsupport χ :=
    closure_minimal (fun x hx ↦ subset_tsupport χ fun h0 ↦ by simp [η'', h0] at hx)
      (isClosed_tsupport χ)
  have hη''supp : tsupport η'' ⊆ Ω := hη''supp_χ.trans hχsupp
  have hη''c : HasCompactSupport η'' := hχc.of_isClosed_subset (isClosed_tsupport η'') hη''supp_χ
  have hη''0 : ∀ x, 0 ≤ η'' x := fun x ↦ sq_nonneg _
  have hrem_nonneg : 0 ≤ ∫ x, a' x * w x ^ 2 * ‖affineGrad I lam mu u χ x‖ ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂μ := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · have ha'x : 0 ≤ a' x :=
        mul_nonneg (ha0 x hx) (Real.rpow_pos_of_pos (hρpos x hx) (1 - C)).le
      exact mul_nonneg (mul_nonneg (mul_nonneg ha'x (sq_nonneg _)) (sq_nonneg _))
        (Real.exp_pos _).le
    · have h0 : affineGrad I lam mu u χ x = 0 :=
        affineGrad_eq_zero_of_notMem_tsupport lam mu u fun h ↦ hx (hχsupp h)
      simp [h0]
  have hpt (x : M) :
      a' x * inner ℝ (TauCeti.Manifold.mgradient I η' x) (affineGrad I lam mu u w x) *
          Real.exp (affineTau E lam mu * u x) =
        (1 / 2 : ℝ) * (a' x * inner ℝ (TauCeti.Manifold.mgradient I η'' x)
          (affineGrad I lam mu u δ x) * Real.exp (affineTau E lam mu * u x)) +
        (1 / 4 : ℝ) * (a x * ρ x ^ α * (‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) := by
    by_cases hx : x ∈ Ω
    · have hδx := hδpos x hx
      have hρx := hρpos x hx
      have hδd : MDifferentiableAt I 𝓘(ℝ) δ x := mdifferentiableAt_of_contMDiffOn hΩ hδ le_rfl hx
      have hm_η' : TauCeti.Manifold.mgradient I η' x =
          w x • TauCeti.Manifold.mgradient I η'' x + η'' x • TauCeti.Manifold.mgradient I w x :=
        mgradient_mul_of_mem hΩ hw hη'' hx
      have hm_w : TauCeti.Manifold.mgradient I w x =
          ((1 / 2 : ℝ) * δ x ^ ((1 / 2 : ℝ) - 1)) • TauCeti.Manifold.mgradient I δ x :=
        mgradient_rpow_of_pos (1 / 2 : ℝ) hδd hδx
      have hag_w : affineGrad I lam mu u w x =
          ((1 / 2 : ℝ) * δ x ^ ((1 / 2 : ℝ) - 1)) • affineGrad I lam mu u δ x :=
        affineGrad_rpow_of_pos lam mu (1 / 2 : ℝ) hδd hδx
      have hw_mul : w x * δ x ^ ((1 / 2 : ℝ) - 1) = 1 := by
        dsimp [w]
        rw [← Real.rpow_add hδx]
        norm_num
      have hδ_pow_sq : δ x ^ ((1 / 2 : ℝ) - 1) * δ x ^ ((1 / 2 : ℝ) - 1) = (δ x)⁻¹ := by
        rw [← Real.rpow_add hδx]
        norm_num
        exact Real.rpow_neg_one (δ x)
      have hδ_chi : δ x * χ x ^ 2 = ψ x ^ 2 := by
        have hw2 : w x ^ 2 = δ x := by
          dsimp [w]; rw [← Real.rpow_two, ← Real.rpow_mul hδx.le]; norm_num
        rw [← hw2, ← mul_pow, hwχ x]
      have hρ_psi : ρ x ^ (1 - C) * ψ x ^ 2 = ρ x ^ α * φ x ^ 2 := by
        have hadd : ρ x ^ (1 - C) = ρ x ^ α * (ρ x ^ γ) ^ 2 := by
          rw [← Real.rpow_two (ρ x ^ γ), ← Real.rpow_mul hρx.le, ← Real.rpow_add hρx]
          congr 1; dsimp [γ]; ring
        rw [hadd, mul_assoc, ← mul_pow, hρψ x]
      have hself := inner_mgradient_affineGrad_self_mul_exp I lam mu u δ x
      rw [hm_η', hm_w, hag_w]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right]
      calc a' x * ((1 / 2 * δ x ^ ((1 / 2 : ℝ) - 1)) * (w x *
              inner ℝ (TauCeti.Manifold.mgradient I η'' x) (affineGrad I lam mu u δ x)) +
            (1 / 2 * δ x ^ ((1 / 2 : ℝ) - 1)) * (η'' x * ((1 / 2 * δ x ^ ((1 / 2 : ℝ) - 1)) *
              inner ℝ (TauCeti.Manifold.mgradient I δ x) (affineGrad I lam mu u δ x)))) *
              Real.exp (affineTau E lam mu * u x)
          = (1 / 2 : ℝ) * (w x * δ x ^ ((1 / 2 : ℝ) - 1)) *
              (a' x * inner ℝ (TauCeti.Manifold.mgradient I η'' x) (affineGrad I lam mu u δ x) *
                Real.exp (affineTau E lam mu * u x)) +
            (1 / 4 : ℝ) * (a' x * η'' x * (δ x ^ ((1 / 2 : ℝ) - 1) * δ x ^ ((1 / 2 : ℝ) - 1)) *
              (inner ℝ (TauCeti.Manifold.mgradient I δ x) (affineGrad I lam mu u δ x) *
                Real.exp (affineTau E lam mu * u x))) := by ring
        _ = (1 / 2 : ℝ) * (a' x * inner ℝ (TauCeti.Manifold.mgradient I η'' x)
              (affineGrad I lam mu u δ x) * Real.exp (affineTau E lam mu * u x)) +
            (1 / 4 : ℝ) * (a x * (ρ x ^ (1 - C) * (δ x * χ x ^ 2)) * ((δ x)⁻¹ * (δ x)⁻¹) *
              (‖affineGrad I lam mu u δ x‖ ^ 2 *
                Real.exp ((affineTau E lam mu + lam - mu) * u x))) := by
            rw [hw_mul, hδ_pow_sq, hself]
            dsimp [a', η'']
            field_simp [hδx.ne']
        _ = _ := by
            rw [hδ_chi, hρ_psi]
            field_simp [hδx.ne']
    · have hxφ : x ∉ tsupport φ := fun h ↦ hx (hφsupp h)
      have hxψ : x ∉ tsupport ψ := fun h ↦ hx (hψsupp h)
      have hxχ : x ∉ tsupport χ := fun h ↦ hx (hχsupp h)
      have hxη'' : x ∉ tsupport η'' := fun h ↦ hx (hη''supp h)
      have hxη' : x ∉ tsupport η' := fun h ↦ hxχ (by
        exact (closure_minimal (fun y hy ↦ subset_tsupport χ fun h0 ↦ by simp [η', h0] at hy)
          (isClosed_tsupport χ)) h)
      rw [image_eq_zero_of_notMem_tsupport hxφ, mgradient_eq_zero_of_notMem_tsupport hxη',
        mgradient_eq_zero_of_notMem_tsupport hxη'']
      simp
  have hintA : Integrable (fun x ↦ (1 / 2 : ℝ) * (a' x *
      inner ℝ (TauCeti.Manifold.mgradient I η'' x) (affineGrad I lam mu u δ x) *
      Real.exp (affineTau E lam mu * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hη''c hΩ hη''supp ?_ fun x hx ↦ ?_
    · have h1 := continuousOn_mgradient hΩ hη''.contMDiffOn
      have h2 := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hδ
      have hexp : ContinuousOn (fun x ↦ Real.exp (affineTau E lam mu * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul ((ha'.mul (h1.inner_bundle h2)).mul hexp)
    · rw [mgradient_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero, zero_mul, mul_zero]
  have hintB : Integrable (fun x ↦ (1 / 4 : ℝ) * (a x * ρ x ^ α *
      (‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
      Real.exp ((affineTau E lam mu + lam - mu) * u x))) μ := by
    refine integrable_of_continuousOn_of_eq_zero_outside hφc hΩ hφsupp ?_ fun x hx ↦ ?_
    · have hρα : ContinuousOn (fun x ↦ ρ x ^ α) Ω :=
        (contMDiffOn_rpow_of_ne α hρ fun x hx ↦ (hρpos x hx).ne').continuousOn
      have hgδ := continuousOn_affineGrad lam mu hΩ hu.contMDiffOn hδ
      have hnorm : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u δ x‖ ^ 2) Ω :=
        (hgδ.inner_bundle hgδ).congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm
      have hdiv : ContinuousOn (fun x ↦ ‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) Ω :=
        hnorm.div (hδ.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hδpos x hx).ne'
      have hexp : ContinuousOn (fun x ↦ Real.exp ((affineTau E lam mu + lam - mu) * u x)) Ω :=
        (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
      exact continuousOn_const.mul
        ((((ha.mul hρα).mul hdiv).mul (hφ.continuous.pow 2).continuousOn).mul hexp)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [isWeakNegAffineDivWeightedGradGe_def] at hδ_ineq
  have hweak_δ := hδ_ineq hη'' hη''c hη''supp hη''0
  simp only [Pi.zero_apply, mul_zero, MeasureTheory.integral_zero] at hweak_δ
  have hA_nonneg : 0 ≤ (1 / 2 : ℝ) * ∫ x, a' x *
      inner ℝ (TauCeti.Manifold.mgradient I η'' x) (affineGrad I lam mu u δ x) *
      Real.exp (affineTau E lam mu * u x) ∂μ :=
    mul_nonneg (by norm_num) hweak_δ
  have hint_id := MeasureTheory.integral_congr_ae (μ := μ) (Filter.Eventually.of_forall hpt)
  rw [MeasureTheory.integral_add hintA hintB, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hint_id
  have hexp_eq : α + 2 * γ = 1 - C := by dsimp [γ]; ring
  have hmain_eq : (fun x ↦ a x * ρ x ^ (α + 2 * γ) * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
      fun x ↦ a' x * ‖affineGrad I lam mu u ψ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    funext x; dsimp [a']; rw [hexp_eq]
  rw [hmain_eq]
  dsimp only [μ, χ, η'] at hdec hrem_nonneg hint_id hA_nonneg
  linarith

/-- **Weighted affine $L^2$-Hardy inequality with remainder terms** (`thm11`): when
$\Delta^D\rho \geq \frac{C}{\rho}V^{\lambda-\mu}$,
$|\nabla^D\rho| = 1$, $a \geq 0$, $\delta > 0$,
$-V^\tau\mathrm{div}^D(a\rho^{1-C}\nabla^D\delta) \geq 0$ weakly on $\Omega$, and
$C + \alpha - 1 > 0$,
$$\left(\frac{C+\alpha-1}{2}\right)^2\int_M a\rho^{\alpha-2}\phi^2 V^{\tau+\lambda-\mu}\,dv_g
+ \frac{C+\alpha-1}{2}\int_M \rho^{\alpha-1}\phi^2
\langle\nabla^D a, \nabla^D\rho\rangle V^{\tau+\lambda-\mu}\,dv_g$$
$$+ \frac{1}{4}\int_M a\rho^\alpha \frac{|\nabla^D\delta|^2}{\delta^2}\phi^2
V^{\tau+\lambda-\mu}\,dv_g \leq \int_M a\rho^\alpha |\nabla^D\phi|^2
V^{\tau+\lambda-\mu}\,dv_g.$$
(Generalizes the source condition $C > 1$ to $0 < C + \alpha - 1$, and omits the unused
$\langle\nabla^D a, \nabla^D\rho\rangle \geq 0$ hypothesis when keeping the middle remainder
term; see `thm11_drop_remainder`.) -/
theorem thm11 (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a δ ρ φ : M → ℝ}
    (hCα : 0 < C + α - 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hδ : ContMDiffOn I 𝓘(ℝ) 1 δ Ω) (hδpos : ∀ x ∈ Ω, 0 < δ x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hδ_ineq : IsWeakNegAffineDivWeightedGradGe I lam mu u
      (fun x ↦ a x * ρ x ^ (1 - C)) δ 0 Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α - 1) / 2) ^ 2 * ∫ x, a x * ρ x ^ (α - 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        ((C + α - 1) / 2) * ∫ x, ρ x ^ (α - 1) * φ x ^ 2 *
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        (1 / 4) * ∫ x, a x * ρ x ^ α * (‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  let γ : ℝ := (1 - α - C) / 2
  obtain ⟨hη, hηc, hηΩ, hη0, hρψ, hid⟩ := integral_a_mul_rpow_sq_affineGrad lam mu α γ hΩ hu
    ha.continuousOn hρ hρpos hgrad1 hφ hφc hφsupp
  have hδ_bd := thm11_delta_bound lam mu α C hΩ hu ha.continuousOn ha0 hδ hδpos hρ hρpos
    hδ_ineq hφ hφc hφsupp
  have hweak := neg_integral_mul_rpow_inner_mgradient_affineGrad_rho_ge lam mu C (-C) hΩ hu
    ha ha0 hρ hρpos hgrad1 hΔ hη hηc hηΩ hη0
  have hC0 : C + -C = 0 := by ring
  rw [hC0, zero_mul, zero_add] at hweak
  have hpt_a :
      (fun x ↦ ρ x ^ (-C) * (φ x / ρ x ^ γ) ^ 2 *
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x)) =
        fun x ↦ ρ x ^ (α - 1) * φ x ^ 2 *
          inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) := by
    funext x
    by_cases hx : x ∈ Ω
    · have hρx := hρpos x hx
      have hmul : ρ x ^ (α - 1) * (ρ x ^ γ) ^ 2 = ρ x ^ (-C) := by
        rw [← Real.rpow_two (ρ x ^ γ), ← Real.rpow_mul hρx.le, ← Real.rpow_add hρx]
        congr 1; dsimp [γ]; ring
      have hpow0 : (ρ x ^ γ) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hρx γ).ne'
      have h1 : ρ x ^ (-C) * (φ x / ρ x ^ γ) ^ 2 = ρ x ^ (α - 1) * φ x ^ 2 := by
        rw [div_pow, ← hmul]
        field_simp [hpow0]
      rw [h1]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0]
  rw [hpt_a] at hweak
  have hweak_scaled := mul_le_mul_of_nonneg_left hweak (show 0 ≤ (C + α - 1) / 2 by linarith)
  have hcoeff1 : γ ^ 2 = ((C + α - 1) / 2) ^ 2 := by dsimp [γ]; ring
  have hcoeff2 : α + 2 * γ - 1 = -C := by dsimp [γ]; ring
  have hcoeff3 : -((C + α - 1) / 2) = γ := by dsimp [γ]; ring
  rw [hcoeff1, hcoeff2] at hid
  have hid_scaled : γ * ∫ x, a x * ρ x ^ (-C) *
        inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (φ y / ρ y ^ γ) ^ 2) x)
          (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
        ∂TauCeti.riemannianVolume I M =
      ((C + α - 1) / 2) * (-∫ x, a x * ρ x ^ (-C) *
        inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ (φ y / ρ y ^ γ) ^ 2) x)
          (affineGrad I lam mu u ρ x) * Real.exp (affineTau E lam mu * u x)
        ∂TauCeti.riemannianVolume I M) := by
    rw [← hcoeff3]; ring
  linarith

/-- **Weighted affine $L^2$-Hardy inequality without the $\langle\nabla^D a, \nabla^D\rho\rangle$
remainder**: under the hypotheses of `thm11` together with
$\langle\nabla^D a, \nabla^D\rho\rangle \geq 0$ on $\Omega$, dropping the nonnegative middle
term yields
$$\left(\frac{C+\alpha-1}{2}\right)^2\int_M a\rho^{\alpha-2}\phi^2 V^{\tau+\lambda-\mu}\,dv_g
+ \frac{1}{4}\int_M a\rho^\alpha \frac{|\nabla^D\delta|^2}{\delta^2}\phi^2
V^{\tau+\lambda-\mu}\,dv_g \leq \int_M a\rho^\alpha |\nabla^D\phi|^2
V^{\tau+\lambda-\mu}\,dv_g.$$ -/
theorem thm11_drop_remainder (lam mu α C : ℝ) {Ω : Set M} (hΩ : IsOpen Ω) {u a δ ρ φ : M → ℝ}
    (hCα : 0 < C + α - 1) (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (ha : ContMDiffOn I 𝓘(ℝ) 1 a Ω) (ha0 : ∀ x ∈ Ω, 0 ≤ a x)
    (hgrad_a : ∀ x ∈ Ω, 0 ≤ inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x))
    (hδ : ContMDiffOn I 𝓘(ℝ) 1 δ Ω) (hδpos : ∀ x ∈ Ω, 0 < δ x)
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρpos : ∀ x ∈ Ω, 0 < ρ x)
    (hgrad1 : ∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1)
    (hΔ : IsWeakAffineLaplacianGe I lam mu u ρ
      (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω)
    (hδ_ineq : IsWeakNegAffineDivWeightedGradGe I lam mu u
      (fun x ↦ a x * ρ x ^ (1 - C)) δ 0 Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφsupp : tsupport φ ⊆ Ω) :
    ((C + α - 1) / 2) ^ 2 * ∫ x, a x * ρ x ^ (α - 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M +
        (1 / 4) * ∫ x, a x * ρ x ^ α * (‖affineGrad I lam mu u δ x‖ ^ 2 / δ x ^ 2) * φ x ^ 2 *
          Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M ≤
      ∫ x, a x * ρ x ^ α * ‖affineGrad I lam mu u φ x‖ ^ 2 *
        Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
  have h11 := thm11 lam mu α C hΩ hCα hu ha ha0 hδ hδpos hρ hρpos hgrad1 hΔ hδ_ineq hφ hφc hφsupp
  have hrem_int : 0 ≤ ∫ x, ρ x ^ (α - 1) * φ x ^ 2 *
      inner ℝ (affineGrad I lam mu u a x) (affineGrad I lam mu u ρ x) *
      Real.exp ((affineTau E lam mu + lam - mu) * u x) ∂TauCeti.riemannianVolume I M := by
    refine MeasureTheory.integral_nonneg fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hρpos x hx) _).le
        (sq_nonneg _)) (hgrad_a x hx)) (Real.exp_pos _).le
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφsupp h)
      simp [h0]
  have hrem := mul_nonneg (show 0 ≤ (C + α - 1) / 2 by linarith) hrem_int
  linarith

end Thm11

end Papers.arxiv_2402_01101

end
