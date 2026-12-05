module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lee, C. A. Morales, "L-shadowing lemma
   for the Cauchy equation", arXiv:2406.03951v1, https://arxiv.org/abs/2406.03951. Original paper
   Copyright © 2024 K. Lee, C. A. Morales, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03951.MainTheorem
public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Semigroups.ComplexHilbertAdjoint
public import PaperLib.Analysis.Semigroups.PseudoSpectral
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Applications of the Main Theorem: Spectral Criterion, Nonwandering & Chain-Recurrent Sets

This module formalizes the first part of Section 4 (`\label{sec4}`, Applications,
`main.tex:758-854`) of K. Lee and C. A. Morales, *L-shadowing lemma for the Cauchy equation*
(`arXiv:2406.03951v1`):

* **Corollary 1 (`\label{corina}`, `main.tex:764-776`)**: on a complex Hilbert space $H$, if a
  complex-linear $C_0$-semigroup $S$ with generator $A$ satisfies $i\mathbb{R} \subseteq \rho(A)$
  and $\sup_{\omega \in \mathbb{R}} \|(i\omega I - A)^{-1}\| < \infty$, then $S$ is hyperbolic
  (Engel–Nagel Theorem V.1.18, `isHyperbolicSemigroup_of_resolvent_bounded_imag`) and therefore
  possesses both the L-shadowing property (`corollary_corina`) and the shadowing property
  (`corollary_corina_shadowing`).
* **Nonwandering points and Proposition 1 (`\label{calor}`, `main.tex:779-828`)**:
  `IsNonwanderingPoint`, `isNonwanderingPoint_zero`,
  `eq_zero_of_isNonwanderingPoint_of_isHyperbolicSemigroup`, and `proposition_calor` proving that
  for any hyperbolic Cauchy problem, $\{x \in X : \mathrm{IsNonwanderingPoint}\ S\ x\} = \{0\}$.
* **$(\delta, R)$-chains, chain recurrence, Proposition 2 (`\label{poco}`, `main.tex:830-854`), and
  exclusion of hypercyclicity**: `IsChain`, `HasChain`, `IsChainRelated`, `IsChainEquivalent`,
  `IsChainRecurrentPoint`, `isNonwanderingPoint_of_isChainRecurrentPoint_of_cauchyHasLShadowing`,
  `isNonwanderingPoint_of_isChainRecurrentPoint_of_cauchyHasShadowing`, `proposition_poco`
  ($\{x \in X : \mathrm{IsChainRecurrentPoint}\ S\ x\} = \{0\}$), `IsHypercyclicSemigroup`, and
  `not_isHypercyclicSemigroup_of_isHyperbolicSemigroup`.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric NormedSpace Set TauCeti.Semigroups
open scoped BoundedContinuousFunction ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 4.1: Hilbert-space imaginary-axis resolvent criterion -/

section CorollaryCorina

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_of_lower_bound_and_adjoint_lower_bound
    (T : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x : H, c * ‖x‖ ≤ ‖T x‖)
    (hT_adj : ∀ y : H, c * ‖y‖ ≤ ‖ContinuousLinearMap.adjoint T y‖) :
    IsUnit T := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    rw [Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc.le), dist_eq_norm, dist_eq_norm, ← map_sub]
    calc ‖x - y‖ = c⁻¹ * (c * ‖x - y‖) := by rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * ‖T (x - y)‖ := mul_le_mul_of_nonneg_left (hT (x - y)) (inv_nonneg.mpr hc.le)
  have hinj : Function.Injective T := hanti.injective
  let K : Submodule ℂ H := LinearMap.range T.toLinearMap
  have hK_closed : IsClosed (K : Set H) :=
    hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_top : K = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff]
    ext y
    simp only [Submodule.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy.symm ▸ Submodule.zero_mem _⟩
    have hadj_zero : ContinuousLinearMap.adjoint T y = 0 := by
      refine ext_inner_right ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K y).mp hy (T x) ⟨x, rfl⟩)
    have hnorm : c * ‖y‖ ≤ 0 := by
      simpa [hadj_zero] using hT_adj y
    have hy0 : ‖y‖ ≤ 0 := nonpos_of_mul_nonpos_right hnorm hc
    exact norm_le_zero_iff.mp hy0
  have hsurj : Function.Surjective T := fun y ↦ by
    have hy : y ∈ K := hK_top.symm ▸ Submodule.mem_top
    exact hy
  let e_lin : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  have hinv_cont : Continuous e_lin.symm := by
    refine AddMonoidHomClass.continuous_of_bound e_lin.symm c⁻¹ fun y ↦ ?_
    have h1 : T (e_lin.symm y) = y := e_lin.apply_symm_apply y
    calc ‖e_lin.symm y‖ = c⁻¹ * (c * ‖e_lin.symm y‖) := by rw [inv_mul_cancel_left₀ hc.ne']
      _ ≤ c⁻¹ * ‖T (e_lin.symm y)‖ :=
          mul_le_mul_of_nonneg_left (hT (e_lin.symm y)) (inv_nonneg.mpr hc.le)
      _ = c⁻¹ * ‖y‖ := by rw [h1]
  let W : H →L[ℂ] H := ⟨e_lin.symm.toLinearMap, hinv_cont⟩
  have hTW : T * W = 1 := by
    ext y
    exact e_lin.apply_symm_apply y
  have hWT : W * T = 1 := by
    ext x
    exact e_lin.symm_apply_apply x
  exact ⟨⟨T, W, hTW, hWT⟩, rfl⟩

/-- Along the imaginary axis `i ℝ`, if `i ℝ ⊆ ρ(A)` and `‖R(i ω, A)‖ ≤ K`, then for every vector
`z : H` the map `ω ↦ ‖R(i ω, A) z‖ ^ 2` is integrable on `ℝ` with `L²` integral bounded by a
constant times `‖z‖ ^ 2`. -/
private lemma integrable_and_integral_norm_sq_resolvent_imag_le
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {ω₀ M K : ℝ} (hb : S.HasGrowthBound ω₀ M)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K)
    (z : H) :
    let σ : ℝ := max ω₀ 0 + 1
    Integrable (fun ω : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I) z‖ ^ 2) volume ∧
      (∫ ω : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I) z‖ ^ 2) ≤
        (1 + σ * K) ^ 2 * (Real.pi * M ^ 2) * ‖z‖ ^ 2 := by
  intro σ
  let A := S.complexGenerator hS
  have hσ_gt_ω₀ : ω₀ < σ := by dsimp [σ]; linarith [le_max_left ω₀ 0]
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith [le_max_right ω₀ 0]
  have hσ_gb : S.growthBound < (σ : EReal) :=
    lt_of_le_of_lt (S.growthBound_le_of_hasGrowthBound hb) (EReal.coe_lt_coe_iff.mpr hσ_gt_ω₀)
  obtain ⟨hres_σ_int, horb_int, hpl⟩ :=
    S.integral_norm_sq_resolvent_complexGenerator_eq hS hσ_gb z
  have hpoint : ∀ ω : ℝ,
      ‖A.resolvent ((ω : ℂ) * Complex.I) z‖ ^ 2 ≤
        (1 + σ * K) ^ 2 * ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) z‖ ^ 2 := by
    intro ω
    set lam : ℂ := (ω : ℂ) * Complex.I
    set mu : ℂ := (σ : ℂ) + (ω : ℂ) * Complex.I
    have hlam : lam ∈ A.resolventSet := hmem ω
    have hmu : mu ∈ A.resolventSet :=
      S.mem_resolventSet_complexGenerator hS hb (by simpa [mu] using hσ_gt_ω₀)
    have hsub : mu - lam = (σ : ℂ) := by dsimp [lam, mu]; ring
    have hrid := LinearPMap.resolvent_sub_resolvent_apply hlam hmu z
    have hR : A.resolvent lam z =
        A.resolvent mu z + (mu - lam) • A.resolvent lam (A.resolvent mu z) :=
      eq_add_of_sub_eq' hrid
    have hnorm_sub : ‖mu - lam‖ = σ := by
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have hle : ‖A.resolvent lam z‖ ≤ (1 + σ * K) * ‖A.resolvent mu z‖ := by
      calc ‖A.resolvent lam z‖
          ≤ ‖A.resolvent mu z‖ + ‖(mu - lam) • A.resolvent lam (A.resolvent mu z)‖ := by
            rw [hR]; exact norm_add_le _ _
        _ = ‖A.resolvent mu z‖ + σ * ‖A.resolvent lam (A.resolvent mu z)‖ := by
            rw [norm_smul, hnorm_sub]
        _ ≤ ‖A.resolvent mu z‖ + σ * (‖A.resolvent lam‖ * ‖A.resolvent mu z‖) := by
            gcongr; exact (A.resolvent lam).le_opNorm _
        _ ≤ ‖A.resolvent mu z‖ + σ * (K * ‖A.resolvent mu z‖) := by
            gcongr; exact hbound ω
        _ = (1 + σ * K) * ‖A.resolvent mu z‖ := by ring
    calc ‖A.resolvent lam z‖ ^ 2
        ≤ ((1 + σ * K) * ‖A.resolvent mu z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (1 + σ * K) ^ 2 * ‖A.resolvent mu z‖ ^ 2 := mul_pow _ _ 2
  have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦
      ‖A.resolvent ((ω : ℂ) * Complex.I) z‖ ^ 2) volume := by
    have hcontOn : ContinuousOn A.resolvent A.resolventSet :=
      (LinearPMap.analyticOnNhd_resolvent A).continuousOn
    have hcont : Continuous fun ω : ℝ ↦ A.resolvent ((ω : ℂ) * Complex.I) :=
      hcontOn.comp_continuous (by fun_prop) fun ω ↦ hmem ω
    exact ((hcont.clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
  have hint_imag : Integrable (fun ω : ℝ ↦
      ‖A.resolvent ((ω : ℂ) * Complex.I) z‖ ^ 2) volume := by
    refine (hres_σ_int.const_mul ((1 + σ * K) ^ 2)).mono' hmeas (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint ω
  have horb_bound :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2) ≤
        (M ^ 2 / 2) * ‖z‖ ^ 2 := by
    have hdom : IntegrableOn (fun τ : ℝ ↦ Real.exp ((-2 : ℝ) * τ) * (M * ‖z‖) ^ 2)
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).mul_const _
    have hle_dom : (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2) ≤
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * τ) * (M * ‖z‖) ^ 2 := by
      refine setIntegral_mono_on horb_int hdom measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := hτ
      have hSn : ‖S.realOperator τ z‖ ≤ M * Real.exp (ω₀ * τ) * ‖z‖ :=
        ((S.realOperator τ).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right (hb.bound τ hτ0.le) (norm_nonneg z))
      calc Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2
          ≤ Real.exp ((-2 * σ) * τ) * (M * Real.exp (ω₀ * τ) * ‖z‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hSn 2)
              (Real.exp_nonneg _)
        _ = (Real.exp ((-2 * σ) * τ) * Real.exp (ω₀ * τ) ^ 2) * (M * ‖z‖) ^ 2 := by ring
        _ = Real.exp ((-2 * (σ - ω₀)) * τ) * (M * ‖z‖) ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 2; ring
        _ ≤ Real.exp ((-2 : ℝ) * τ) * (M * ‖z‖) ^ 2 := by
            gcongr
            have h1 : 1 ≤ σ - ω₀ := by dsimp [σ]; linarith [le_max_left ω₀ 0]
            nlinarith
    calc (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2)
        ≤ ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * τ) * (M * ‖z‖) ^ 2 := hle_dom
      _ = (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 : ℝ) * τ)) * (M * ‖z‖) ^ 2 :=
          integral_mul_const _ _
      _ = (-Real.exp ((-2 : ℝ) * 0) / (-2 : ℝ)) * (M * ‖z‖) ^ 2 := by
          rw [integral_exp_mul_Ioi (a := -2) (by norm_num) 0]
      _ = (M ^ 2 / 2) * ‖z‖ ^ 2 := by rw [mul_zero, Real.exp_zero]; ring
  have hσ_bound : (∫ ω : ℝ, ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) z‖ ^ 2) ≤
      (Real.pi * M ^ 2) * ‖z‖ ^ 2 := by
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have heq : (∫ ω : ℝ, ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) z‖ ^ 2) =
        (2 * Real.pi) *
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2 := by
      rw [hpl, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    rw [heq]
    calc (2 * Real.pi) *
          (∫ τ in Set.Ioi (0 : ℝ), Real.exp ((-2 * σ) * τ) * ‖S.realOperator τ z‖ ^ 2)
        ≤ (2 * Real.pi) * ((M ^ 2 / 2) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left horb_bound hpi.le
      _ = (Real.pi * M ^ 2) * ‖z‖ ^ 2 := by ring
  refine ⟨hint_imag, ?_⟩
  calc (∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) z‖ ^ 2)
      ≤ ∫ ω : ℝ, (1 + σ * K) ^ 2 * ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) z‖ ^ 2 :=
        integral_mono hint_imag (hres_σ_int.const_mul _) hpoint
    _ = (1 + σ * K) ^ 2 * ∫ ω : ℝ, ‖A.resolvent ((σ : ℂ) + (ω : ℂ) * Complex.I) z‖ ^ 2 :=
        integral_const_mul _ _
    _ ≤ (1 + σ * K) ^ 2 * ((Real.pi * M ^ 2) * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hσ_bound (sq_nonneg _)
    _ = (1 + σ * K) ^ 2 * (Real.pi * M ^ 2) * ‖z‖ ^ 2 := by ring

/-- Exact identity relating the finite-horizon Laplace–Fourier integral of `S` over `(0, 1]` to the
imaginary-axis resolvent:
`∫ u in Ioc 0 1, e^{-i ω u} S(u) x = R(i ω, A) (x - e^{-i ω} S(1) x)`. -/
private lemma integral_Ioc_zero_one_cexp_realOperator_eq_resolvent
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {ω : ℝ} (hω : ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (x : H) :
    (∫ u in Set.Ioc (0 : ℝ) 1, Complex.exp (-(ω * u) * Complex.I) • S.realOperator u x) =
      LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)
        (x - Complex.exp (-(ω : ℂ) * Complex.I) • S 1 x) := by
  let S_ω := S.phaseShift hS ω
  let y : H := ∫ u in Set.Ioc (0 : ℝ) 1, S_ω.realOperator u x
  have hy_eq : y = ∫ u in Set.Ioc (0 : ℝ) 1,
      Complex.exp (-(ω * u) * Complex.I) • S.realOperator u x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    exact S.phaseShift_realOperator_apply_of_nonneg hS ω u hu.1.le x
  have hy_dom_ω : y ∈ S_ω.domain := S_ω.integral_orbit_mem_domain x 1
  have hy_dom : y ∈ (S.complexGenerator hS).domain := by
    rw [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.phaseShift_domain hS ω]
    exact hy_dom_ω
  have hgen_ω := S_ω.generator_integral_orbit x 1
  have hgen_shift := S.generator_phaseShift_apply hS ω
    ((S.phaseShift_domain hS ω) ▸ hy_dom_ω)
  change S_ω.generator ⟨y, _⟩ = S_ω.realOperator 1 x - x at hgen_ω
  rw [hgen_shift] at hgen_ω
  have hSω_one : S_ω.realOperator 1 x = Complex.exp (-(ω : ℂ) * Complex.I) • S 1 x := by
    rw [S.phaseShift_realOperator_apply_of_nonneg hS ω 1 zero_le_one x]
    have h1 : S.realOperator 1 x = S 1 x := by
      rw [← NNReal.coe_one, S.realOperator_coe]
    rw [h1]
    congr 2
    push_cast
    ring
  have hAy : ((ω : ℂ) * Complex.I) • y - S.complexGenerator hS ⟨y, hy_dom⟩ =
      x - Complex.exp (-(ω : ℂ) * Complex.I) • S 1 x := by
    rw [S.complexGenerator_apply hS ⟨y, hy_dom⟩]
    rw [hSω_one] at hgen_ω
    exact (neg_sub _ (((ω : ℂ) * Complex.I) • y)).symm.trans (by rw [hgen_ω, neg_sub])
  have hres := LinearPMap.resolvent_smul_sub_apply hω ⟨y, hy_dom⟩
  change (S.complexGenerator hS).resolvent ((ω : ℂ) * Complex.I)
      (((ω : ℂ) * Complex.I) • y - S.complexGenerator hS ⟨y, hy_dom⟩) = y at hres
  rw [← hy_eq, ← hres, hAy]

omit [CompleteSpace H] in
/-- Algebraic telescoping identity for geometric phase sums applied to `x - a • y`. -/
private lemma sum_pow_smul_sub_smul (a : ℂ) (x y : H) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), a ^ k) • (x - a • y) =
        x - a ^ (n + 1) • y + (∑ k ∈ Finset.range n, a ^ (k + 1)) • (x - y)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, add_smul, sum_pow_smul_sub_smul a x y n,
      Finset.sum_range_succ _ n, add_smul]
    simp only [smul_sub, smul_smul, ← pow_succ]
    abel

omit [CompleteSpace H] in
/-- Translation formula for `bochnerFourier` on `ℝ`. -/
private lemma bochnerFourier_sub_const (f : ℝ → H) (c ω : ℝ) :
    bochnerFourier (fun t : ℝ ↦ f (t - c)) ω =
      Complex.exp (-(c * ω) * Complex.I) • bochnerFourier f ω := by
  rw [bochnerFourier_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one, smul_comm]
  congr 1
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ Complex.exp (-(⟪u + c, ω⟫_ℝ : ℂ) * Complex.I) • f u) c
  simp_rw [sub_add_cancel] at hshift
  rw [← integral_smul, hshift]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

private lemma integrable_finset_sum_range {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → ℝ → E) :
    ∀ n : ℕ, (∀ k ∈ Finset.range n, Integrable (f k) volume) →
      Integrable (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t) volume
  | 0, _ => by simp
  | n + 1, h => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_finset_sum_range f n fun k hk ↦
      h k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (h n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma memLp_two_finset_sum_range (f : ℕ → ℝ → H) :
    ∀ n : ℕ, (∀ k ∈ Finset.range n, MemLp (f k) 2 volume) →
      MemLp (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t) 2 volume
  | 0, _ => by simp
  | n + 1, h => by
    simp_rw [Finset.sum_range_succ]
    exact (memLp_two_finset_sum_range f n fun k hk ↦
      h k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))).add
      (h n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

private lemma integral_finset_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ → E) :
    ∀ n : ℕ, (∀ k ∈ Finset.range n, Integrable (f k) volume) →
      (∫ t : ℝ, ∑ k ∈ Finset.range n, f k t) = ∑ k ∈ Finset.range n, ∫ t : ℝ, f k t
  | 0, _ => by simp
  | n + 1, h => by
    have hn : ∀ k ∈ Finset.range n, Integrable (f k) volume := fun k hk ↦
      h k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_finset_sum_range f n hn)
      (h n (Finset.mem_range.mpr (Nat.lt_succ_self n))),
      integral_finset_sum_range f n hn]

private lemma truncatedOrbit_integrable
    (S : StronglyContinuousSemigroup H) (x : H) :
    Integrable (fun t : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun u ↦ S.realOperator u x) t) volume := by
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact ((S.continuous_realOperator_apply x).continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

private lemma truncatedOrbit_memLp_two
    (S : StronglyContinuousSemigroup H) (x : H) :
    MemLp (fun t : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun u ↦ S.realOperator u x) t) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun u ↦ S.realOperator u x) t) volume :=
    (S.continuous_realOperator_apply x).aestronglyMeasurable.indicator measurableSet_Ioc
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hsq : (fun t : ℝ ↦ ‖Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun u ↦ S.realOperator u x) t‖ ^ 2) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun u ↦ ‖S.realOperator u x‖ ^ 2) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
  rw [hsq, integrable_indicator_iff measurableSet_Ioc]
  exact (((S.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

private lemma bochnerFourier_truncatedOrbit_eq
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {ω : ℝ} (hω : ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (x : H) :
    bochnerFourier (fun t : ℝ ↦ Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun u ↦ S.realOperator u x) t) ω =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)
          (x - Complex.exp (-(ω : ℂ) * Complex.I) • S 1 x) := by
  rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
  congr 1
  rw [← integral_Ioc_zero_one_cexp_realOperator_eq_resolvent S hS hω x,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem ht]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Pointwise norm-squared identity for the `N`-period repetition of an indicator function on
`(0, 1]`. -/
private lemma norm_sq_sum_indicator_Ioc_sub_natCast (g : ℝ → H) :
    ∀ (n : ℕ) (t : ℝ),
      ‖∑ k ∈ Finset.range n,
          Set.indicator (Set.Ioc (0 : ℝ) 1) g (t - (k : ℝ))‖ ^ 2 =
        ∑ k ∈ Finset.range n,
          ‖Set.indicator (Set.Ioc (0 : ℝ) 1) g (t - (k : ℝ))‖ ^ 2
  | 0, _ => by simp
  | n + 1, t => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hlast : t - (n : ℝ) ∈ Set.Ioc (0 : ℝ) 1
    · have hzero : ∑ k ∈ Finset.range n,
          Set.indicator (Set.Ioc (0 : ℝ) 1) g (t - (k : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem ?_ _
        have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        intro hmem
        linarith [hlast.1, hmem.2]
      have hzero_sq : ∑ k ∈ Finset.range n,
          ‖Set.indicator (Set.Ioc (0 : ℝ) 1) g (t - (k : ℝ))‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hnot : t - (k : ℝ) ∉ Set.Ioc (0 : ℝ) 1 := fun hmem ↦ by linarith [hlast.1, hmem.2]
        simp [Set.indicator_of_notMem hnot]
      rw [hzero, zero_add, hzero_sq, zero_add]
    · simp [Set.indicator_of_notMem hlast, norm_sq_sum_indicator_Ioc_sub_natCast g n t]

/-- Uniform lower bound `c * ‖x‖ ≤ ‖(I - S(1)) x‖` for a complex-linear `C₀`-semigroup on a complex
Hilbert space whose generator has uniformly bounded resolvent along `i ℝ`. -/
private lemma exists_pos_lower_bound_one_sub_complexLinearOperator_one
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {K : ℝ} (hK : 0 ≤ K)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖x - S 1 x‖ := by
  obtain ⟨ω₀, M, hb⟩ := S.existsGrowthBound
  have hM1 : 1 ≤ M := hb.one_le
  set σ : ℝ := max ω₀ 0 + 1
  set M₁ : ℝ := M * Real.exp (max ω₀ 0 * 1)
  have hM₁_pos : 1 ≤ M₁ := by
    dsimp [M₁]
    have : 1 ≤ Real.exp (max ω₀ 0 * 1) := Real.one_le_exp (by positivity)
    nlinarith
  have hS_le_M₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖S.realOperator t‖ ≤ M₁ := fun t ht ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le ht.1 ht.2
  set C₀ : ℝ := (1 + σ * K) ^ 2 * (M ^ 2 / 2)
  have hC₀_nonneg : 0 ≤ C₀ := by dsimp [C₀]; positivity
  set n : ℕ := ⌊9 * C₀ * M₁ ^ 2⌋₊ + 1
  set N : ℕ := n + 1
  have hN_ge : 9 * C₀ * M₁ ^ 2 + 1 ≤ (N : ℝ) := by
    have hlt : 9 * C₀ * M₁ ^ 2 < (⌊9 * C₀ * M₁ ^ 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one (9 * C₀ * M₁ ^ 2)
    dsimp [N, n]
    push_cast
    linarith
  set D : ℝ := 3 * C₀ * ((N : ℝ) ^ 2 + 2)
  have hD_nonneg : 0 ≤ D := by positivity
  set B : ℝ := 2 * M₁ ^ 2 * D + 2
  have hB_pos : 0 < B := by positivity
  refine ⟨1 / Real.sqrt B, by positivity, fun x ↦ ?_⟩
  let f : ℝ → H := fun t ↦ Set.indicator (Set.Ioc (0 : ℝ) 1) (fun u ↦ S.realOperator u x) t
  have hf_int : Integrable f volume := truncatedOrbit_integrable S x
  have hf₂ : MemLp f 2 volume := truncatedOrbit_memLp_two S x
  let F : ℝ → H := fun t ↦ ∑ k ∈ Finset.range N, f (t - (k : ℝ))
  have hF_int : Integrable F volume :=
    integrable_finset_sum_range (fun k t ↦ f (t - (k : ℝ))) N fun k _ ↦
      hf_int.comp_sub_right (k : ℝ)
  have hF₂ : MemLp F 2 volume :=
    memLp_two_finset_sum_range (fun k t ↦ f (t - (k : ℝ))) N fun k _ ↦
      hf₂.comp_measurePreserving (measurePreserving_sub_right volume (k : ℝ))
  have hpl_F := hF_int.integral_norm_sq_bochnerFourier_eq hF₂
  set I_x : ℝ := ∫ t : ℝ, ‖f t‖ ^ 2
  have hIx_nonneg : 0 ≤ I_x := integral_nonneg fun _ ↦ sq_nonneg _
  have hF_time : (∫ t : ℝ, ‖F t‖ ^ 2) = (N : ℝ) * I_x := by
    have hcongr : (fun t : ℝ ↦ ‖F t‖ ^ 2) =
        fun t : ℝ ↦ ∑ k ∈ Finset.range N, ‖f (t - (k : ℝ))‖ ^ 2 := by
      ext t; exact norm_sq_sum_indicator_Ioc_sub_natCast (fun u ↦ S.realOperator u x) N t
    rw [hcongr, integral_finset_sum_range (fun k t ↦ ‖f (t - (k : ℝ))‖ ^ 2) N fun k _ ↦
      ((hf₂.comp_measurePreserving
        (measurePreserving_sub_right volume (k : ℝ))).norm.integrable_sq)]
    have hterm : ∀ k ∈ Finset.range N, (∫ t : ℝ, ‖f (t - (k : ℝ))‖ ^ 2) = I_x := fun k _ ↦
      integral_sub_right_eq_self (μ := volume) (fun t : ℝ ↦ ‖f t‖ ^ 2) (k : ℝ)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let A := S.complexGenerator hS
  have hFF_point : ∀ ω : ℝ,
      ‖bochnerFourier F ω‖ ^ 2 ≤
        3 * (2 * Real.pi)⁻¹ *
          (‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2 +
            ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2 +
            (N : ℝ) ^ 2 * ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2) := by
    intro ω
    have hsum_BF : bochnerFourier F ω =
        (∑ k ∈ Finset.range N, (Complex.exp (-(ω : ℂ) * Complex.I)) ^ k) • bochnerFourier f ω := by
      have h1 : bochnerFourier F ω =
          ∑ k ∈ Finset.range N, bochnerFourier (fun t : ℝ ↦ f (t - (k : ℝ))) ω := by
        rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
        have hsmul : (fun x_1 : ℝ ↦ Complex.exp (-(⟪x_1, ω⟫_ℝ : ℂ) * Complex.I) • F x_1) =
            fun x_1 : ℝ ↦ ∑ k ∈ Finset.range N,
              Complex.exp (-(⟪x_1, ω⟫_ℝ : ℂ) * Complex.I) • f (x_1 - (k : ℝ)) := by
          ext u; simp [F, Finset.smul_sum]
        rw [hsmul, integral_finset_sum_range
          (fun k u ↦ Complex.exp (-(⟪u, ω⟫_ℝ : ℂ) * Complex.I) • f (u - (k : ℝ))) N,
          Finset.smul_sum]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [bochnerFourier_def, Module.finrank_self, Nat.cast_one]
        · intro k _
          have hgk : Integrable (fun u : ℝ ↦ f (u - (k : ℝ))) volume :=
            hf_int.comp_sub_right (k : ℝ)
          have hmeas_exp : AEStronglyMeasurable
              (fun u : ℝ ↦ Complex.exp (-(⟪u, ω⟫_ℝ : ℂ) * Complex.I)) volume :=
            (by fun_prop : Continuous fun u : ℝ ↦
              Complex.exp (-(⟪u, ω⟫_ℝ : ℂ) * Complex.I)).aestronglyMeasurable
          refine hgk.norm.mono' (hmeas_exp.smul hgk.1) (.of_forall fun u ↦ ?_)
          rw [norm_smul, Complex.norm_exp]
          simp
      rw [h1, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [bochnerFourier_sub_const, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hsum_BF, bochnerFourier_truncatedOrbit_eq S hS (hmem ω) x, smul_comm]
    set a : ℂ := Complex.exp (-(ω : ℂ) * Complex.I)
    have ha_norm : ‖a‖ = 1 := by
      dsimp [a]; rw [Complex.norm_exp]; simp
    have hR_sum :
        (∑ k ∈ Finset.range N, a ^ k) • A.resolvent ((ω : ℂ) * Complex.I) (x - a • S 1 x) =
          A.resolvent ((ω : ℂ) * Complex.I) x -
            a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x) +
            (∑ k ∈ Finset.range n, a ^ (k + 1)) •
              A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x) := by
      rw [← (A.resolvent ((ω : ℂ) * Complex.I)).map_smul,
        sum_pow_smul_sub_smul a x (S 1 x) n]
      simp [N]
    set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
    have hc_sq : c ^ 2 = (2 * Real.pi)⁻¹ := by
      dsimp [c]
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi.le]
      have hexp : (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hR_sum, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos Real.two_pi_pos _).le,
      mul_pow, hc_sq]
    set u₁ := ‖A.resolvent ((ω : ℂ) * Complex.I) x‖
    set u₂ := ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖
    set u₃ := ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖
    have hsum_norm : ‖∑ k ∈ Finset.range n, a ^ (k + 1)‖ ≤ (N : ℝ) := by
      calc ‖∑ k ∈ Finset.range n, a ^ (k + 1)‖
          ≤ ∑ k ∈ Finset.range n, ‖a ^ (k + 1)‖ := norm_sum_le _ _
        _ = (n : ℝ) := by simp [norm_pow, ha_norm]
        _ ≤ (N : ℝ) := by push_cast [N]; linarith
    have htri :
        ‖A.resolvent ((ω : ℂ) * Complex.I) x -
            a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x) +
            (∑ k ∈ Finset.range n, a ^ (k + 1)) •
              A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ≤
          u₁ + u₂ + (N : ℝ) * u₃ := by
      calc ‖A.resolvent ((ω : ℂ) * Complex.I) x -
              a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x) +
              (∑ k ∈ Finset.range n, a ^ (k + 1)) •
                A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖
          ≤ ‖A.resolvent ((ω : ℂ) * Complex.I) x -
              a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ +
            ‖(∑ k ∈ Finset.range n, a ^ (k + 1)) •
              A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ := norm_add_le _ _
        _ ≤ (u₁ + ‖a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖) +
            ‖∑ k ∈ Finset.range n, a ^ (k + 1)‖ * u₃ := by
            gcongr
            · exact norm_sub_le _ _
            · rw [norm_smul]
        _ ≤ (u₁ + u₂) + (N : ℝ) * u₃ := by
            rw [norm_smul, norm_pow, ha_norm, one_pow, one_mul]
            gcongr
    have hsq3 :
        (u₁ + u₂ + (N : ℝ) * u₃) ^ 2 ≤ 3 * (u₁ ^ 2 + u₂ ^ 2 + (N : ℝ) ^ 2 * u₃ ^ 2) := by
      have : 0 ≤ (u₁ - u₂) ^ 2 + (u₁ - (N : ℝ) * u₃) ^ 2 + (u₂ - (N : ℝ) * u₃) ^ 2 := by
        positivity
      linarith
    calc (2 * Real.pi)⁻¹ *
          ‖A.resolvent ((ω : ℂ) * Complex.I) x -
            a ^ N • A.resolvent ((ω : ℂ) * Complex.I) (S 1 x) +
            (∑ k ∈ Finset.range n, a ^ (k + 1)) •
              A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * (u₁ + u₂ + (N : ℝ) * u₃) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * (3 * (u₁ ^ 2 + u₂ ^ 2 + (N : ℝ) ^ 2 * u₃ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq3 (by positivity)
      _ = 3 * (2 * Real.pi)⁻¹ * (u₁ ^ 2 + u₂ ^ 2 + (N : ℝ) ^ 2 * u₃ ^ 2) := by ring
  obtain ⟨hint₁, hle₁⟩ := integrable_and_integral_norm_sq_resolvent_imag_le S hS hb hmem hbound x
  obtain ⟨hint₂, hle₂⟩ :=
    integrable_and_integral_norm_sq_resolvent_imag_le S hS hb hmem hbound (S 1 x)
  obtain ⟨hint₃, hle₃⟩ :=
    integrable_and_integral_norm_sq_resolvent_imag_le S hS hb hmem hbound (x - S 1 x)
  change Integrable (fun ω : ℝ ↦ ‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2) volume at hint₁
  change Integrable (fun ω : ℝ ↦ ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2) volume at hint₂
  change Integrable (fun ω : ℝ ↦ ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2) volume
    at hint₃
  have hFF_int : Integrable (fun ω : ℝ ↦ ‖bochnerFourier F ω‖ ^ 2) volume :=
    (hF_int.memLp_bochnerFourier_two hF₂).norm.integrable_sq
  have hNIx_le :
      (N : ℝ) * I_x ≤ 3 * C₀ * (‖x‖ ^ 2 + ‖S 1 x‖ ^ 2 + (N : ℝ) ^ 2 * ‖x - S 1 x‖ ^ 2) := by
    have hRHS_int : Integrable (fun ω : ℝ ↦
        3 * (2 * Real.pi)⁻¹ *
          (‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2 +
            ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2 +
            (N : ℝ) ^ 2 * ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2)) volume :=
      ((hint₁.add hint₂).add (hint₃.const_mul _)).const_mul _
    have hint_split :
        (∫ ω : ℝ,
            (‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2 +
              ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2) +
            (N : ℝ) ^ 2 * ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2) =
          (∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2) +
            (∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2) +
            (N : ℝ) ^ 2 * ∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2 := by
      have h12 := integral_add hint₁ hint₂
      have h123 := integral_add (hint₁.add hint₂) (hint₃.const_mul ((N : ℝ) ^ 2))
      dsimp [Pi.add_apply] at h12 h123
      rw [h123, h12, integral_const_mul]
    calc (N : ℝ) * I_x
        = ∫ t : ℝ, ‖F t‖ ^ 2 := hF_time.symm
      _ = ∫ ω : ℝ, ‖bochnerFourier F ω‖ ^ 2 := hpl_F.symm
      _ ≤ ∫ ω : ℝ, 3 * (2 * Real.pi)⁻¹ *
            (‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2 +
              ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2 +
              (N : ℝ) ^ 2 * ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2) :=
          integral_mono hFF_int hRHS_int hFF_point
      _ = 3 * (2 * Real.pi)⁻¹ *
            ((∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) x‖ ^ 2) +
              (∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) (S 1 x)‖ ^ 2) +
              (N : ℝ) ^ 2 * ∫ ω : ℝ, ‖A.resolvent ((ω : ℂ) * Complex.I) (x - S 1 x)‖ ^ 2) := by
          rw [integral_const_mul, hint_split]
      _ ≤ 3 * (2 * Real.pi)⁻¹ *
            ((1 + σ * K) ^ 2 * (Real.pi * M ^ 2) * ‖x‖ ^ 2 +
              (1 + σ * K) ^ 2 * (Real.pi * M ^ 2) * ‖S 1 x‖ ^ 2 +
              (N : ℝ) ^ 2 * ((1 + σ * K) ^ 2 * (Real.pi * M ^ 2) * ‖x - S 1 x‖ ^ 2)) := by
          gcongr
      _ = 3 * C₀ * (‖x‖ ^ 2 + ‖S 1 x‖ ^ 2 + (N : ℝ) ^ 2 * ‖x - S 1 x‖ ^ 2) := by
          dsimp [C₀]
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi]
  have hS1_le_Ix : ‖S 1 x‖ ^ 2 ≤ M₁ ^ 2 * I_x := by
    have hIoc_eq : I_x = ∫ t in Set.Ioc (0 : ℝ) 1, ‖S.realOperator t x‖ ^ 2 := by
      dsimp [I_x, f]
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
    rw [hIoc_eq]
    have hIoc_int : IntegrableOn (fun t : ℝ ↦ ‖S.realOperator t x‖ ^ 2) (Set.Ioc (0 : ℝ) 1) :=
      (((S.continuous_realOperator_apply x).norm.pow 2).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hpoint : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖S 1 x‖ ^ 2 ≤ M₁ ^ 2 * ‖S.realOperator t x‖ ^ 2 := by
      intro t ht
      have h1 : S 1 x = S.realOperator (1 - t) (S.realOperator t x) := by
        rw [← S.realOperator_add_apply (1 - t) t (sub_nonneg.mpr ht.2) ht.1.le, sub_add_cancel,
          ← NNReal.coe_one, S.realOperator_coe]
      have hle : ‖S 1 x‖ ≤ M₁ * ‖S.realOperator t x‖ := by
        rw [h1]
        exact ((S.realOperator (1 - t)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right
            (hS_le_M₁ (1 - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩) (norm_nonneg _))
      calc ‖S 1 x‖ ^ 2 ≤ (M₁ * ‖S.realOperator t x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = M₁ ^ 2 * ‖S.realOperator t x‖ ^ 2 := mul_pow _ _ 2
    have hconst : (∫ _t in Set.Ioc (0 : ℝ) 1, ‖S 1 x‖ ^ 2) = ‖S 1 x‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_mul]
    rw [← hconst, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hIoc_int.const_mul _) measurableSet_Ioc hpoint
  have hx_le_S1 : ‖x‖ ^ 2 ≤ 2 * ‖S 1 x‖ ^ 2 + 2 * ‖x - S 1 x‖ ^ 2 := by
    have htri : ‖x‖ ≤ ‖S 1 x‖ + ‖x - S 1 x‖ := by
      calc ‖x‖ = ‖S 1 x + (x - S 1 x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖S 1 x‖ + ‖x - S 1 x‖ := norm_add_le _ _
    have hsq : (‖S 1 x‖ + ‖x - S 1 x‖) ^ 2 ≤ 2 * ‖S 1 x‖ ^ 2 + 2 * ‖x - S 1 x‖ ^ 2 := by
      have : 0 ≤ (‖S 1 x‖ - ‖x - S 1 x‖) ^ 2 := sq_nonneg _
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hIx_le : I_x ≤ D * ‖x - S 1 x‖ ^ 2 := by
    have hsum_x :
        ‖x‖ ^ 2 + ‖S 1 x‖ ^ 2 + (N : ℝ) ^ 2 * ‖x - S 1 x‖ ^ 2 ≤
          3 * (M₁ ^ 2 * I_x) + ((N : ℝ) ^ 2 + 2) * ‖x - S 1 x‖ ^ 2 := by
      linarith [hx_le_S1, hS1_le_Ix]
    have hcomb : (N : ℝ) * I_x ≤ 9 * C₀ * M₁ ^ 2 * I_x + D * ‖x - S 1 x‖ ^ 2 := by
      calc (N : ℝ) * I_x
          ≤ 3 * C₀ * (‖x‖ ^ 2 + ‖S 1 x‖ ^ 2 + (N : ℝ) ^ 2 * ‖x - S 1 x‖ ^ 2) := hNIx_le
        _ ≤ 3 * C₀ * (3 * (M₁ ^ 2 * I_x) + ((N : ℝ) ^ 2 + 2) * ‖x - S 1 x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_x (by positivity)
        _ = 9 * C₀ * M₁ ^ 2 * I_x + D * ‖x - S 1 x‖ ^ 2 := by dsimp [D]; ring
    have h1_le : 1 * I_x ≤ ((N : ℝ) - 9 * C₀ * M₁ ^ 2) * I_x :=
      mul_le_mul_of_nonneg_right (by linarith [hN_ge]) hIx_nonneg
    linarith
  have hx_sq_le : ‖x‖ ^ 2 ≤ B * ‖x - S 1 x‖ ^ 2 := by
    have hM₁_Ix : M₁ ^ 2 * I_x ≤ M₁ ^ 2 * (D * ‖x - S 1 x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hIx_le (sq_nonneg M₁)
    dsimp [B]
    linarith [hx_le_S1, hS1_le_Ix, hM₁_Ix]
  have hsqrt_le : ‖x‖ ≤ Real.sqrt B * ‖x - S 1 x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (x - S 1 x)),
      ← Real.sqrt_mul hB_pos.le]
    exact Real.sqrt_le_sqrt hx_sq_le
  rw [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hB_pos)]
  exact hsqrt_le

/-- If `i ℝ ⊆ ρ(A)` and `‖R(i ω, A)‖ ≤ K` for all `ω : ℝ`, then `1 - S(1)` is invertible in
`H →L[ℂ] H`. -/
private lemma isUnit_one_sub_complexLinearOperator_one_of_resolvent_bounded_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {K : ℝ} (hK : 0 ≤ K)
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    IsUnit (1 - S.complexLinearOperator hS 1) := by
  obtain ⟨c₁, hc₁, hlow₁⟩ :=
    exists_pos_lower_bound_one_sub_complexLinearOperator_one S hS hK hmem hbound
  let S_adj := S.complexHilbertAdjoint hS
  have hS_adj : S_adj.IsComplexLinear := S.isComplexLinear_complexHilbertAdjoint hS
  have hstar_imag : ∀ ω : ℝ, star ((ω : ℂ) * Complex.I) = ((-ω : ℝ) : ℂ) * Complex.I := fun ω ↦ by
    simp
  have hmem_adj :
      ∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S_adj.complexGenerator hS_adj) := by
    intro ω
    rw [S.complexGenerator_complexHilbertAdjoint hS,
      S.mem_resolventSet_adjoint_complexGenerator_iff hS, hstar_imag]
    exact hmem (-ω)
  have hbound_adj :
      ∀ ω : ℝ,
        ‖LinearPMap.resolvent (S_adj.complexGenerator hS_adj) ((ω : ℂ) * Complex.I)‖ ≤ K := by
    intro ω
    have hmem_neg : star ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS) :=
      hstar_imag ω ▸ hmem (-ω)
    have hnorm_eq :
        ‖LinearPMap.resolvent (S_adj.complexGenerator hS_adj) ((ω : ℂ) * Complex.I)‖ =
          ‖LinearPMap.resolvent ((S.complexGenerator hS)†) ((ω : ℂ) * Complex.I)‖ := by
      rw [S.complexGenerator_complexHilbertAdjoint hS]
    rw [hnorm_eq, S.norm_resolvent_adjoint_complexGenerator hS hmem_neg, hstar_imag]
    exact hbound (-ω)
  obtain ⟨c₂, hc₂, hlow₂⟩ :=
    exists_pos_lower_bound_one_sub_complexLinearOperator_one S_adj hS_adj hK hmem_adj hbound_adj
  set c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min hc₁ hc₂
  refine isUnit_of_lower_bound_and_adjoint_lower_bound
    (1 - S.complexLinearOperator hS 1) hc_pos (fun x ↦ ?_) (fun y ↦ ?_)
  · simp only [sub_apply, one_apply_eq_self, S.complexLinearOperator_apply hS]
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (norm_nonneg x)).trans (hlow₁ x)
  · rw [map_sub, ContinuousLinearMap.adjoint_one,
      ← S.complexLinearOperator_complexHilbertAdjoint hS 1]
    simp only [sub_apply, one_apply_eq_self,
      (S.complexHilbertAdjoint hS).complexLinearOperator_apply]
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (norm_nonneg y)).trans (hlow₂ y)

/-- **Engel–Nagel Theorem V.1.18 (Prüss's Hilbert-space hyperbolicity theorem,
`main.tex:766-775`)**: if a complex-linear $C_0$-semigroup `S` on a complex Hilbert space `H` has
imaginary axis in the resolvent set of its generator `A` (`i ℝ ⊆ ρ(A)`) and uniformly bounded
resolvent along `i ℝ` (`sup_{ω ∈ ℝ} ‖R(i ω, A)‖ < ∞`), then `S` is hyperbolic
(`IsHyperbolicSemigroup S hS`). -/
theorem isHyperbolicSemigroup_of_resolvent_bounded_imag
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {K : ℝ}
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    IsHyperbolicSemigroup S hS := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbound 0)
  rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy,
    S.hasExponentialDichotomy_iff_sphere_subset_resolventSet hS]
  intro μ hμ
  rw [mem_sphere_zero_iff_norm] at hμ
  set θ : ℝ := Complex.arg μ
  have hμ_exp : Complex.exp ((θ : ℂ) * Complex.I) = μ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I μ
    rwa [hμ, Complex.ofReal_one, one_mul] at h1
  have hμ_inv_exp : Complex.exp (-(θ * (1 : ℝ)) * Complex.I) = μ⁻¹ := by
    have harg : -(θ * (1 : ℝ)) * Complex.I = -((θ : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_neg, hμ_exp]
  let S_θ := S.phaseShift hS θ
  have hS_θ : S_θ.IsComplexLinear := hS.phaseShift θ
  have hmem_θ :
      ∀ ω : ℝ,
        ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S_θ.complexGenerator hS_θ) := by
    intro ω
    rw [S.complexGenerator_phaseShift hS θ, TauCeti.LinearPMap.mem_resolventSet_subScalar_iff]
    have heq : (ω : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((ω + θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]
    exact hmem (ω + θ)
  have hbound_θ :
      ∀ ω : ℝ,
        ‖LinearPMap.resolvent (S_θ.complexGenerator hS_θ) ((ω : ℂ) * Complex.I)‖ ≤ K := by
    intro ω
    have hmem_add :
        (ω : ℂ) * Complex.I + (θ : ℂ) * Complex.I ∈
          LinearPMap.resolventSet (S.complexGenerator hS) := by
      have heq : (ω : ℂ) * Complex.I + (θ : ℂ) * Complex.I = ((ω + θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq]
      exact hmem (ω + θ)
    have hres_eq :
        LinearPMap.resolvent (S_θ.complexGenerator hS_θ) ((ω : ℂ) * Complex.I) =
          LinearPMap.resolvent (S.complexGenerator hS)
            (((ω + θ : ℝ) : ℂ) * Complex.I) := by
      rw [S.complexGenerator_phaseShift hS θ,
        TauCeti.LinearPMap.resolvent_subScalar hmem_add]
      congr 1; push_cast; ring
    rw [hres_eq]
    exact hbound (ω + θ)
  have hu_θ := isUnit_one_sub_complexLinearOperator_one_of_resolvent_bounded_imag
    S_θ hS_θ hK hmem_θ hbound_θ
  have hTθ_eq : S_θ.complexLinearOperator hS_θ 1 = μ⁻¹ • S.complexLinearOperator hS 1 := by
    ext x
    rw [S_θ.complexLinearOperator_apply hS_θ, S.phaseShift_apply_apply hS θ 1,
      NNReal.coe_one, hμ_inv_exp, smul_apply, S.complexLinearOperator_apply hS]
  rw [hTθ_eq] at hu_θ
  have hμ_ne : μ ≠ 0 := by intro h0; rw [h0, norm_zero] at hμ; norm_num at hμ
  have hu_μ : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ) :=
    (IsUnit.mk0 μ hμ_ne).map (algebraMap ℂ (H →L[ℂ] H))
  have hprod :
      algebraMap ℂ (H →L[ℂ] H) μ * (1 - μ⁻¹ • S.complexLinearOperator hS 1) =
        algebraMap ℂ (H →L[ℂ] H) μ - S.complexLinearOperator hS 1 := by
    ext x
    simp only [mul_apply_eq_comp, sub_apply, smul_apply, Algebra.algebraMap_eq_smul_one,
      one_apply_eq_self]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
  change IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - S.complexLinearOperator hS 1)
  rw [← hprod]
  exact hu_μ.mul hu_θ

/-- **Corollary 1 (`\label{corina}`, `main.tex:764-776`)**: if the Cauchy problem $\dot{u} = Au$ in
a complex Hilbert space `H` satisfies $\sigma(A) \cap (i\mathbb{R}) = \emptyset$ and
$\sup_{\lambda \in i\mathbb{R}} \|(\lambda I - A)^{-1}\| < \infty$, then it has the L-shadowing
property. -/
theorem corollary_corina
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {K : ℝ}
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    CauchyHasLShadowing S :=
  cauchyHasLShadowing_of_isHyperbolicSemigroup
    (isHyperbolicSemigroup_of_resolvent_bounded_imag S hS hmem hbound)

/-- **Corollary 1 (shadowing companion, `main.tex:760-776`)**: under the hypotheses of Corollary
`\label{corina}`, the Cauchy problem also has the shadowing property. -/
theorem corollary_corina_shadowing
    (S : StronglyContinuousSemigroup H) (hS : S.IsComplexLinear)
    {K : ℝ}
    (hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet (S.complexGenerator hS))
    (hbound : ∀ ω : ℝ,
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * Complex.I)‖ ≤ K) :
    CauchyHasShadowing S :=
  cauchyHasShadowing_of_isHyperbolicSemigroup
    (isHyperbolicSemigroup_of_resolvent_bounded_imag S hS hmem hbound)

end CorollaryCorina

/-! ### Section 4.2: Nonwandering points and Proposition 1 -/

section NonwanderingAndPropositionCalor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A point `x : X` is a **nonwandering point** of the Cauchy problem generated by `S`
(`main.tex:779-781`) if for every neighborhood `U ∈ 𝓝 x` and every `R > 0`, there exist `y ∈ U`
and `t ≥ R` such that `S.realOperator t y ∈ U`. -/
def IsNonwanderingPoint (S : StronglyContinuousSemigroup X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∀ R : ℝ, 0 < R → ∃ y ∈ U, ∃ t : ℝ, R ≤ t ∧ S.realOperator t y ∈ U

theorem isNonwanderingPoint_def (S : StronglyContinuousSemigroup X) (x : X) :
    IsNonwanderingPoint S x =
      (∀ U ∈ 𝓝 x, ∀ R : ℝ, 0 < R → ∃ y ∈ U, ∃ t : ℝ, R ≤ t ∧ S.realOperator t y ∈ U) := by rfl

@[simp, grind =]
theorem isNonwanderingPoint_iff {S : StronglyContinuousSemigroup X} {x : X} :
    IsNonwanderingPoint S x ↔
      ∀ U ∈ 𝓝 x, ∀ R : ℝ, 0 < R → ∃ y ∈ U, ∃ t : ℝ, R ≤ t ∧ S.realOperator t y ∈ U := by
  rw [isNonwanderingPoint_def]

/-- Metric-ball characterization of `IsNonwanderingPoint` (`main.tex:793`). -/
theorem isNonwanderingPoint_iff_metric (S : StronglyContinuousSemigroup X) (x : X) :
    IsNonwanderingPoint S x ↔
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
        ∃ y : X, ‖y - x‖ < ε ∧ ∃ t : ℝ, R ≤ t ∧ ‖S.realOperator t y - x‖ < ε := by
  rw [isNonwanderingPoint_iff]
  refine ⟨fun h ε hε R hR ↦ ?_, fun h U hU R hR ↦ ?_⟩
  · obtain ⟨y, hy, t, ht, hSy⟩ := h (Metric.ball x ε) (Metric.ball_mem_nhds x hε) R hR
    rw [Metric.mem_ball, dist_eq_norm] at hy hSy; exact ⟨y, hy, t, ht, hSy⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨y, hy, t, ht, hSy⟩ := h ε hε R hR
    refine ⟨y, hball ?_, t, ht, hball ?_⟩ <;> rwa [Metric.mem_ball, dist_eq_norm]

/-- The origin `0 : X` is always a nonwandering point of any $C_0$-semigroup `S`
(`main.tex:789`). -/
theorem isNonwanderingPoint_zero (S : StronglyContinuousSemigroup X) :
    IsNonwanderingPoint S 0 := by
  rw [isNonwanderingPoint_iff_metric]
  intro ε hε R _
  refine ⟨0, by simpa using hε, R, le_rfl, ?_⟩
  rw [ContinuousLinearMap.map_zero, sub_self, norm_zero]; exact hε

theorem IsReparametrization.tendsto_atTop {h : ℝ → ℝ} (hh : IsReparametrization h) :
    Tendsto h atTop atTop := by
  rw [isReparametrization_iff] at hh; rw [tendsto_atTop_atTop]
  intro b
  set b₀ : ℝ := max b 0
  have hb₀ : b₀ ∈ Set.Ici (0 : ℝ) := le_max_right b 0
  obtain ⟨t₀, ht₀, ht₀_eq⟩ := hh.2.2.surjOn hb₀
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hle : h t₀ ≤ h t := hh.2.1.monotoneOn ht₀ (ht₀.trans ht) ht
  linarith [le_max_left b 0]

/-- Every nonwandering point of a hyperbolic complex-linear $C_0$-semigroup on a complex Banach
space vanishes (`main.tex:789-827`). -/
theorem eq_zero_of_isNonwanderingPoint_of_isHyperbolicSemigroup
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) {x : Z} (hnw : IsNonwanderingPoint S x) :
    x = 0 := by
  by_contra hx_ne
  have hε_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  set ε : ℝ := ‖x‖
  have hSh : CauchyHasShadowing S := cauchyHasShadowing_of_isHyperbolicSemigroup hHyp
  rw [cauchyHasShadowing_iff, hasShadowing_iff] at hSh
  obtain ⟨δ, hδ, R, hR, htr⟩ := hSh (ε / 2) (half_pos hε_pos)
  set η : ℝ := min (δ / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hε_pos)
  obtain ⟨x₀, hx₀_dist, t_star, ht_star, hSt_dist⟩ :=
    (isNonwanderingPoint_iff_metric S x).mp hnw η hη_pos R hR
  have ht_star_pos : 0 < t_star := hR.trans_le ht_star
  have hjump : ‖S.realOperator t_star x₀ - x₀‖ < δ := by
    calc ‖S.realOperator t_star x₀ - x₀‖
        = ‖(S.realOperator t_star x₀ - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖S.realOperator t_star x₀ - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = ‖S.realOperator t_star x₀ - x‖ + ‖x₀ - x‖ := by rw [norm_sub_rev x x₀]
      _ < η + η := add_lt_add hSt_dist hx₀_dist
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = δ := add_halves δ
  have hpo : IsPseudoOrbit (semigroupSemiflow S) δ R (fun _ ↦ x₀) (fun _ ↦ t_star) := by
    rw [isPseudoOrbit_iff]
    refine fun _ ↦ ⟨ht_star, ?_⟩
    rw [dist_eq_norm, semigroupSemiflow_apply]
    exact hjump
  obtain ⟨y, h, hh, hbound⟩ := htr (fun _ ↦ x₀) (fun _ ↦ t_star) hpo
  obtain ⟨ω₀, M₀, hb₀⟩ := S.existsGrowthBound
  set K_x : ℝ := M₀ * Real.exp (max ω₀ 0 * t_star) * ‖x₀‖
  have hKx_nonneg : 0 ≤ K_x := by
    dsimp [K_x]
    have := hb₀.one_le
    positivity
  have hpt_bound : ∀ τ : ℝ, 0 ≤ τ →
      ‖pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star) τ‖ ≤ K_x := by
    intro τ hτ
    rw [pseudoTrajectory_def, semigroupSemiflow_apply]
    set i := stepIndex (fun _ ↦ t_star) τ
    have h1 : accumTime (fun _ ↦ t_star) i ≤ τ := accumTime_stepIndex_le _ hτ
    have h2 : τ < accumTime (fun _ ↦ t_star) (i + 1) :=
      lt_accumTime_stepIndex_succ ht_star_pos (fun _ ↦ le_rfl) τ
    rw [accumTime_succ] at h2
    have hdiff_nn : 0 ≤ τ - accumTime (fun _ ↦ t_star) i := sub_nonneg.mpr h1
    have hdiff_le : τ - accumTime (fun _ ↦ t_star) i ≤ t_star := by linarith
    exact ((S.realOperator _).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right
        (hb₀.norm_le_mul_exp_max_zero_mul_of_le hdiff_nn hdiff_le) (norm_nonneg x₀))
  set K_y : ℝ := K_x + ε / 2
  have hKy_nonneg : 0 ≤ K_y := by dsimp [K_y]; positivity
  have hy_orb_bound : ∀ s : ℝ≥0, ‖S s y‖ ≤ K_y := by
    intro s
    have hs_mem : (s : ℝ) ∈ Set.Ici (0 : ℝ) := s.coe_nonneg
    obtain ⟨τ, hτ, hτ_eq⟩ := (isReparametrization_iff.mp hh).2.2.surjOn hs_mem
    have hsh := hbound τ hτ
    rw [dist_eq_norm, semigroupSemiflow_apply, hτ_eq, S.realOperator_coe] at hsh
    calc ‖S s y‖
        = ‖(S s y - pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star) τ) +
            pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star) τ‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖S s y - pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star) τ‖ +
            ‖pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star) τ‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + K_x := add_le_add hsh.le (hpt_bound τ hτ)
      _ = K_y := by dsimp [K_y]; ring
  have hdich : S.HasExponentialDichotomy hS := by
    have hHyp' := hHyp
    rwa [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp'
  obtain ⟨P, hP, N, hN_pos, α, hα_pos, hcomm, hstab, hunstab⟩ := hdich
  let yN : LinearMap.ker P.toLinearMap :=
    ⟨(1 - P) y, by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, map_sub]
      have hPP := DFunLike.congr_fun hP.eq y
      simp only [mul_apply_eq_comp] at hPP
      rw [hPP, sub_self]⟩
  have hyN_decay : ∀ s : ℝ≥0, ‖(yN : Z)‖ ≤ N * ‖1 - P‖ * K_y * Real.exp (-α * (s : ℝ)) := by
    intro s
    obtain ⟨es, hes_apply, hes_symm⟩ := hunstab s
    have hes_yN : (es yN : Z) = (1 - P) (S s y) := by
      rw [hes_apply yN]
      change S s ((1 - P) y) = (1 - P) (S s y)
      have hc := DFunLike.congr_fun (hcomm s) y
      simp only [mul_apply_eq_comp, S.complexLinearOperator_apply hS] at hc
      rw [sub_apply, one_apply_eq_self, map_sub, sub_apply, one_apply_eq_self, hc]
    have hnorm_es : ‖es yN‖ ≤ ‖1 - P‖ * K_y := by
      rw [← Submodule.norm_coe (es yN), hes_yN]
      exact ((1 - P).le_opNorm (S s y)).trans
        (mul_le_mul_of_nonneg_left (hy_orb_bound s) (norm_nonneg (1 - P)))
    have hsymm := hes_symm (es yN)
    rw [es.symm_apply_apply] at hsymm
    calc ‖(yN : Z)‖ = ‖yN‖ := (Submodule.norm_coe yN).symm
      _ ≤ N * Real.exp (-α * (s : ℝ)) * ‖es yN‖ := hsymm
      _ ≤ N * Real.exp (-α * (s : ℝ)) * (‖1 - P‖ * K_y) :=
          mul_le_mul_of_nonneg_left hnorm_es (by positivity)
      _ = N * ‖1 - P‖ * K_y * Real.exp (-α * (s : ℝ)) := by ring
  have hyN_zero : (yN : Z) = 0 := by
    have htend : Tendsto (fun n : ℕ ↦ N * ‖1 - P‖ * K_y * Real.exp (-α * (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using
        ((Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos)
            tendsto_natCast_atTop_atTop)).const_mul (N * ‖1 - P‖ * K_y))
    have hle0 : ‖(yN : Z)‖ ≤ 0 :=
      ge_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦ hyN_decay (n : ℝ≥0))
    exact norm_le_zero_iff.mp hle0
  have hy_mem_range : y ∈ LinearMap.range P.toLinearMap := by
    refine ⟨y, ?_⟩
    have h1 : y - P y = 0 := by
      simpa [yN, sub_apply, one_apply_eq_self] using hyN_zero
    exact sub_eq_zero.mp h1 |>.symm
  have hy_real_decay : ∀ s : ℝ, 0 ≤ s →
      ‖S.realOperator s y‖ ≤ N * Real.exp (-α * s) * ‖y‖ := by
    intro s hs
    have h1 := hstab s.toNNReal ⟨y, hy_mem_range⟩
    rw [Real.coe_toNNReal s hs, ← S.realOperator_def] at h1
    exact h1
  have hx₀_le : ‖x₀‖ ≤ ε / 2 := by
    have hacc_tend : Tendsto (accumTime (fun _ ↦ t_star)) atTop atTop := by
      refine tendsto_atTop_mono (fun i ↦ mul_le_accumTime (fun _ ↦ le_rfl) i) ?_
      exact Tendsto.atTop_mul_const ht_star_pos tendsto_natCast_atTop_atTop
    have hh_acc_tend : Tendsto (fun i : ℕ ↦ h (accumTime (fun _ ↦ t_star) i)) atTop atTop :=
      hh.tendsto_atTop.comp hacc_tend
    have hdec_tend :
        Tendsto (fun i : ℕ ↦
            N * Real.exp (-α * h (accumTime (fun _ ↦ t_star) i)) * ‖y‖ + ε / 2)
          atTop (𝓝 (0 + ε / 2)) := by
      refine Tendsto.add_const (ε / 2) ?_
      have hexp : Tendsto (fun i : ℕ ↦ Real.exp (-α * h (accumTime (fun _ ↦ t_star) i)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos) hh_acc_tend)
      simpa using (hexp.const_mul N).mul_const ‖y‖
    rw [zero_add] at hdec_tend
    refine ge_of_tendsto hdec_tend (Eventually.of_forall fun i : ℕ ↦ ?_)
    have hτ_nn : 0 ≤ accumTime (fun _ ↦ t_star) i :=
      accumTime_nonneg ht_star_pos.le (fun _ ↦ le_rfl) i
    have hh_nn : 0 ≤ h (accumTime (fun _ ↦ t_star) i) := hh.nonneg hτ_nn
    have hpt_i :
        pseudoTrajectory (semigroupSemiflow S) (fun _ ↦ x₀) (fun _ ↦ t_star)
          (accumTime (fun _ ↦ t_star) i) = x₀ :=
      pseudoTrajectory_accumTime (isSemiflow_semigroupSemiflow S).map_zero
        (fun _ ↦ x₀) ht_star_pos (fun _ ↦ le_rfl) i
    have hsh_i := hbound (accumTime (fun _ ↦ t_star) i) hτ_nn
    rw [hpt_i, dist_eq_norm, semigroupSemiflow_apply] at hsh_i
    calc ‖x₀‖
        = ‖S.realOperator (h (accumTime (fun _ ↦ t_star) i)) y -
            (S.realOperator (h (accumTime (fun _ ↦ t_star) i)) y - x₀)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖S.realOperator (h (accumTime (fun _ ↦ t_star) i)) y‖ +
            ‖S.realOperator (h (accumTime (fun _ ↦ t_star) i)) y - x₀‖ := norm_sub_le _ _
      _ ≤ N * Real.exp (-α * h (accumTime (fun _ ↦ t_star) i)) * ‖y‖ + ε / 2 :=
          add_le_add (hy_real_decay _ hh_nn) hsh_i.le
  have hlt_self : ‖x‖ < ε := by
    have hη_le : η + ε / 2 ≤ ε / 2 + ε / 2 := by
      gcongr
      exact min_le_right _ _
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ = ‖x₀ - x‖ + ‖x₀‖ := by rw [norm_sub_rev x x₀]
      _ < η + ε / 2 := add_lt_add_of_lt_of_le hx₀_dist hx₀_le
      _ ≤ ε / 2 + ε / 2 := hη_le
      _ = ε := add_halves ε
  exact hlt_self.ne rfl

/-- **Proposition 1 (`\label{calor}`, `main.tex:783-828`)**: if the Cauchy problem $\dot{u} = Au$
is hyperbolic, then $0$ is the only nonwandering point of the problem. -/
theorem proposition_calor
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    {x : Z | IsNonwanderingPoint S x} = {0} := by
  ext x
  change IsNonwanderingPoint S x ↔ x = 0
  exact ⟨eq_zero_of_isNonwanderingPoint_of_isHyperbolicSemigroup hHyp,
    fun hx ↦ hx.symm ▸ isNonwanderingPoint_zero S⟩

end NonwanderingAndPropositionCalor

/-! ### Section 4.3: Chains, chain recurrence, Proposition 2, and hypercyclicity -/

section ChainRecurrenceAndPropositionPoco

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite sequence `(x_i, t_i)_{i=0}^k` (`k ≥ 1`) is a **`(δ, R)`-chain** for the Cauchy problem
generated by `S` (`main.tex:830-832`) if `t_i ≥ R` and `‖S(t_i) x_i - x_{i+1}‖ < δ` for all
`0 ≤ i < k`. -/
def IsChain (S : StronglyContinuousSemigroup X) (δ R : ℝ) (k : ℕ)
    (x : ℕ → X) (t : ℕ → ℝ) : Prop :=
  1 ≤ k ∧ ∀ i < k, R ≤ t i ∧ ‖S.realOperator (t i) (x i) - x (i + 1)‖ < δ

theorem isChain_def (S : StronglyContinuousSemigroup X) (δ R : ℝ) (k : ℕ)
    (x : ℕ → X) (t : ℕ → ℝ) :
    IsChain S δ R k x t =
      (1 ≤ k ∧ ∀ i < k, R ≤ t i ∧ ‖S.realOperator (t i) (x i) - x (i + 1)‖ < δ) := by rfl

@[simp, grind =]
theorem isChain_iff {S : StronglyContinuousSemigroup X} {δ R : ℝ} {k : ℕ}
    {x : ℕ → X} {t : ℕ → ℝ} :
    IsChain S δ R k x t ↔
      1 ≤ k ∧ ∀ i < k, R ≤ t i ∧ ‖S.realOperator (t i) (x i) - x (i + 1)‖ < δ := by
  rw [isChain_def]

/-- Existence of a `(δ, R)`-chain from `a` to `b` (`main.tex:831-832`). -/
def HasChain (S : StronglyContinuousSemigroup X) (δ R : ℝ) (a b : X) : Prop :=
  ∃ (k : ℕ) (x : ℕ → X) (t : ℕ → ℝ), IsChain S δ R k x t ∧ x 0 = a ∧ x k = b

theorem hasChain_def (S : StronglyContinuousSemigroup X) (δ R : ℝ) (a b : X) :
    HasChain S δ R a b =
      (∃ (k : ℕ) (x : ℕ → X) (t : ℕ → ℝ), IsChain S δ R k x t ∧ x 0 = a ∧ x k = b) := by rfl

@[simp, grind =]
theorem hasChain_iff {S : StronglyContinuousSemigroup X} {δ R : ℝ} {a b : X} :
    HasChain S δ R a b ↔
      ∃ (k : ℕ) (x : ℕ → X) (t : ℕ → ℝ), IsChain S δ R k x t ∧ x 0 = a ∧ x k = b := by
  rw [hasChain_def]

/-- Two points `a, b : X` are **`(δ, R)`-related** (`main.tex:833-834`) if there are `(δ, R)`-chains
from `a` to `b` and from `b` back to `a`. -/
def IsChainRelated (S : StronglyContinuousSemigroup X) (δ R : ℝ) (a b : X) : Prop :=
  HasChain S δ R a b ∧ HasChain S δ R b a

theorem isChainRelated_def (S : StronglyContinuousSemigroup X) (δ R : ℝ) (a b : X) :
    IsChainRelated S δ R a b = (HasChain S δ R a b ∧ HasChain S δ R b a) := by rfl

@[simp, grind =]
theorem isChainRelated_iff {S : StronglyContinuousSemigroup X} {δ R : ℝ} {a b : X} :
    IsChainRelated S δ R a b ↔ HasChain S δ R a b ∧ HasChain S δ R b a := by
  rw [isChainRelated_def]

/-- The chain equivalence relation `a ~ b` (`main.tex:835`): `a` is `(δ, R)`-related to `b` for all
`δ, R > 0`. -/
def IsChainEquivalent (S : StronglyContinuousSemigroup X) (a b : X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → IsChainRelated S δ R a b

theorem isChainEquivalent_def (S : StronglyContinuousSemigroup X) (a b : X) :
    IsChainEquivalent S a b =
      (∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → IsChainRelated S δ R a b) := by rfl

@[simp, grind =]
theorem isChainEquivalent_iff {S : StronglyContinuousSemigroup X} {a b : X} :
    IsChainEquivalent S a b ↔
      ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → IsChainRelated S δ R a b := by
  rw [isChainEquivalent_def]

/-- A point `x : X` belongs to the **chain recurrent set** of `S` (`main.tex:836`) if `x ~ x`. -/
def IsChainRecurrentPoint (S : StronglyContinuousSemigroup X) (x : X) : Prop :=
  IsChainEquivalent S x x

theorem isChainRecurrentPoint_def (S : StronglyContinuousSemigroup X) (x : X) :
    IsChainRecurrentPoint S x = IsChainEquivalent S x x := by rfl

@[simp, grind =]
theorem isChainRecurrentPoint_iff {S : StronglyContinuousSemigroup X} {x : X} :
    IsChainRecurrentPoint S x ↔
      ∀ δ : ℝ, 0 < δ → ∀ R : ℝ, 0 < R → HasChain S δ R x x := by
  rw [isChainRecurrentPoint_def, isChainEquivalent_iff]; simp [isChainRelated_iff]

/-- The origin `0 : X` is always a chain recurrent point of any $C_0$-semigroup `S`. -/
theorem isChainRecurrentPoint_zero (S : StronglyContinuousSemigroup X) :
    IsChainRecurrentPoint S 0 := by
  rw [isChainRecurrentPoint_iff]
  intro δ hδ R _
  refine ⟨1, fun _ ↦ 0, fun _ ↦ R, ?_, rfl, rfl⟩
  rw [isChain_iff]
  refine ⟨le_rfl, fun _ _ ↦ ⟨le_rfl, ?_⟩⟩
  rw [ContinuousLinearMap.map_zero, sub_self, norm_zero]; exact hδ

/-- Every nonwandering point of `S` is chain recurrent. -/
theorem isChainRecurrentPoint_of_isNonwanderingPoint [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {x : X} (hnw : IsNonwanderingPoint S x) :
    IsChainRecurrentPoint S x := by
  rw [isChainRecurrentPoint_iff]
  intro δ hδ R hR
  obtain ⟨ω₀, M₀, hb₀⟩ := S.existsGrowthBound
  set M_R : ℝ := M₀ * Real.exp (max ω₀ 0 * R)
  have hMR_pos : 0 < M_R := by dsimp [M_R]; have := hb₀.one_le; positivity
  have hSR_norm : ‖S.realOperator R‖ ≤ M_R :=
    hb₀.norm_le_mul_exp_max_zero_mul_of_le hR.le le_rfl
  set η : ℝ := min (δ / 2) (δ / (2 * M_R))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (div_pos hδ (by positivity))
  obtain ⟨y, hy, t, ht, hSy⟩ :=
    (isNonwanderingPoint_iff_metric S x).mp hnw η hη_pos (2 * R) (by linarith)
  refine ⟨2, fun i ↦ if i = 1 then S.realOperator R y else x,
    fun i ↦ if i = 1 then t - R else R, ?_, by simp, by simp⟩
  rw [isChain_iff]
  refine ⟨by norm_num, fun i hi ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
  · have hi_eq : i = 0 := Nat.lt_one_iff.mp hi0
    subst hi_eq
    simp only [zero_ne_one, ↓reduceIte, zero_add]
    refine ⟨le_rfl, ?_⟩
    rw [norm_sub_rev, ← map_sub]
    calc ‖S.realOperator R (y - x)‖
        ≤ ‖S.realOperator R‖ * ‖y - x‖ := (S.realOperator R).le_opNorm (y - x)
      _ ≤ M_R * ‖y - x‖ := mul_le_mul_of_nonneg_right hSR_norm (norm_nonneg _)
      _ < M_R * η := mul_lt_mul_of_pos_left hy hMR_pos
      _ ≤ M_R * (δ / (2 * M_R)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hMR_pos.le
      _ = δ / 2 := by field_simp [hMR_pos.ne']
      _ < δ := half_lt_self hδ
  · simp only [↓reduceIte, show (1 + 1 : ℕ) ≠ 1 by norm_num]
    refine ⟨by linarith, ?_⟩
    rw [← S.realOperator_add_apply (t - R) R (by linarith) hR.le, sub_add_cancel]
    exact hSy.trans_le ((min_le_left _ _).trans (half_le_self hδ.le))

/-- From a chain-recurrent point `x`, concatenating `(δ / (m + 1), R)`-chains from `x` to `x` for
`m = 0, 1, 2, ...` yields an infinite `(δ, R)`-pseudo-orbit `(z_i, t_i)` whose jump errors tend to
`0` and which returns to `x` at the cumulative block indices `K m ≥ m` (`K 0 = 0`). -/
private lemma exists_pseudoOrbit_of_isChainRecurrentPoint
    {S : StronglyContinuousSemigroup X} {x : X} (hcr : IsChainRecurrentPoint S x)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ (z : ℕ → X) (t : ℕ → ℝ) (K : ℕ → ℕ),
      IsPseudoOrbit (semigroupSemiflow S) δ R z t ∧
        Tendsto (fun i : ℕ ↦ dist (semigroupSemiflow S (t i) (z i)) (z (i + 1))) atTop (𝓝 0) ∧
        K 0 = 0 ∧ (∀ m : ℕ, m ≤ K m) ∧ ∀ m : ℕ, z (K m) = x := by
  have hchain : ∀ m : ℕ, HasChain S (δ / ((m : ℝ) + 1)) R x x := fun m ↦
    (isChainRecurrentPoint_iff.mp hcr) (δ / ((m : ℝ) + 1)) (div_pos hδ (by positivity)) R hR
  choose k c τ hc h0 hk using hchain
  let L : ℕ → ℝ := fun m ↦ (k m : ℝ)
  have hL_ge : ∀ m : ℕ, (1 : ℝ) ≤ L m := fun m ↦ Nat.one_le_cast.mpr (isChain_iff.mp (hc m)).1
  let K : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, k j
  have hK_coe : ∀ m : ℕ, (K m : ℝ) = accumTime L m := fun m ↦ by simp [K, accumTime_def, L]
  have hK_zero : K 0 = 0 := by simp [K]
  have hK_ge : ∀ m : ℕ, m ≤ K m := fun m ↦ by
    have h1 : (m : ℝ) * 1 ≤ accumTime L m := mul_le_accumTime hL_ge m
    rw [mul_one, ← hK_coe m] at h1; exact_mod_cast h1
  let mIdx : ℕ → ℕ := fun i ↦ stepIndex L (i : ℝ)
  let rIdx : ℕ → ℕ := fun i ↦ i - K (mIdx i)
  have hKm_le : ∀ i : ℕ, K (mIdx i) ≤ i := fun i ↦ by
    have h1 : accumTime L (mIdx i) ≤ (i : ℝ) := accumTime_stepIndex_le L (Nat.cast_nonneg i)
    rw [← hK_coe] at h1; exact_mod_cast h1
  have hi_lt_Km_succ : ∀ i : ℕ, i < K (mIdx i + 1) := fun i ↦ by
    have h1 : (i : ℝ) < accumTime L (mIdx i + 1) :=
      lt_accumTime_stepIndex_succ zero_lt_one hL_ge (i : ℝ)
    rw [← hK_coe] at h1; exact_mod_cast h1
  have hr_lt : ∀ i : ℕ, rIdx i < k (mIdx i) := fun i ↦ by
    have h2 : K (mIdx i + 1) = K (mIdx i) + k (mIdx i) := Finset.sum_range_succ k (mIdx i)
    exact Nat.sub_lt_left_of_lt_add (hKm_le i) (h2 ▸ hi_lt_Km_succ i)
  have hKm_exact : ∀ m : ℕ, mIdx (K m) = m := fun m ↦ by
    dsimp [mIdx]; rw [hK_coe m]; exact stepIndex_accumTime zero_lt_one hL_ge m
  let z : ℕ → X := fun i ↦ c (mIdx i) (rIdx i)
  let t : ℕ → ℝ := fun i ↦ τ (mIdx i) (rIdx i)
  have hz_Km : ∀ m : ℕ, z (K m) = x := fun m ↦ by
    dsimp [z, rIdx]; rw [hKm_exact m, Nat.sub_self, h0 m]
  have hz_succ : ∀ i : ℕ, z (i + 1) = c (mIdx i) (rIdx i + 1) := fun i ↦ by
    have hsum : K (mIdx i) + rIdx i = i := Nat.add_sub_of_le (hKm_le i)
    have h2 : K (mIdx i + 1) = K (mIdx i) + k (mIdx i) := Finset.sum_range_succ k (mIdx i)
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hr_lt i)) with hlt | heq
    · have h_in1 : accumTime L (mIdx i) ≤ ((i + 1 : ℕ) : ℝ) := by
        rw [← hK_coe]; exact_mod_cast (hKm_le i).trans (Nat.le_succ i)
      have h_in2 : ((i + 1 : ℕ) : ℝ) < accumTime L (mIdx i + 1) := by
        rw [← hK_coe, h2]; exact_mod_cast (by omega : i + 1 < K (mIdx i) + k (mIdx i))
      have hm_eq : mIdx (i + 1) = mIdx i :=
        stepIndex_eq_of_mem_Ico zero_lt_one hL_ge h_in1 h_in2
      have hr_eq : rIdx (i + 1) = rIdx i + 1 := by dsimp [rIdx]; rw [hm_eq]; omega
      dsimp [z]; rw [hm_eq, hr_eq]
    · have hi1 : i + 1 = K (mIdx i + 1) := by omega
      have heq' : rIdx i + 1 = k (mIdx i) := heq
      rw [hi1, hz_Km (mIdx i + 1), heq', hk (mIdx i)]
  have hstep_bound : ∀ i : ℕ,
      R ≤ t i ∧ dist (semigroupSemiflow S (t i) (z i)) (z (i + 1)) < δ / ((mIdx i : ℝ) + 1) := by
    intro i
    obtain ⟨hti, hnormi⟩ := (isChain_iff.mp (hc (mIdx i))).2 (rIdx i) (hr_lt i)
    refine ⟨hti, ?_⟩
    rw [dist_eq_norm, semigroupSemiflow_apply, hz_succ i]; exact hnormi
  have hpo : IsPseudoOrbit (semigroupSemiflow S) δ R z t := by
    rw [isPseudoOrbit_iff]
    refine fun i ↦ ⟨(hstep_bound i).1, ((hstep_bound i).2).trans_le ?_⟩
    have hm_nn : (0 : ℝ) ≤ (mIdx i : ℝ) := Nat.cast_nonneg (mIdx i)
    exact div_le_self hδ.le (by linarith)
  have hlim : Tendsto (fun i : ℕ ↦ dist (semigroupSemiflow S (t i) (z i)) (z (i + 1)))
      atTop (𝓝 0) := by
    have hm_tend : Tendsto mIdx atTop atTop :=
      (stepIndex_tendsto_atTop zero_lt_one hL_ge).comp tendsto_natCast_atTop_atTop
    have hdiv_tend : Tendsto (fun i : ℕ ↦ δ / ((mIdx i : ℝ) + 1)) atTop (𝓝 0) := by
      have hdenom : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      exact (tendsto_const_nhds.div_atTop hdenom).comp hm_tend
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ((hstep_bound i).2).le) hdiv_tend
  exact ⟨z, t, K, hpo, hlim, hK_zero, hK_ge, hz_Km⟩

/-- **L-shadowing implies chain-recurrent points are nonwandering (`main.tex:849`)**: if a
$C_0$-semigroup `S` has the L-shadowing property, then every chain recurrent point of `S` is a
nonwandering point. -/
theorem isNonwanderingPoint_of_isChainRecurrentPoint_of_cauchyHasLShadowing
    {S : StronglyContinuousSemigroup X} (hL : CauchyHasLShadowing S)
    {x : X} (hcr : IsChainRecurrentPoint S x) :
    IsNonwanderingPoint S x := by
  rw [isNonwanderingPoint_iff_metric]
  intro ε hε R₀ hR₀
  rw [cauchyHasLShadowing_iff, hasLShadowing_iff] at hL
  obtain ⟨δ, hδ, R, hR, htr⟩ := hL ε hε
  obtain ⟨z, t, K, hpo, hlim, hK0, hK_ge, hz_Km⟩ :=
    exists_pseudoOrbit_of_isChainRecurrentPoint hcr hδ hR
  obtain ⟨y, h, hh, hbound, -⟩ := htr z t hpo hlim
  have ht_ge : ∀ j, R ≤ t j := fun j ↦ ((isPseudoOrbit_iff.mp hpo) j).1
  have hy_dist : ‖y - x‖ < ε := by
    have h0 := hbound 0 le_rfl
    rw [hh.map_zero, (isSemiflow_semigroupSemiflow S).map_zero,
      pseudoTrajectory_zero (isSemiflow_semigroupSemiflow S).map_zero z hR ht_ge,
      ← hK0, hz_Km 0, dist_eq_norm] at h0
    exact h0
  have hacc_tend : Tendsto (fun m : ℕ ↦ h (accumTime t (K m))) atTop atTop := by
    have hacc_K : Tendsto (fun m : ℕ ↦ accumTime t (K m)) atTop atTop := by
      refine tendsto_atTop_mono (fun m : ℕ ↦ ?_)
        (Tendsto.atTop_mul_const hR tendsto_natCast_atTop_atTop)
      calc (m : ℝ) * R ≤ (K m : ℝ) * R :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hK_ge m) hR.le
        _ ≤ accumTime t (K m) := mul_le_accumTime ht_ge (K m)
    exact hh.tendsto_atTop.comp hacc_K
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hacc_tend R₀).exists
  have hτ_nn : 0 ≤ accumTime t (K m) := accumTime_nonneg hR.le ht_ge (K m)
  have hm_dist := hbound (accumTime t (K m)) hτ_nn
  rw [pseudoTrajectory_accumTime (isSemiflow_semigroupSemiflow S).map_zero z hR ht_ge (K m),
    hz_Km m, dist_eq_norm, semigroupSemiflow_apply] at hm_dist
  exact ⟨y, hy_dist, h (accumTime t (K m)), hm, hm_dist⟩

/-- **Shadowing implies chain-recurrent points are nonwandering**: if a $C_0$-semigroup `S` has the
shadowing property, then every chain recurrent point of `S` is a nonwandering point. -/
theorem isNonwanderingPoint_of_isChainRecurrentPoint_of_cauchyHasShadowing
    {S : StronglyContinuousSemigroup X} (hSh : CauchyHasShadowing S)
    {x : X} (hcr : IsChainRecurrentPoint S x) :
    IsNonwanderingPoint S x := by
  rw [isNonwanderingPoint_iff_metric]
  intro ε hε R₀ hR₀
  rw [cauchyHasShadowing_iff, hasShadowing_iff] at hSh
  obtain ⟨δ, hδ, R, hR, htr⟩ := hSh ε hε
  obtain ⟨z, t, K, hpo, -, hK0, hK_ge, hz_Km⟩ :=
    exists_pseudoOrbit_of_isChainRecurrentPoint hcr hδ hR
  obtain ⟨y, h, hh, hbound⟩ := htr z t hpo
  have ht_ge : ∀ j, R ≤ t j := fun j ↦ ((isPseudoOrbit_iff.mp hpo) j).1
  have hy_dist : ‖y - x‖ < ε := by
    have h0 := hbound 0 le_rfl
    rw [hh.map_zero, (isSemiflow_semigroupSemiflow S).map_zero,
      pseudoTrajectory_zero (isSemiflow_semigroupSemiflow S).map_zero z hR ht_ge,
      ← hK0, hz_Km 0, dist_eq_norm] at h0
    exact h0
  have hacc_tend : Tendsto (fun m : ℕ ↦ h (accumTime t (K m))) atTop atTop := by
    have hacc_K : Tendsto (fun m : ℕ ↦ accumTime t (K m)) atTop atTop := by
      refine tendsto_atTop_mono (fun m : ℕ ↦ ?_)
        (Tendsto.atTop_mul_const hR tendsto_natCast_atTop_atTop)
      calc (m : ℝ) * R ≤ (K m : ℝ) * R :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hK_ge m) hR.le
        _ ≤ accumTime t (K m) := mul_le_accumTime ht_ge (K m)
    exact hh.tendsto_atTop.comp hacc_K
  obtain ⟨m, hm⟩ := (tendsto_atTop.mp hacc_tend R₀).exists
  have hτ_nn : 0 ≤ accumTime t (K m) := accumTime_nonneg hR.le ht_ge (K m)
  have hm_dist := hbound (accumTime t (K m)) hτ_nn
  rw [pseudoTrajectory_accumTime (isSemiflow_semigroupSemiflow S).map_zero z hR ht_ge (K m),
    hz_Km m, dist_eq_norm, semigroupSemiflow_apply] at hm_dist
  exact ⟨y, hy_dist, h (accumTime t (K m)), hm, hm_dist⟩

/-- **Proposition 2 (`\label{poco}`, `main.tex:842-850`)**: if the Cauchy problem $\dot{u} = Au$
is hyperbolic, then $0$ is the only chain recurrent point of the problem. -/
theorem proposition_poco
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    {x : Z | IsChainRecurrentPoint S x} = {0} := by
  have hL : CauchyHasLShadowing S := cauchyHasLShadowing_of_isHyperbolicSemigroup hHyp
  ext x
  change IsChainRecurrentPoint S x ↔ x = 0
  refine ⟨fun hcr ↦ ?_, fun hx ↦ hx.symm ▸ isChainRecurrentPoint_zero S⟩
  exact eq_zero_of_isNonwanderingPoint_of_isHyperbolicSemigroup hHyp
    (isNonwanderingPoint_of_isChainRecurrentPoint_of_cauchyHasLShadowing hL hcr)

/-- A $C_0$-semigroup `S` on `X` is **hypercyclic** (`main.tex:853-854`, Mangino–Peris \cite{mp})
if there exists a vector `v : X` whose forward orbit `{S t v : t ≥ 0}` is dense in `X`. -/
def IsHypercyclicSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ v : X, Dense (Set.range fun t : ℝ≥0 ↦ S t v)

theorem isHypercyclicSemigroup_def (S : StronglyContinuousSemigroup X) :
    IsHypercyclicSemigroup S = ∃ v : X, Dense (Set.range fun t : ℝ≥0 ↦ S t v) := by rfl

@[simp, grind =]
theorem isHypercyclicSemigroup_iff {S : StronglyContinuousSemigroup X} :
    IsHypercyclicSemigroup S ↔ ∃ v : X, Dense (Set.range fun t : ℝ≥0 ↦ S t v) := by
  rw [isHypercyclicSemigroup_def]

/-- If a vector `v : X` has dense tail orbits `{S t v : t ≥ T}` for every `T ≥ 0`, then every
point `x : X` is a nonwandering point of `S`. -/
theorem isNonwanderingPoint_of_forall_dense_tail_orbit
    {S : StronglyContinuousSemigroup X} {v : X}
    (hdense : ∀ T : ℝ≥0, Dense (Set.range fun s : ℝ≥0 ↦ S (T + s) v)) (x : X) :
    IsNonwanderingPoint S x := by
  rw [isNonwanderingPoint_iff_metric]
  intro ε hε R hR
  obtain ⟨_, ⟨t₁, rfl⟩, ht₁_dist⟩ := (hdense 0).exists_dist_lt x hε
  dsimp only at ht₁_dist; rw [zero_add, dist_comm, dist_eq_norm] at ht₁_dist
  obtain ⟨_, ⟨s, rfl⟩, hs_dist⟩ := (hdense (t₁ + R.toNNReal)).exists_dist_lt x hε
  dsimp only at hs_dist; rw [dist_comm, dist_eq_norm] at hs_dist
  refine ⟨S t₁ v, ht₁_dist, R + (s : ℝ), by linarith [s.coe_nonneg], ?_⟩
  have h1 : S.realOperator (R + (s : ℝ)) (S t₁ v) = S (t₁ + R.toNNReal + s) v := by
    have hcoe : ((R.toNNReal + s : ℝ≥0) : ℝ) = R + (s : ℝ) := by
      rw [NNReal.coe_add, Real.coe_toNNReal R hR.le]
    rw [← hcoe, S.realOperator_coe, ← S.map_add_apply]
    congr 2; abel
  rw [h1]; exact hs_dist

/-- **Exclusion of hyperbolic Cauchy problems from hypercyclic semigroup theory
(`main.tex:853-854`)**: on any nontrivial complex Banach space `Z`, no hyperbolic complex-linear
$C_0$-semigroup `S` is hypercyclic. -/
theorem not_isHypercyclicSemigroup_of_isHyperbolicSemigroup
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] [Nontrivial Z]
    {S : StronglyContinuousSemigroup Z} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    ¬ IsHypercyclicSemigroup S := by
  rintro ⟨v, hdense⟩
  have hdich : S.HasExponentialDichotomy hS := by
    have hHyp' := hHyp; rwa [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp'
  obtain ⟨P, hP, N, hN_pos, α, hα_pos, hcomm, hstab, hunstab⟩ := hdich
  let vN : LinearMap.ker P.toLinearMap :=
    ⟨(1 - P) v, by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, map_sub]
      have hPP := DFunLike.congr_fun hP.eq v
      simp only [mul_apply_eq_comp] at hPP; rw [hPP, sub_self]⟩
  by_cases hvN : (vN : Z) = 0
  · have hv_range : v ∈ LinearMap.range P.toLinearMap := by
      refine ⟨v, ?_⟩
      have h1 : v - P v = 0 := by simpa [vN, sub_apply, one_apply_eq_self] using hvN
      exact (sub_eq_zero.mp h1).symm
    have horb_le : ∀ t : ℝ≥0, ‖S t v‖ ≤ N * ‖v‖ := by
      intro t
      have h1 : ‖S t v‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖v‖ := hstab t ⟨v, hv_range⟩
      have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le)
          t.coe_nonneg)
      calc ‖S t v‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖v‖ := h1
        _ ≤ N * 1 * ‖v‖ := by gcongr
        _ = N * ‖v‖ := by ring
    obtain ⟨w, hw⟩ := exists_ne (0 : Z)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z : Z := ((N * ‖v‖ + 2) / ‖w‖) • w
    have hz_norm : ‖z‖ = N * ‖v‖ + 2 := by
      have hpos : 0 < (N * ‖v‖ + 2) / ‖w‖ := div_pos (by positivity) hw_pos
      rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_cancel₀ _ hw_pos.ne']
    obtain ⟨_, ⟨t, rfl⟩, ht_dist⟩ := hdense.exists_dist_lt z zero_lt_one
    rw [dist_eq_norm] at ht_dist
    have htri : ‖z‖ ≤ ‖z - S t v‖ + ‖S t v‖ := by
      calc ‖z‖ = ‖(z - S t v) + S t v‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - S t v‖ + ‖S t v‖ := norm_add_le _ _
    linarith [horb_le t]
  · have hvN_pos : 0 < ‖(vN : Z)‖ := norm_pos_iff.mpr hvN
    have h1P_pos : 0 < ‖1 - P‖ := by
      by_contra! hle
      have h0 : 1 - P = 0 := norm_le_zero_iff.mp hle
      exact hvN (by simp [vN, h0])
    set ε₀ : ℝ := ‖(vN : Z)‖ / (2 * N * ‖1 - P‖)
    have hε₀_pos : 0 < ε₀ := div_pos hvN_pos (by positivity)
    obtain ⟨_, ⟨t, rfl⟩, ht_dist⟩ := hdense.exists_dist_lt 0 hε₀_pos
    rw [dist_zero_left] at ht_dist
    obtain ⟨et, het_apply, het_symm⟩ := hunstab t
    have het_vN : (et vN : Z) = (1 - P) (S t v) := by
      rw [het_apply vN]
      change S t ((1 - P) v) = (1 - P) (S t v)
      have hc := DFunLike.congr_fun (hcomm t) v
      simp only [mul_apply_eq_comp, S.complexLinearOperator_apply hS] at hc
      rw [sub_apply, one_apply_eq_self, map_sub, sub_apply, one_apply_eq_self, hc]
    have hsymm := het_symm (et vN); rw [et.symm_apply_apply] at hsymm
    have hexp : Real.exp (-α * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le)
        t.coe_nonneg)
    have hlow : ‖(vN : Z)‖ ≤ N * ‖1 - P‖ * ‖S t v‖ := by
      calc ‖(vN : Z)‖ = ‖vN‖ := (Submodule.norm_coe vN).symm
        _ ≤ N * Real.exp (-α * (t : ℝ)) * ‖et vN‖ := hsymm
        _ ≤ N * 1 * ‖et vN‖ := by gcongr
        _ = N * ‖(1 - P) (S t v)‖ := by rw [mul_one, ← Submodule.norm_coe (et vN), het_vN]
        _ ≤ N * (‖1 - P‖ * ‖S t v‖) :=
            mul_le_mul_of_nonneg_left ((1 - P).le_opNorm (S t v)) hN_pos.le
        _ = N * ‖1 - P‖ * ‖S t v‖ := by ring
    have hlt : N * ‖1 - P‖ * ‖S t v‖ < ‖(vN : Z)‖ / 2 := by
      calc N * ‖1 - P‖ * ‖S t v‖
          < N * ‖1 - P‖ * ε₀ := mul_lt_mul_of_pos_left ht_dist (mul_pos hN_pos h1P_pos)
        _ = ‖(vN : Z)‖ / 2 := by
            dsimp [ε₀]; field_simp [hN_pos.ne', h1P_pos.ne']
    linarith

end ChainRecurrenceAndPropositionPoco

end Papers.arxiv_2406_03951

end
