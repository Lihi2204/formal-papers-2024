/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.IRGD
public import Papers.arxiv_2409_11181.IRGDr

/-!
# Applications to Riemannian Sharpness-Aware Minimization and Riemannian Extragradient

This module formalizes the two algorithmic applications of the inexact Riemannian gradient descent
framework from Section 4 of the source paper:

1. **Riemannian Sharpness-Aware Minimization (`RSAM`)**:
   Using the normalized gradient ascent direction `rsamDir v = ‖v‖⁻¹ • v`, each `RSAM` update
   `x_{k+1} = R_{x_k}(-t_k T_{x_k^{adv}}^{x_k} grad f(x_k^{adv}))` with
   `x_k^{adv} = R_{x_k}(ρ_k rsamDir (grad f(x_k)))` satisfies the unnormalized `IRGD` error bound
   `‖g_k - grad f(x_k)‖ ≤ L ρ_k` whenever `grad f` is `L`-retraction Lipschitz along `(R, T)`
   (`IsRSAMSeq.isIRGDSeq`). Consequently, global gradient/value convergence (`rsam_convergence`)
   and KL iterate convergence (`rsam_convergence_iterates`, `rsam_convergence_iterates_globalMin`)
   follow directly from `IRGD`.
2. **Riemannian Extragradient (`REG`)**:
   Using the look-ahead step `x_k^{adv} = R_{x_k}(-ρ_k grad f(x_k))` with `0 ≤ ρ_k ≤ ν / L`,
   each `REG` update satisfies the normalized relative error bound
   `‖g_k - grad f(x_k)‖ ≤ ν ‖grad f(x_k)‖` (`IsREGSeq.isIRGDrSeq`). Consequently, the global
   convergence dichotomy (`reg_convergence`, `reg_convergence_of_bddBelow`), KL iterate
   convergence (`reg_convergence_kl`), and KL convergence rates (`reg_convergence_kl_rates`) follow
   directly from `IRGDr`.

## Main declarations

* `Papers.arxiv_2409_11181.rsamDir`, `Papers.arxiv_2409_11181.rsamDir_def`,
  `Papers.arxiv_2409_11181.rsamDir_zero`,
  `Papers.arxiv_2409_11181.norm_rsamDir_of_ne_zero`,
  `Papers.arxiv_2409_11181.norm_rsamDir_le_one`.
* `Papers.arxiv_2409_11181.IsRSAMSeq`, `Papers.arxiv_2409_11181.isRSAMSeq_def`,
  `Papers.arxiv_2409_11181.isRSAMSeq_iff`, `Papers.arxiv_2409_11181.IsRSAMSeq.ρ_pos`,
  `Papers.arxiv_2409_11181.IsRSAMSeq.t_pos`, `Papers.arxiv_2409_11181.IsRSAMSeq.step_eq`,
  `Papers.arxiv_2409_11181.IsRSAMSeq.isIRGDSeq`.
* `Papers.arxiv_2409_11181.rsam_convergence`,
  `Papers.arxiv_2409_11181.rsam_convergence_iterates`,
  `Papers.arxiv_2409_11181.rsam_convergence_iterates_globalMin`.
* `Papers.arxiv_2409_11181.IsREGSeq`, `Papers.arxiv_2409_11181.isREGSeq_def`,
  `Papers.arxiv_2409_11181.isREGSeq_iff`, `Papers.arxiv_2409_11181.IsREGSeq.ρ_nonneg`,
  `Papers.arxiv_2409_11181.IsREGSeq.t_nonneg`, `Papers.arxiv_2409_11181.IsREGSeq.step_eq`,
  `Papers.arxiv_2409_11181.IsREGSeq.isIRGDrSeq`.
* `Papers.arxiv_2409_11181.reg_convergence`,
  `Papers.arxiv_2409_11181.reg_convergence_of_bddBelow`,
  `Papers.arxiv_2409_11181.reg_convergence_kl`,
  `Papers.arxiv_2409_11181.reg_convergence_kl_rates`.

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2409.11181`), Section 4:
* Section 4.1: Algorithm `\ref{RSAM}` (`IsRSAMSeq`), reduction
  `IsRSAMSeq.isIRGDSeq`, global convergence (`rsam_convergence`, corresponding to `\ref{RSAM}` +
  Theorem `\ref{convergence Alg-RGD}`), and KL iterate convergence (`rsam_convergence_iterates` and
  `rsam_convergence_iterates_globalMin`, corresponding to line 950 applying Theorem
  `\ref{convergence iterates}`).
* Section 4.2: Algorithm `\ref{REG}` (`IsREGSeq`), reduction
  `IsREGSeq.isIRGDrSeq`, global convergence (`reg_convergence` and `reg_convergence_of_bddBelow`,
  applying Theorem `\ref{theo Alg-RGDr}`), KL iterate convergence (`reg_convergence_kl`, applying
  Theorem `\ref{theo Alg-RGDr KL}`(i)), and KL convergence rates (`reg_convergence_kl_rates`,
  applying Theorem `\ref{theo Alg-RGDr KL}`(ii)).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Normalized ascent direction and RSAM -/

section NormalizedDirection

/-- Normalized gradient ascent direction `‖v‖⁻¹ • v` used in Riemannian Sharpness-Aware
Minimization (`RSAM`), returning `0` when `v = 0`. -/
def rsamDir {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : V :=
  ‖v‖⁻¹ • v

/-- Definitional unfolding of `rsamDir`. -/
theorem rsamDir_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    rsamDir v = ‖v‖⁻¹ • v := rfl

/-- The normalized ascent direction vanishes at `0`. -/
@[simp]
theorem rsamDir_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    rsamDir (0 : V) = 0 := by
  rw [rsamDir_def, smul_zero]

/-- For a nonzero vector `v`, `rsamDir v` has unit norm. -/
theorem norm_rsamDir_of_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : ‖rsamDir v‖ = 1 := by
  rw [rsamDir_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

/-- The norm of `rsamDir v` is bounded above by `1`. -/
theorem norm_rsamDir_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ‖rsamDir v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (norm_rsamDir_of_ne_zero hv).le

end NormalizedDirection

section RSAMDefinition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Riemannian Sharpness-Aware Minimization (`RSAM`) sequence**: positive perturbation radii
`ρ_k > 0` and positive stepsizes `t_k > 0` generating adversarial perturbations
`x_k^{adv} = R_{x_k}(ρ_k • rsamDir (grad f(x_k)))` and updates
`x_{k+1} = R_{x_k}(-t_k • T_{x_k^{adv}}^{x_k} grad f(x_k^{adv}))` via an isometric vector
transport `T`. -/
def IsRSAMSeq (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (x : ℕ → M) (t ρ : ℕ → ℝ) : Prop :=
  (∀ k, 0 < ρ k) ∧ (∀ k, 0 < t k) ∧
  ∀ k,
    let η : TangentSpace I (x k) := ρ k • rsamDir (mgradient I f (x k))
    let xAdv : M := R (x k) η
    let g : TangentSpace I (x k) :=
      (hT.linearIsometryEquiv (x k) η).symm (mgradient I f xAdv)
    x (k + 1) = R (x k) (-t k • g)

/-- Definitional unfolding of `IsRSAMSeq`. -/
theorem isRSAMSeq_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (x : ℕ → M) (t ρ : ℕ → ℝ) :
    IsRSAMSeq I f R hT x t ρ =
      ((∀ k, 0 < ρ k) ∧ (∀ k, 0 < t k) ∧
      ∀ k,
        let η : TangentSpace I (x k) := ρ k • rsamDir (mgradient I f (x k))
        let xAdv : M := R (x k) η
        let g : TangentSpace I (x k) :=
          (hT.linearIsometryEquiv (x k) η).symm (mgradient I f xAdv)
        x (k + 1) = R (x k) (-t k • g)) := rfl

/-- Characterization of `IsRSAMSeq`. -/
@[simp, grind =]
theorem isRSAMSeq_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T}
    {x : ℕ → M} {t ρ : ℕ → ℝ} :
    IsRSAMSeq I f R hT x t ρ ↔
      (∀ k, 0 < ρ k) ∧ (∀ k, 0 < t k) ∧
      ∀ k,
        x (k + 1) = R (x k) (-t k •
          ((hT.linearIsometryEquiv (x k) (ρ k • rsamDir (mgradient I f (x k)))).symm
            (mgradient I f (R (x k) (ρ k • rsamDir (mgradient I f (x k))))))) := Iff.rfl

variable {I}

/-- Positivity of perturbation radii in `IsRSAMSeq`. -/
theorem IsRSAMSeq.ρ_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsRSAMSeq I f R hT x t ρ) (k : ℕ) : 0 < ρ k := h.1 k

/-- Positivity of stepsizes in `IsRSAMSeq`. -/
theorem IsRSAMSeq.t_pos {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsRSAMSeq I f R hT x t ρ) (k : ℕ) : 0 < t k := h.2.1 k

/-- Retraction update equation in `IsRSAMSeq`. -/
theorem IsRSAMSeq.step_eq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsRSAMSeq I f R hT x t ρ) (k : ℕ) :
    x (k + 1) = R (x k) (-t k •
      ((hT.linearIsometryEquiv (x k) (ρ k • rsamDir (mgradient I f (x k)))).symm
        (mgradient I f (R (x k) (ρ k • rsamDir (mgradient I f (x k))))))) := h.2.2 k

/-- Under `HasRetractionLipschitzGrad I f R T L`, every `RSAM` sequence is an unnormalized `IRGD`
sequence with tolerance `ε_k = L * ρ_k` and inexact gradient
`g_k = T_{x_k^{adv}}^{x_k} grad f(x_k^{adv})`. -/
theorem IsRSAMSeq.isIRGDSeq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ} {L : ℝ}
    (hrsam : IsRSAMSeq I f R hT x t ρ) (hlip : HasRetractionLipschitzGrad I f R T L) :
    IsIRGDSeq I f R x
      (fun k ↦ (hT.linearIsometryEquiv (x k) (ρ k • rsamDir (mgradient I f (x k)))).symm
        (mgradient I f (R (x k) (ρ k • rsamDir (mgradient I f (x k))))))
      t (fun k ↦ L * ρ k) := by
  rw [isIRGDSeq_iff I]
  refine ⟨fun k ↦ mul_pos hlip.L_pos (hrsam.ρ_pos k), hrsam.t_pos, hrsam.step_eq, fun k ↦ ?_⟩
  let η : TangentSpace I (x k) := ρ k • rsamDir (mgradient I f (x k))
  have h1 : ‖(hT.linearIsometryEquiv (x k) η).symm (mgradient I f (R (x k) η)) -
      mgradient I f (x k)‖ ≤ L * ‖η‖ := hlip.norm_symm_sub_le hT (x k) η
  have h2 : ‖η‖ ≤ ρ k := by
    dsimp only [η]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrsam.ρ_pos k)]
    exact mul_le_of_le_one_right (hrsam.ρ_pos k).le (norm_rsamDir_le_one _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hlip.L_pos.le)

end RSAMDefinition

private lemma rsam_eps_conditions {t ρ : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hρ_pos : ∀ k, 0 < ρ k) (htρ_sum : Summable (fun k ↦ t k * ρ k))
    (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ) (hρ_lim : Filter.limsup ρ atTop < 2 / L) :
    Summable (fun k ↦ t k * (L * ρ k)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ L * ρ k) ∧
      Filter.limsup (fun k ↦ L * ρ k) atTop < 2 := by
  have htε_sum : Summable (fun k ↦ t k * (L * ρ k)) :=
    (htρ_sum.mul_left L).congr fun k ↦ by ring
  have hε_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ L * ρ k) := by
    obtain ⟨b, hb⟩ := hρ_bdd
    exact ⟨L * b, hb.mono fun k hk ↦ mul_le_mul_of_nonneg_left hk hL.le⟩
  obtain ⟨c, hc_lt, hc_ev⟩ := eventually_le_of_limsup_lt hρ_bdd hρ_lim
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ L * ρ k) :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun k ↦ mul_nonneg hL.le (hρ_pos k).le)
  have hε_le : Filter.limsup (fun k ↦ L * ρ k) atTop ≤ L * c :=
    limsup_le_of_le hcobdd (hc_ev.mono fun k hk ↦ mul_le_mul_of_nonneg_left hk hL.le)
  have hLc_lt : L * c < 2 := by
    calc L * c < L * (2 / L) := mul_lt_mul_of_pos_left hc_lt hL
      _ = 2 := mul_div_cancel₀ 2 hL.ne'
  exact ⟨htε_sum, hε_bdd, hε_le.trans_lt hLc_lt⟩

section RSAMConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global convergence of `RSAM`**: under `L`-retraction smoothness, individual retraction
Lipschitzness along an isometric vector transport `T`, lower boundedness of `k ↦ f (x k)`,
non-summable diminishing stepsizes `t_k`, summable `t_k * ρ_k`, and `limsup ρ_k < 2 / L`, the
gradient norms converge to `0`, every cluster point of `x` is stationary, and `f (x k) → f xbar`
for every cluster point `xbar`. -/
theorem rsam_convergence
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {t ρ : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    (hrsam : IsRSAMSeq I f R hT x t ρ) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k)) (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ)
    (hρ_lim : Filter.limsup ρ atTop < 2 / L) :
    (Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) ∧
        ∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
      ∀ xbar : M, MapClusterPt xbar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) := by
  obtain ⟨htε_sum, hε_bdd, hε_lim⟩ :=
    rsam_eps_conditions hlip.L_pos hrsam.ρ_pos htρ_sum hρ_bdd hρ_lim
  exact irgd_convergence hf hdesc hbdd hT hlip (hrsam.isIRGDSeq hlip)
    ht_div ht_tend htε_sum hε_bdd hε_lim

end RSAMConvergence

section RSAMIterateConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Iterate convergence of `RSAM` under local quasi-additive Riemannian KL**: assuming the
standing hypotheses of `rsam_convergence` together with the retraction distance bound
`HasRetractionDistBound I M R κ`, a local Riemannian KL inequality `HasRKLAt` at a cluster point
`xbar` with quasi-additive desingularizer `φ`, summability of
`t_k * (deriv φ (tailSum (fun i ↦ t i * (L * ρ i)) k))⁻¹`, and `f xbar < f (x k)` eventually,
the full iterate sequence `x` converges to `xbar`. -/
theorem rsam_convergence_iterates
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {t ρ : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hrsam : IsRSAMSeq I f R hT x t ρ) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k)) (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ)
    (hρ_lim : Filter.limsup ρ atTop < 2 / L)
    {xbar : M} {U : Set M} {δ C : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x) (hrkl : HasRKLAt I f xbar U δ φ)
    (hqa : HasQuasiAdditiveDesingularizer δ C φ)
    (hdesing : Summable (fun k ↦ t k * (deriv φ (tailSum (fun i ↦ t i * (L * ρ i)) k))⁻¹))
    (hgt : ∀ᶠ k in atTop, f xbar < f (x k)) :
    Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨htε_sum, hε_bdd, hε_lim⟩ :=
    rsam_eps_conditions hlip.L_pos hrsam.ρ_pos htρ_sum hρ_bdd hρ_lim
  exact irgd_convergence_iterates hf hdesc hbdd hT hlip hdist (hrsam.isIRGDSeq hlip)
    ht_div ht_tend htε_sum hε_bdd hε_lim hxbar_cl hrkl hqa hdesing hgt

/-- **Iterate convergence dichotomy of `RSAM` at a global minimizer**: replacing eventual strict
descent `f xbar < f (x k)` in `rsam_convergence_iterates` with global minimality
`∀ y : M, f xbar ≤ f y`, either `f (x k) = f xbar` at some step `k`, or `x` converges to `xbar`.
-/
theorem rsam_convergence_iterates_globalMin
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {t ρ : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hrsam : IsRSAMSeq I f R hT x t ρ) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htρ_sum : Summable (fun k ↦ t k * ρ k)) (hρ_bdd : IsBoundedUnder (· ≤ ·) atTop ρ)
    (hρ_lim : Filter.limsup ρ atTop < 2 / L)
    {xbar : M} {U : Set M} {δ C : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x) (hrkl : HasRKLAt I f xbar U δ φ)
    (hqa : HasQuasiAdditiveDesingularizer δ C φ)
    (hdesing : Summable (fun k ↦ t k * (deriv φ (tailSum (fun i ↦ t i * (L * ρ i)) k))⁻¹))
    (hmin : ∀ y : M, f xbar ≤ f y) :
    (∃ k : ℕ, f (x k) = f xbar) ∨ Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨htε_sum, hε_bdd, hε_lim⟩ :=
    rsam_eps_conditions hlip.L_pos hrsam.ρ_pos htρ_sum hρ_bdd hρ_lim
  exact irgd_convergence_iterates_globalMin hf hdesc hbdd hT hlip hdist (hrsam.isIRGDSeq hlip)
    ht_div ht_tend htε_sum hε_bdd hε_lim hxbar_cl hrkl hqa hdesing hmin

end RSAMIterateConvergence

/-! ### 2. Riemannian Extragradient -/

section REGDefinition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **Riemannian Extragradient (`REG`) sequence**: nonnegative perturbation radii `ρ_k ≥ 0` and
nonnegative stepsizes `t_k ≥ 0` generating look-ahead points
`x_k^{adv} = R_{x_k}(-ρ_k • grad f(x_k))` and updates
`x_{k+1} = R_{x_k}(-t_k • T_{x_k^{adv}}^{x_k} grad f(x_k^{adv}))` via an isometric vector
transport `T`. -/
def IsREGSeq (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (x : ℕ → M) (t ρ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ρ k) ∧ (∀ k, 0 ≤ t k) ∧
  ∀ k,
    let η : TangentSpace I (x k) := -ρ k • mgradient I f (x k)
    let xAdv : M := R (x k) η
    let g : TangentSpace I (x k) :=
      (hT.linearIsometryEquiv (x k) η).symm (mgradient I f xAdv)
    x (k + 1) = R (x k) (-t k • g)

/-- Definitional unfolding of `IsREGSeq`. -/
theorem isREGSeq_def (f : M → ℝ) (R : ∀ x : M, TangentSpace I x → M)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (x : ℕ → M) (t ρ : ℕ → ℝ) :
    IsREGSeq I f R hT x t ρ =
      ((∀ k, 0 ≤ ρ k) ∧ (∀ k, 0 ≤ t k) ∧
      ∀ k,
        let η : TangentSpace I (x k) := -ρ k • mgradient I f (x k)
        let xAdv : M := R (x k) η
        let g : TangentSpace I (x k) :=
          (hT.linearIsometryEquiv (x k) η).symm (mgradient I f xAdv)
        x (k + 1) = R (x k) (-t k • g)) := rfl

/-- Characterization of `IsREGSeq`. -/
@[simp, grind =]
theorem isREGSeq_iff {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T}
    {x : ℕ → M} {t ρ : ℕ → ℝ} :
    IsREGSeq I f R hT x t ρ ↔
      (∀ k, 0 ≤ ρ k) ∧ (∀ k, 0 ≤ t k) ∧
      ∀ k,
        x (k + 1) = R (x k) (-t k •
          ((hT.linearIsometryEquiv (x k) (-ρ k • mgradient I f (x k))).symm
            (mgradient I f (R (x k) (-ρ k • mgradient I f (x k)))))) := Iff.rfl

variable {I}

/-- Nonnegativity of perturbation radii in `IsREGSeq`. -/
theorem IsREGSeq.ρ_nonneg {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsREGSeq I f R hT x t ρ) (k : ℕ) : 0 ≤ ρ k := h.1 k

/-- Nonnegativity of stepsizes in `IsREGSeq`. -/
theorem IsREGSeq.t_nonneg {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsREGSeq I f R hT x t ρ) (k : ℕ) : 0 ≤ t k := h.2.1 k

/-- Retraction update equation in `IsREGSeq`. -/
theorem IsREGSeq.step_eq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ}
    (h : IsREGSeq I f R hT x t ρ) (k : ℕ) :
    x (k + 1) = R (x k) (-t k •
      ((hT.linearIsometryEquiv (x k) (-ρ k • mgradient I f (x k))).symm
        (mgradient I f (R (x k) (-ρ k • mgradient I f (x k)))))) := h.2.2 k

/-- Under `HasRetractionLipschitzGrad I f R T L`, `0 ≤ ν`, and `ρ_k ≤ ν / L`, every `REG`
sequence is a normalized-error `IRGDr` sequence with relative error `ν` and inexact gradient
`g_k = T_{x_k^{adv}}^{x_k} grad f(x_k^{adv})`. -/
theorem IsREGSeq.isIRGDrSeq {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    {hT : IsIsometricVectorTransport I M R T} {x : ℕ → M} {t ρ : ℕ → ℝ} {L ν : ℝ}
    (hreg : IsREGSeq I f R hT x t ρ) (hlip : HasRetractionLipschitzGrad I f R T L)
    (hν : 0 ≤ ν) (hρ_le : ∀ k, ρ k ≤ ν / L) :
    IsIRGDrSeq I f R x
      (fun k ↦ (hT.linearIsometryEquiv (x k) (-ρ k • mgradient I f (x k))).symm
        (mgradient I f (R (x k) (-ρ k • mgradient I f (x k)))))
      t ν := by
  rw [isIRGDrSeq_iff I]
  refine ⟨hν, hreg.t_nonneg, hreg.step_eq, fun k ↦ ?_⟩
  let η : TangentSpace I (x k) := -ρ k • mgradient I f (x k)
  have h1 : ‖(hT.linearIsometryEquiv (x k) η).symm (mgradient I f (R (x k) η)) -
      mgradient I f (x k)‖ ≤ L * ‖η‖ := hlip.norm_symm_sub_le hT (x k) η
  have hnorm : L * ‖η‖ = (L * ρ k) * ‖mgradient I f (x k)‖ := by
    dsimp only [η]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hreg.ρ_nonneg k)]
    ring
  have hLρ : L * ρ k ≤ ν := by
    calc L * ρ k ≤ L * (ν / L) := mul_le_mul_of_nonneg_left (hρ_le k) hlip.L_pos.le
      _ = ν := mul_div_cancel₀ ν hlip.L_pos.ne'
  exact h1.trans (hnorm ▸ mul_le_mul_of_nonneg_right hLρ (norm_nonneg _))

end REGDefinition

section REGConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global convergence dichotomy for `REG`**: under `L`-retraction smoothness, individual
retraction Lipschitzness along an isometric vector transport `T`, retraction distance bound `κ`,
perturbation bound `ρ_k ≤ ν / L` with `ν ∈ [0, 1)`, `¬ Summable t`, and
`t_k ≤ (2 - 2 ν - δ) / (L (1 + ν)²)` eventually (`δ > 0`), either `f (x k) → -∞`, or every
cluster point of `x` is stationary, `f (x k)` is eventually antitone and converges to `f xbar` at
any cluster point `xbar`, and `‖grad f (x k)‖ → 0`. -/
theorem reg_convergence
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {t ρ : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hreg : IsREGSeq I f R hT x t ρ)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (hρ_le : ∀ k, ρ k ≤ ν / L)
    (ht_div : ¬ Summable t)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    Tendsto (fun k ↦ f (x k)) atTop atBot ∨
      ((∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
       (∀ xbar : M, MapClusterPt xbar atTop x →
         (∃ N : ℕ, AntitoneOn (fun k ↦ f (x k)) (Ici N)) ∧
           Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar))) ∧
       Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0)) := by
  rcases irgdr_convergence hf hdesc hdist (hreg.isIRGDrSeq hlip hν.1 hρ_le)
      hν hδ ht_div ht_ub with hbot | hconv
  · exact Or.inl hbot
  · exact Or.inr ⟨hconv.1, hconv.2.1, hconv.2.2 T hT hlip⟩

/-- **Bounded-below global convergence for `REG`**: specialization of `reg_convergence` when
`k ↦ f (x k)` is bounded below. -/
theorem reg_convergence_of_bddBelow
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {t ρ : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hreg : IsREGSeq I f R hT x t ρ)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (hρ_le : ∀ k, ρ k ≤ ν / L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    (ht_div : ¬ Summable t)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2)) :
    (∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
    (∀ xbar : M, MapClusterPt xbar atTop x →
      (∃ N : ℕ, AntitoneOn (fun k ↦ f (x k)) (Ici N)) ∧
        Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar))) ∧
    Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) := by
  have hconv := irgdr_convergence_of_bddBelow hf hdesc hdist
    (hreg.isIRGDrSeq hlip hν.1 hρ_le) hν hδ hbdd ht_div ht_ub
  exact ⟨hconv.1, hconv.2.1, hconv.2.2 T hT hlip⟩

/-- **Riemannian KL global iterate convergence for `REG`**: if stepsizes are bounded away from
zero (`0 < tbar ≤ t k` eventually) and `f` satisfies `HasRKLAt` at a cluster point `xbar`, then
the full iterate sequence converges (`x k → xbar`). -/
theorem reg_convergence_kl
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {t ρ : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hreg : IsREGSeq I f R hT x t ρ)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (hρ_le : ∀ k, ρ k ≤ ν / L)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2))
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k)
    {xbar : M} {U : Set M} {δ_kl : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x)
    (hrkl : HasRKLAt I f xbar U δ_kl φ) :
    Tendsto x atTop (𝓝 xbar) :=
  irgdr_kl_convergence hf hdesc hT hlip hdist (hreg.isIRGDrSeq hlip hν.1 hρ_le)
    hν hδ ht_ub ht_lb hxbar_cl hrkl

/-- **Riemannian KL convergence rates for `REG`**: for the power desingularizing profile
`φ(r) = (C / θ) * r ^ θ` (`C > 0`, `θ ∈ (0, 1]`), either `{x k}` terminates finitely at `xbar`
with `grad f xbar = 0`, or:
- if `θ = 1`, finite termination at `xbar` holds;
- if `θ ∈ [1/2, 1)`, `{x k}` converges R-linearly (`dist (x k) xbar < C_r * Q ^ k`);
- if `θ ∈ (0, 1/2)`, `{x k}` satisfies both the sharp polynomial rate
  `dist (x k) xbar < C_sharp * k ^ (-θ / (1 - 2 * θ))` and the weaker bound
  `dist (x k) xbar < C_r * k ^ (-(1 - θ) / (2 * θ - 1))` for all `k ≥ 1`. -/
theorem reg_convergence_kl_rates
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M}
    {x : ℕ → M} {t ρ : ℕ → ℝ} {L ν δ : ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hdesc : HasRetractionDescent I f R L)
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T)
    (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hreg : IsREGSeq I f R hT x t ρ)
    (hν : ν ∈ Ico (0 : ℝ) 1) (hδ : 0 < δ)
    (hρ_le : ∀ k, ρ k ≤ ν / L)
    (ht_ub : ∀ᶠ k in atTop, t k ≤ (2 - 2 * ν - δ) / (L * (1 + ν) ^ 2))
    (ht_lb : ∃ tbar > (0 : ℝ), ∀ᶠ k in atTop, tbar ≤ t k)
    {xbar : M} {U : Set M} {δ_kl C θ : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hxbar_cl : MapClusterPt xbar atTop x)
    (hrkl : HasRKLAt I f xbar U δ_kl (fun r ↦ (C / θ) * r ^ θ)) :
    (∃ k₁ : ℕ, (∀ k > k₁, x k = xbar) ∧ mgradient I f xbar = 0) ∨
    ((θ = 1 → ∃ k₁ : ℕ, (∀ k > k₁, x k = xbar) ∧ mgradient I f xbar = 0) ∧
     (θ ∈ Ico (1 / 2 : ℝ) 1 → ∃ C_r > (0 : ℝ), ∃ Q ∈ Ico (0 : ℝ) 1,
       ∀ k : ℕ, dist (x k) xbar < C_r * Q ^ k) ∧
     (θ ∈ Ioo (0 : ℝ) (1 / 2) →
       ∃ C_sharp > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
         dist (x k) xbar < C_sharp * (k : ℝ) ^ (-θ / (1 - 2 * θ))) ∧
     (θ ∈ Ioo (0 : ℝ) (1 / 2) →
       ∃ C_r > (0 : ℝ), ∀ k : ℕ, 1 ≤ k →
         dist (x k) xbar < C_r * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)))) :=
  irgdr_kl_rates hf hdesc hT hlip hdist (hreg.isIRGDrSeq hlip hν.1 hρ_le)
    hν hδ ht_ub ht_lb hC hθ hxbar_cl hrkl

end REGConvergence

end Papers.arxiv_2409_11181
end
