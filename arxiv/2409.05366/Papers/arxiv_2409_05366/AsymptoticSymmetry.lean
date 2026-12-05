module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
public import Papers.arxiv_2409_05366.EllipticComparison
public import Papers.arxiv_2409_05366.MaximumPrinciples
public import Papers.arxiv_2409_05366.MovingPlanes
public import Papers.arxiv_2409_05366.Witnesses
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2409_05366.ParabolicCompactness
import Papers.arxiv_2409_05366.ShiftedLimits
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Asymptotic radial symmetry and conformal monotonicity of `ω`-limit profiles

This module formalizes the canonical radial profile of `ω`-limit functions and completes Section 4
and Theorem 1.1 of Liu and Yang (`arXiv:2409.05366v1`): Step 2 moving-plane stopping position
`λ₀ = 0`, `O(N)` radial symmetry, interior `C^2` regularity, boundary Hopf normal-derivative
positivity along totally geodesic planes `T_λ`, strict conformal radial monotonicity, and
instantiation on the explicit non-stationary positive witness `witnessSol N`, all proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.radialProfile` and `Papers.arxiv_2409_05366.radialProfile_def`:
  canonical radial profile `r ↦ φ(r e₁)` of `φ : ℝ^N → ℝ` along `firstBasis N`.
* `Papers.arxiv_2409_05366.stoppingPosition_eq_zero`: Step 2 deduction `stoppingPosition N u = 0`.
* `Papers.arxiv_2409_05366.contDiffAt_two_of_mem_omegaLimitSet`: interior `C^2` regularity of
  every `φ ∈ omegaLimitSet u`.
* `Papers.arxiv_2409_05366.normalDeriv_conformal_pos_on_geodesicPlane`: strict Hopf normal
  derivative inequalities on `geodesicPlane N lam`.
* `Papers.arxiv_2409_05366.asymptotic_symmetry_and_monotonicity`: full combined asymptotic
  symmetry and conformal monotonicity package.
* `Papers.arxiv_2409_05366.main_theorem`: Theorem 1.1 under the exact
  standing assumptions of `arXiv:2409.05366v1`.
* `Papers.arxiv_2409_05366.main_theorem_witnessSol`: non-vacuity and nontrivial-branch
  instantiation of `main_theorem` on `witnessSol N` for all `N ≥ 2`.

## Source correspondence

* `stoppingPosition_eq_zero`: `\label{stopping_position}` (`main.tex` lines 459–605).
* `normalDeriv_conformal_pos_on_geodesicPlane`: `\label{partialphipartialn_gep_0}` (`main.tex`
  lines 622–637).
* `radialProfile`, `asymptotic_symmetry_and_monotonicity`, `main_theorem`: `\label{main_theorem}`
  (`main.tex` lines 132–142 and 607–643) in `arXiv:2409.05366v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

private abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Canonical Radial Profile and Limit Cylinder Interface -/

/-- Canonical radial profile `r ↦ φ(r e₁)` of `φ : ℝ^N → ℝ` along `firstBasis N`. -/
def radialProfile (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) : ℝ :=
  φ (r • firstBasis N)

/-- Definitional unfolding lemma for `radialProfile`. -/
theorem radialProfile_def (N : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℝ) (r : ℝ) :
    radialProfile N φ r = φ (r • firstBasis N) := by rfl

private def LimitCylinderProp {N : ℕ} (M : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ ε₁ > 0, ∃ u_inf : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ∃ f_inf : ℝ → ℝ → ℝ → ℝ,
    ε₁ < 1 ∧
    IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₁) (1 + ε₁)) u_inf ∧
    ContinuousOn (Function.uncurry u_inf)
      (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), u_inf x t = 0) ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, u_inf x 1 = φ x) ∧
    (∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), (fun x ↦ u_inf x t) ∈ omegaLimitSet u) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
        0 < u_inf x t ∧ u_inf x t ≤ M ∧ 0 ≤ deriv (u_inf x) t) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
        deriv (u_inf x) t - Δ (fun y ↦ u_inf y t) x = f_inf ‖x‖ (u_inf x t) t) ∧
    (∃ L_inf ≥ 0, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ s₁ ∈ Set.Icc (-M) M, ∀ s₂ ∈ Set.Icc (-M) M,
      ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
        |f_inf r s₁ t - f_inf r s₂ t| ≤ L_inf * |s₁ - s₂|) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
      ContinuousOn (fun s ↦ f_inf r s t) (Set.Ioi 0)) ∧
    (∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁), ∀ s > 0,
      ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, r₁ ≤ r₂ →
        (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
          f_inf r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t ≤
        (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
          f_inf r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t)

/-! ### Section 2: Step 2 Strict Positivity and `stoppingPosition N u = 0` -/

private lemma closure_ellipticCap_subset_closedBall_ge (N : ℕ) (lam : ℝ) :
    closure (ellipticCap N lam) ⊆
      closedBall 0 1 ∩ {x | ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖} :=
  closure_minimal
    (fun _ hx ↦ ⟨ball_subset_closedBall (mem_ellipticCap_raw_iff.1 hx).1,
      (mem_ellipticCap_raw_iff.1 hx).2.le⟩)
    (isClosed_closedBall.inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))

private lemma continuousAt_ellipticReflect {N : ℕ} {lam : ℝ} {x₀ : E N}
    (hx₀ : x₀ ≠ ellipticCenter N lam) : ContinuousAt (ellipticReflect lam) x₀ := by
  have heq : ellipticReflect lam = fun x : E N ↦ ellipticCenter N lam +
      (ellipticRadius lam ^ 2 / ‖x - ellipticCenter N lam‖ ^ 2) •
        (x - ellipticCenter N lam) := funext (ellipticReflect_def lam)
  rw [heq]
  exact continuousAt_const.add ((continuousAt_const.div
    ((continuousAt_id.sub continuousAt_const).norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx₀)))).smul
    (continuousAt_id.sub continuousAt_const))

private lemma continuousOn_comparedSol_slab {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {I : Set ℝ} {u_inf : E N → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u_inf) (closedBall 0 1 ×ˢ I)) :
    ContinuousOn (Function.uncurry (comparedSol N lam u_inf))
      (closure (ellipticCap N lam) ×ˢ I) := by
  set S := closure (ellipticCap N lam)
  have hS := closure_ellipticCap_subset_closedBall_ge N lam
  have href : ContinuousOn (ellipticReflect lam) S := fun x hx ↦
    (continuousAt_ellipticReflect fun h ↦ by
      have hle : ellipticRadius lam ≤ ‖x - ellipticCenter N lam‖ := (hS hx).2
      rw [h, sub_self, norm_zero] at hle
      linarith [ellipticRadius_pos hlam.1]).continuousWithinAt
  have hfst : ContinuousOn (fun p : E N × ℝ ↦ ellipticReflect lam p.1) (S ×ˢ I) :=
    href.comp (continuousOn_fst : ContinuousOn Prod.fst (S ×ˢ I)) fun _ hp ↦ hp.1
  have hcw : ContinuousOn (fun p : E N × ℝ ↦ conformalWeight N p.1) (S ×ˢ I) :=
    ((contDiff_conformalWeight N 0).continuous.comp continuous_fst).continuousOn
  have h1 := (hcw.inv₀ fun p _ ↦ conformalWeight_ne_zero N p.1).mul
    ((((contDiff_conformalWeight N 0).continuous.comp_continuousOn hfst).mul
      (hu_cont.comp (hfst.prodMk continuousOn_snd) fun p hp ↦
        ⟨ellipticReflect_mem_closedBall_of_closedBall_of_ge hN hlam (hS hp.1).1 (hS hp.1).2,
          hp.2⟩)).sub
      (hcw.mul (hu_cont.comp continuousOn_id fun p hp ↦ ⟨(hS hp.1).1, hp.2⟩)))
  refine h1.congr fun p _ ↦ ?_
  change comparedSol N lam u_inf p.1 p.2 = _
  rw [comparedSol_def, reflectedDiff_def, weightedSol_def, weightedSol_def]
  rfl

private theorem psiLambda_pos_of_psiLambda_nonneg_core {N : ℕ} (hN : 2 ≤ N) {lam M : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hcyl : ∀ φ ∈ omegaLimitSet u, LimitCylinderProp M u φ)
    (hnonneg : ∀ ψ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N lam, 0 ≤ psiLambda N lam ψ x) :
    (∀ φ ∈ omegaLimitSet u,
      ∃ ε₁ > 0, ∃ u_inf : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ∃ f_inf : ℝ → ℝ → ℝ → ℝ,
        ε₁ < 1 ∧
        IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₁) (1 + ε₁)) u_inf ∧
        ContinuousOn (Function.uncurry u_inf)
          (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, u_inf x 1 = φ x) ∧
        (∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          |secantCoeff N f_inf u_inf lam x t| ≤ M_c) ∧
        (∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          deriv (comparedSol N lam u_inf x) t -
            Δ (fun y ↦ comparedSol N lam u_inf y t) x -
            secantCoeff N f_inf u_inf lam x t * comparedSol N lam u_inf x t ≥ 0) ∧
        (∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Ioc (1 - ε₁) (1 + ε₁),
          0 < comparedSol N lam u_inf x t)) ∧
      (∀ φ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N lam, 0 < psiLambda N lam φ x) := by
  have hmain : ∀ φ ∈ omegaLimitSet u,
      ∃ ε₁ > 0, ∃ u_inf : E N → ℝ → ℝ, ∃ f_inf : ℝ → ℝ → ℝ → ℝ,
        ε₁ < 1 ∧
        IsParabolicC21On (Metric.ball 0 1) (Set.Icc (1 - ε₁) (1 + ε₁)) u_inf ∧
        ContinuousOn (Function.uncurry u_inf)
          (Metric.closedBall 0 1 ×ˢ Set.Icc (1 - ε₁) (1 + ε₁)) ∧
        (∀ x ∈ Metric.closedBall (0 : E N) 1, u_inf x 1 = φ x) ∧
        (∃ M_c ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          |secantCoeff N f_inf u_inf lam x t| ≤ M_c) ∧
        (∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Icc (1 - ε₁) (1 + ε₁),
          deriv (comparedSol N lam u_inf x) t -
            Δ (fun y ↦ comparedSol N lam u_inf y t) x -
            secantCoeff N f_inf u_inf lam x t * comparedSol N lam u_inf x t ≥ 0) ∧
        (∀ x ∈ ellipticCap N lam, ∀ t ∈ Set.Ioc (1 - ε₁) (1 + ε₁),
          0 < comparedSol N lam u_inf x t) := by
    intro φ hφ
    rcases hcyl φ hφ with ⟨ε₁, hε₁_pos, u_inf, f_inf, hε₁_lt, hu_reg, hu_cont, hu_bdry,
      hu_one, hu_omega, hu_bds, hpde, ⟨L_inf, hL_nn, hLip⟩, hf_cont, hf_mono⟩
    set I := Set.Icc (1 - ε₁) (1 + ε₁)
    have hz_cont := continuousOn_comparedSol_slab hN hlam hu_cont
    have hz_reg : IsParabolicC21On (ellipticCap N lam) I (comparedSol N lam u_inf) :=
      hu_reg.comparedSol hN hlam
    have hz_nn : ∀ x ∈ ellipticCap N lam, ∀ t ∈ I, 0 ≤ comparedSol N lam u_inf x t :=
      fun x hx t ht ↦ by
        rw [comparedSol_eq_psiLambda]
        exact hnonneg _ (hu_omega t ht) x hx
    have hc_bdd : ∀ x ∈ ellipticCap N lam, ∀ t ∈ I,
        |secantCoeff N f_inf u_inf lam x t| ≤ L_inf := fun x hx t ht ↦ by
      have hx_ball := (mem_ellipticCap_raw_iff.1 hx).1
      have hy_ball := (norm_ellipticReflect_lt_norm hN hlam hx).2
      have hux : |u_inf x t| ≤ M := by
        rw [abs_of_pos (hu_bds x hx_ball t ht).1]; exact (hu_bds x hx_ball t ht).2.1
      have huy : |u_inf (ellipticReflect lam x) t| ≤ M := by
        rw [abs_of_pos (hu_bds _ hy_ball t ht).1]; exact (hu_bds _ hy_ball t ht).2.1
      have hsec_eq : secantCoeff N f_inf u_inf lam x t =
          secantCoeff N (fun r s _ ↦ f_inf r s t) u_inf lam x t := by
        rw [secantCoeff_def, secantCoeff_def]
      rw [hsec_eq]
      exact abs_secantCoeff_le hN hlam hL_nn
        (fun r hr s₁ hs₁ s₂ hs₂ _ _ ↦ hLip r hr s₁ hs₁ s₂ hs₂ t ht)
        hx (by linarith [ht.1, hε₁_lt]) hux huy
    have hz_pde : ∀ x ∈ ellipticCap N lam, ∀ t ∈ I,
        deriv (comparedSol N lam u_inf x) t -
          Δ (fun y ↦ comparedSol N lam u_inf y t) x -
          secantCoeff N f_inf u_inf lam x t * comparedSol N lam u_inf x t ≥ 0 := by
      have hineq := parabolic_ineq_comparedSol_on hN hlam hu_reg
        (fun x hx t ht ↦ (hu_bds x hx t ht).1)
        (fun x hx t ht ↦ (hu_bds x hx t ht).2.2) hpde hf_cont hf_mono
      exact fun x hx t ht ↦ sub_nonneg.2 (hineq x hx t ht)
    refine ⟨ε₁, hε₁_pos, u_inf, f_inf, hε₁_lt, hu_reg, hu_cont, hu_one,
      ⟨L_inf, hL_nn, hc_bdd⟩, hz_pde, fun x hx t₀ ht₀ ↦ ?_⟩
    rcases eq_zero_or_pos_on_ellipticCap_slab hN hlam hz_cont hz_reg hz_nn
      ⟨L_inf, hL_nn, hc_bdd⟩ (fun y hy t ht ↦ hz_pde y hy t ⟨ht.1.le, ht.2⟩) ht₀ with h0 | hpos
    · exfalso
      have ht₀_I : t₀ ∈ I := ⟨ht₀.1.le, ht₀.2⟩
      have hω := (mem_omegaLimitSet_iff u (fun y ↦ u_inf y t₀)).1 (hu_omega t₀ ht₀_I)
      refine not_psiLambda_eq_zero_on_ellipticCap hN hlam hω.1
        (fun y hy ↦ hu_bdry y hy t₀ ht₀_I) (fun y hy ↦ (hu_bds y hy t₀ ht₀_I).1)
        fun y hy ↦ ?_
      rw [← comparedSol_eq_psiLambda]
      exact h0 y hy t₀ ⟨ht₀.1.le, le_rfl⟩
    · exact hpos x hx
  refine ⟨hmain, fun φ hφ x hx ↦ ?_⟩
  rcases hmain φ hφ with ⟨ε₁, hε₁_pos, u_inf, _, _, _, _, hu_one, _, _, hz_pos⟩
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (1 - ε₁) (1 + ε₁) := ⟨by linarith, by linarith⟩
  have hpos1 := hz_pos x hx 1 h1_Ioc
  have hx_cl := ball_subset_closedBall (mem_ellipticCap_raw_iff.1 hx).1
  have hy_cl := ball_subset_closedBall (norm_ellipticReflect_lt_norm hN hlam hx).2
  rwa [comparedSol_eq, hu_one _ hy_cl, hu_one x hx_cl, ← psiLambda_def] at hpos1

private theorem stoppingPosition_eq_zero_core {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hcyl : ∀ φ ∈ omegaLimitSet u, LimitCylinderProp M u φ)
    (horbit : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop →
      ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ atTop (Metric.closedBall 0 1)) :
    stoppingPosition N u = 0 := by
  have hne := movingPlaneSet_nonempty hN hM hf1 hf3 hu_sol hu_pos hu_bdd hut_nonneg
  obtain ⟨hge0, hlt1⟩ := stoppingPosition_lt_one hN hM hf1 hf3 hu_sol hu_pos hu_bdd hut_nonneg
  by_contra hne0
  set lam₀ := stoppingPosition N u
  have hpos : 0 < lam₀ := lt_of_le_of_ne hge0 (Ne.symm hne0)
  have hlam₀ : lam₀ ∈ Set.Ioo 0 1 := ⟨hpos, hlt1⟩
  have hnn_lam₀ : ∀ ψ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N lam₀, 0 ≤ psiLambda N lam₀ ψ x :=
    fun ψ hψ x hx ↦ psiLambda_nonneg_at_stoppingPosition hN hne hpos hlt1 hψ hx
  have hpos_lam₀ := (psiLambda_pos_of_psiLambda_nonneg_core hN hlam₀ hcyl hnn_lam₀).2
  obtain ⟨ε, hε, hshift⟩ := exists_left_shift_of_psiLambda_pos hN hlam₀ hM hf1 hf3 hu_sol
    hu_pos hu_bdd hut_nonneg horbit hpos_lam₀
  have hmem : lam₀ - ε / 2 ∈ movingPlaneSet N u := by
    rw [mem_movingPlaneSet_iff]
    refine ⟨⟨by linarith [hε.1, hε.2], by linarith [hε.1, hlt1]⟩, fun μ hμ _ φ hφ x hx ↦ ?_⟩
    rcases lt_trichotomy μ lam₀ with hlt | rfl | hgt
    · exact hshift μ ⟨by linarith [hμ.1, hε.1], hlt⟩ φ hφ x hx
    · exact hnn_lam₀ φ hφ x hx
    · exact psiLambda_nonneg_of_gt_stoppingPosition hne ⟨hgt, hμ.2⟩ hφ hx
  have hle : stoppingPosition N u ≤ lam₀ - ε / 2 := by
    rw [stoppingPosition_def]
    exact csInf_le ⟨0, fun _ h ↦ ((mem_movingPlaneSet_iff N u _).1 h).1.1⟩ hmem
  linarith [hε.1]

/-! ### Section 3: Orthogonal Invariance and Radial Symmetry -/

private lemma norm_gradient_comp_linearIsometryEquiv {N : ℕ}
    (O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    ‖∇ (fun y ↦ u (O y) t) x‖ = ‖∇ (fun y ↦ u y t) (O x)‖ := by
  change ‖∇ ((fun y ↦ u y t) ∘ O) x‖ = ‖∇ (fun y ↦ u y t) (O x)‖
  rw [TauCeti.gradient_comp_linearIsometryEquiv_right, O.symm.norm_map]

private lemma limitCylinderProp_comp_linearIsometryEquiv {N : ℕ} {M : ℝ}
    {u : E N → ℝ → ℝ} (O : E N ≃ₗᵢ[ℝ] E N)
    (hcyl : ∀ φ ∈ omegaLimitSet u, LimitCylinderProp M u φ) :
    ∀ ψ ∈ omegaLimitSet (fun x t ↦ u (O x) t),
      LimitCylinderProp M (fun x t ↦ u (O x) t) ψ := by
  intro ψ hψ
  have hφ : (fun y ↦ ψ (O.symm y)) ∈ omegaLimitSet u := by
    have h := comp_mem_omegaLimitSet_of_linearIsometryEquiv O.symm hψ
    simpa only [O.apply_symm_apply] using h
  rcases hcyl _ hφ with ⟨ε₁, hε₁_pos, u_inf, f_inf, hε₁_lt, hu_reg, hu_cont, hu_bdry,
    hu_one, hu_omega, hu_bds, hpde, hLip, hf_cont, hf_mono⟩
  set I := Set.Icc (1 - ε₁) (1 + ε₁)
  refine ⟨ε₁, hε₁_pos, fun x t ↦ u_inf (O x) t, f_inf, hε₁_lt,
    hu_reg.comp_linearIsometryEquiv_ball O, ?_, ?_, ?_, ?_, ?_, ?_, hLip, hf_cont, hf_mono⟩
  · have hmap : MapsTo (fun p : E N × ℝ ↦ (O p.1, p.2))
        (closedBall 0 1 ×ˢ I) (closedBall 0 1 ×ˢ I) :=
      fun p hp ↦ ⟨by simpa [O.norm_map] using hp.1, hp.2⟩
    exact hu_cont.comp ((O.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn hmap
  · exact fun x hx t ht ↦ hu_bdry (O x) (by simpa [O.norm_map] using hx) t ht
  · intro x hx
    dsimp only
    rw [hu_one (O x) (by simpa [O.norm_map] using hx)]
    exact congrArg ψ (O.symm_apply_apply x)
  · exact fun t ht ↦ comp_mem_omegaLimitSet_of_linearIsometryEquiv O (hu_omega t ht)
  · exact fun x hx t ht ↦ hu_bds (O x) (by simpa [O.norm_map] using hx) t ht
  · intro x hx t ht
    have hOx : O x ∈ Metric.ball (0 : E N) 1 := by simpa [O.norm_map] using hx
    have hlap : Δ (fun y ↦ u_inf (O y) t) x = Δ (fun y ↦ u_inf y t) (O x) :=
      congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right O (fun y ↦ u_inf y t)) x
    rw [hlap, hpde (O x) hOx t ht, O.norm_map]

private lemma orbit_comp_linearIsometryEquiv {N : ℕ} {u : E N → ℝ → ℝ} (O : E N ≃ₗᵢ[ℝ] E N)
    (horbit : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop →
      ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ atTop (closedBall 0 1)) :
    ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop →
      ∃ ψ ∈ omegaLimitSet (fun x t ↦ u (O x) t), ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun j x ↦ u (O x) (t_seq (σ j))) ψ atTop (closedBall 0 1) := by
  intro t_seq ht_seq
  obtain ⟨φ, hφ, σ, hσ, hunif⟩ := horbit t_seq ht_seq
  refine ⟨fun x ↦ φ (O x), comp_mem_omegaLimitSet_of_linearIsometryEquiv O hφ, σ, hσ, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with j hj x hx
  exact hj (O x) (by simpa [O.norm_map] using hx)

private theorem radial_of_stoppingPosition_all_rotations {N : ℕ} (hN : 2 ≤ N) {M : ℝ}
    (hM : 0 < M) {f : ℝ → ℝ → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hstop : ∀ O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
      stoppingPosition N (fun x t ↦ u (O x) t) = 0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
        φ x = radialProfile N φ ‖x‖) := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hφ_cont := ((mem_omegaLimitSet_iff u φ).1 hφ).1
  have hrad : ∀ x ∈ closedBall (0 : E N) 1, ∀ y ∈ closedBall (0 : E N) 1,
      ‖x‖ = ‖y‖ → φ x = φ y :=
    radial_of_reflection_le hN hφ_cont fun O x hx hx0 ↦ by
      have hne_O := movingPlaneSet_nonempty hN hM hf1 hf3 (hu_sol.comp_linearIsometryEquiv O)
        (fun y hy t ht ↦ hu_pos (O y) (by simpa [O.norm_map] using hy) t ht)
        (fun y hy t ht ↦ hu_bdd (O y) (by simpa [O.norm_map] using hy) t ht)
        (fun y hy t ht ↦ hut_nonneg (O y) (by simpa [O.norm_map] using hy) t ht)
      exact reflection_le_of_stoppingPosition_eq_zero hN hne_O (hstop O)
        (comp_mem_omegaLimitSet_of_linearIsometryEquiv O hφ) hx hx0
  refine ⟨hrad, fun x hx ↦ ?_⟩
  have hy_norm : ‖‖x‖ • firstBasis N‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), norm_firstBasis hpos, mul_one]
  rw [radialProfile_def]
  exact hrad x hx (‖x‖ • firstBasis N)
    (mem_closedBall_zero_iff.2 (hy_norm.trans_le (mem_closedBall_zero_iff.1 hx))) hy_norm.symm

/-! ### Section 4: Interior `C^2` Regularity, Hopf Normal Derivative, and Conformal Monotonicity -/

private theorem contDiffAt_two_of_limitCylinder {N : ℕ} {M : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hlim : LimitCylinderProp M u φ) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ContDiffAt ℝ 2 φ x := by
  rcases hlim with ⟨ε₁, hε₁_pos, u_inf, _, _, hu_reg, _, _, hu_one, _⟩
  intro x hx
  have h1_mem : (1 : ℝ) ∈ Set.Icc (1 - ε₁) (1 + ε₁) := ⟨by linarith, by linarith⟩
  have hev : φ =ᶠ[𝓝 x] fun y ↦ u_inf y 1 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
      (hu_one y (ball_subset_closedBall hy)).symm
  exact (hu_reg.contDiffAt hx h1_mem).congr_of_eventuallyEq hev

private lemma smul_firstBasis_mem_geodesicPlane_and_normal {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    r • firstBasis N ∈ geodesicPlane N r ∧
      unitOuterNormal r (r • firstBasis N) = -firstBasis N := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hsub : r • firstBasis N - ellipticCenter N r = ellipticRadius r • firstBasis N := by
    rw [ellipticCenter_of_pos hpos, ← sub_smul]
    congr 1
    rw [ellipticRadius_def]
    field_simp [hr.1.ne']
    ring
  have hR : 0 < ellipticRadius r := ellipticRadius_pos hr.1
  have hnorm_sub : ‖r • firstBasis N - ellipticCenter N r‖ = ellipticRadius r := by
    rw [hsub, norm_smul, norm_firstBasis hpos, mul_one, Real.norm_of_nonneg hR.le]
  refine ⟨mem_geodesicPlane.2 ⟨mem_ball_zero_iff.2 ?_, hnorm_sub⟩, ?_⟩
  · rw [norm_smul, norm_firstBasis hpos, mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  · rw [unitOuterNormal_def, hnorm_sub, hsub, smul_smul, neg_mul, inv_mul_cancel₀ hR.ne',
      neg_one_smul]

private theorem normalDeriv_conformal_pos_and_radial_deriv_neg_core {N : ℕ} (hN : 2 ≤ N)
    {M : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hne : (movingPlaneSet N u).Nonempty)
    (hstop : stoppingPosition N u = 0)
    (hcyl : ∀ ψ ∈ omegaLimitSet u, LimitCylinderProp M u ψ)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u)
    (hrad : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y) :
    (∀ lam ∈ Set.Ioo 0 1, ∀ x₀ ∈ geodesicPlane N lam,
      normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0 ∧
        0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ
            (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r ∧
          deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r < 0) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 →
        deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • (‖x‖⁻¹ • x))) ‖x‖ < 0) ∧
      (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
        (1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₂ <
          (1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₁) := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hhopf : ∀ lam ∈ Set.Ioo 0 1, ∀ x₀ ∈ geodesicPlane N lam,
      normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0 ∧
        0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀ := by
    intro lam hlam x₀ hx₀
    have hnn : ∀ ψ ∈ omegaLimitSet u, ∀ x ∈ ellipticCap N lam, 0 ≤ psiLambda N lam ψ x :=
      fun ψ hψ x hx ↦ psiLambda_nonneg_of_gt_stoppingPosition hne (hstop.symm ▸ hlam) hψ hx
    rcases (psiLambda_pos_of_psiLambda_nonneg_core hN hlam hcyl hnn).1 φ hφ with
      ⟨ε₁, hε₁_pos, u_inf, f_inf, _, hu_reg, hu_cont, hu_one, ⟨M_c, hMc, hcb⟩, hpde, hz_pos⟩
    have hx₀_p := mem_geodesicPlane.1 hx₀
    have href_x₀ := ellipticReflect_eq_self_of_mem_geodesicPlane hlam.1 hx₀
    have hx₀_ne : x₀ ≠ ellipticCenter N lam := fun h ↦ by
      have hr := hx₀_p.2; rw [h, sub_self, norm_zero] at hr
      linarith [ellipticRadius_pos hlam.1]
    have hev_z : (fun x ↦ comparedSol N lam u_inf x 1) =ᶠ[𝓝 x₀] psiLambda N lam φ := by
      have href_ev : ∀ᶠ x in 𝓝 x₀, ellipticReflect lam x ∈ ball (0 : E N) 1 :=
        (continuousAt_ellipticReflect hx₀_ne).eventually
          (isOpen_ball.mem_nhds (href_x₀.symm ▸ hx₀_p.1))
      filter_upwards [isOpen_ball.mem_nhds hx₀_p.1, href_ev] with x hx_b hy_b
      rw [comparedSol_eq, psiLambda_def, hu_one _ (ball_subset_closedBall hy_b),
        hu_one x (ball_subset_closedBall hx_b)]
    have hφ_diff : DifferentiableAt ℝ φ x₀ :=
      (contDiffAt_two_of_limitCylinder (hcyl φ hφ) x₀ hx₀_p.1).differentiableAt (by norm_num)
    have hpsi_diff := (normalDeriv_comparedSol_on_geodesicPlane hN hlam hx₀ hφ_diff).1
    have hz1_diff : DifferentiableAt ℝ (fun x ↦ comparedSol N lam u_inf x 1) x₀ :=
      hpsi_diff.congr_of_eventuallyEq hev_z
    have hz_zero : comparedSol N lam u_inf x₀ 1 = 0 := by
      rw [comparedSol_eq, href_x₀, div_self (by positivity : 1 + ‖x₀‖ ^ 2 ≠ 0),
        Real.one_rpow, one_mul, sub_self]
    have hz_reg := hu_reg.comparedSol hN hlam
    have hnd_z := parabolic_hopf_lemma_geodesicPlane_slab hN hlam
      (t₁ := 1 - ε₁) (t₂ := 1 + ε₁) (t₀ := 1) ⟨by linarith, by linarith⟩ hx₀
      (continuousOn_comparedSol_slab hN hlam hu_cont) hz_zero
      (fun x hx t ht ↦ hz_pos x hx t ⟨ht.1, ht.2.le⟩)
      (fun x hx t ht ↦ hz_reg.contDiffAt hx ⟨ht.1.le, ht.2.le⟩)
      (fun x hx t ht ↦ hz_reg.differentiableAt_time hx ⟨ht.1.le, ht.2.le⟩)
      ⟨M_c, hMc, fun x hx t ht ↦ hcb x hx t ⟨ht.1.le, ht.2.le⟩⟩
      (fun x hx t ht ↦ hpde x hx t ⟨ht.1.le, ht.2.le⟩) hz1_diff
    rw [normalDeriv_eq_fderiv_of_differentiableAt hz1_diff, hev_z.fderiv_eq,
      ← normalDeriv_eq_fderiv_of_differentiableAt hpsi_diff] at hnd_z
    exact ⟨hnd_z,
      normalDeriv_conformalWeight_mul_pos_of_normalDeriv_psiLambda_neg hN hlam hx₀ hφ_diff hnd_z⟩
  set g : ℝ → ℝ := fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s
  set v : E N → ℝ := fun x ↦ conformalWeight N x * φ x
  have hg_eq : g = fun s : ℝ ↦ v (s • firstBasis N) := by
    ext s
    simp only [g, v, conformalWeight_def, radialProfile_def, norm_smul, norm_firstBasis hpos,
      mul_one, Real.norm_eq_abs, sq_abs]
  have hrad_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ g r ∧ deriv g r < 0 := by
    intro r hr
    obtain ⟨hx₀, hun⟩ := smul_firstBasis_mem_geodesicPlane_and_normal hN hr
    have hφ_diff : DifferentiableAt ℝ φ (r • firstBasis N) :=
      (contDiffAt_two_of_limitCylinder (hcyl φ hφ) _ (mem_geodesicPlane.1 hx₀).1).differentiableAt
        (by norm_num)
    have hv_diff : DifferentiableAt ℝ v (r • firstBasis N) :=
      (normalDeriv_comparedSol_on_geodesicPlane hN hr hx₀ hφ_diff).2.1
    have hline : HasDerivAt (fun s : ℝ ↦ s • firstBasis N) (firstBasis N) r := by
      simpa using (hasDerivAt_id r).smul_const (firstBasis N)
    have hg_has : HasDerivAt g (fderiv ℝ v (r • firstBasis N) (firstBasis N)) r := by
      rw [hg_eq]
      exact hv_diff.hasFDerivAt.comp_hasDerivAt r hline
    have hpos_nd := (hhopf r hr (r • firstBasis N) hx₀).2
    rw [normalDeriv_eq_fderiv_of_differentiableAt hv_diff, hun, map_neg, ← hg_has.deriv] at hpos_nd
    exact ⟨hg_has.differentiableAt, by linarith⟩
  have hray_deriv : ∀ x ∈ Metric.ball (0 : E N) 1, x ≠ 0 →
      deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • (‖x‖⁻¹ • x))) ‖x‖ < 0 := by
    intro x hx hx_ne
    have hr : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hx_ne, mem_ball_zero_iff.1 hx⟩
    set e := ‖x‖⁻¹ • x
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), inv_mul_cancel₀ hr.1.ne']
    have hev : (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • e)) =ᶠ[𝓝 ‖x‖] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      have hse_n : ‖s • e‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs.1.le, he, mul_one]
      have hs1_n : ‖s • firstBasis N‖ = s := by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_firstBasis hpos, mul_one]
      have hφ_eq := hrad (s • e) (mem_closedBall_zero_iff.2 (hse_n.trans_le hs.2.le))
        (s • firstBasis N) (mem_closedBall_zero_iff.2 (hs1_n.trans_le hs.2.le))
        (hse_n.trans hs1_n.symm)
      simp only [g, radialProfile_def, hφ_eq]
    rw [hev.deriv_eq]
    exact (hrad_deriv ‖x‖ hr).2
  have hg_anti : StrictAntiOn g (Set.Icc 0 1) := by
    have hφ_cont := ((mem_omegaLimitSet_iff u φ).1 hφ).1
    have hr_cont : ContinuousOn (radialProfile N φ) (Set.Icc 0 1) :=
      (hφ_cont.comp (continuous_id.smul continuous_const).continuousOn fun s hs ↦
        mem_closedBall_zero_iff.2 (by
          change ‖s • firstBasis N‖ ≤ 1
          rw [norm_smul, norm_firstBasis hpos, mul_one, Real.norm_of_nonneg hs.1]
          exact hs.2)).congr fun s _ ↦ (radialProfile_def N φ s).symm
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      (((continuous_const.add (continuous_id.pow 2)).rpow_const fun _ ↦
        Or.inl (by dsimp; positivity)).continuousOn).mul hr_cont
    exact strictAntiOn_of_deriv_neg (convex_Icc 0 1) hg_cont
      (by rw [interior_Icc]; exact fun r hr ↦ (hrad_deriv r hr).2)
  exact ⟨hhopf, hrad_deriv, hray_deriv, fun r₁ r₂ hr₁ hr₁₂ hr₂ ↦
    hg_anti ⟨hr₁, hr₁₂.le.trans hr₂⟩ ⟨hr₁.trans hr₁₂.le, hr₂⟩ hr₁₂⟩

/-! ### Section 5: Combined Core Assembly and Concrete Witness Preparation -/

private theorem asymptotic_symmetry_core {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hcyl : ∀ φ ∈ omegaLimitSet u, LimitCylinderProp M u φ)
    (horbit : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop →
      ∃ φ ∈ omegaLimitSet u, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoUniformlyOn (fun j x ↦ u x (t_seq (σ j))) φ atTop (Metric.closedBall 0 1)) :
    stoppingPosition N u = 0 ∧
      (omegaLimitSet u).Nonempty ∧
      ∀ φ ∈ omegaLimitSet u,
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 0 < φ x ∧ ContDiffAt ℝ 2 φ x) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          φ x = radialProfile N φ ‖x‖) ∧
        (∀ lam ∈ Set.Ioo 0 1, ∀ x₀ ∈ geodesicPlane N lam,
          normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0 ∧
            0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ
              (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r ∧
            deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r < 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 →
          deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • (‖x‖⁻¹ • x))) ‖x‖ < 0) ∧
        (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
          (1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₂ <
            (1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₁) := by
  have hstop_rot : ∀ O : E N ≃ₗᵢ[ℝ] E N, stoppingPosition N (fun x t ↦ u (O x) t) = 0 :=
    fun O ↦ stoppingPosition_eq_zero_core hN hM hf1 hf3 (hu_sol.comp_linearIsometryEquiv O)
      (fun x hx t ht ↦ hu_pos (O x) (by simpa [O.norm_map] using hx) t ht)
      (fun x hx t ht ↦ hu_bdd (O x) (by simpa [O.norm_map] using hx) t ht)
      (fun x hx t ht ↦ hut_nonneg (O x) (by simpa [O.norm_map] using hx) t ht)
      (limitCylinderProp_comp_linearIsometryEquiv O hcyl)
      (orbit_comp_linearIsometryEquiv O horbit)
  have hstop0 : stoppingPosition N u = 0 := hstop_rot (LinearIsometryEquiv.refl ℝ (E N))
  obtain ⟨φ₀, hφ₀, _⟩ := horbit (fun k : ℕ ↦ (k : ℝ)) tendsto_natCast_atTop_atTop
  have hne := movingPlaneSet_nonempty hN hM hf1 hf3 hu_sol hu_pos hu_bdd hut_nonneg
  refine ⟨hstop0, ⟨φ₀, hφ₀⟩, fun φ hφ ↦ ?_⟩
  obtain ⟨hrad, hprof⟩ := radial_of_stoppingPosition_all_rotations hN hM hf1 hf3 hu_sol
    hu_pos hu_bdd hut_nonneg hstop_rot hφ
  have hcd := contDiffAt_two_of_limitCylinder (hcyl φ hφ)
  have hpos_φ : ∀ x ∈ Metric.ball (0 : E N) 1, 0 < φ x := fun x hx ↦ by
    rcases hcyl φ hφ with ⟨ε₁, hε₁_pos, u_inf, _, _, _, _, _, hu_one, _, hu_bds, _⟩
    rw [← hu_one x (ball_subset_closedBall hx)]
    exact (hu_bds x hx 1 ⟨by linarith, by linarith⟩).1
  exact ⟨fun x hx ↦ ⟨hpos_φ x hx, hcd x hx⟩, hrad, hprof,
    normalDeriv_conformal_pos_and_radial_deriv_neg_core hN hne hstop0 hcyl hφ hrad⟩

private lemma standing_bounds_extend {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : E N → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) :
    ∃ M > (0 : ℝ), ∃ B_t ≥ (0 : ℝ), ∃ B_x ≥ (0 : ℝ),
      (∀ x ∈ Metric.closedBall (0 : E N) 1, ∀ t ≥ 0, |u x t| ≤ M) ∧
      (∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t) ∧
      (∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) := by
  obtain ⟨M, hM_ball⟩ := hu_bdd
  obtain ⟨B_t, hBt_ball⟩ := hut_bdd
  obtain ⟨B_x, hBx_ball⟩ := hgrad_bdd
  have h0_mem : (0 : E N) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hM_pos : 0 < M :=
    (hu_pos 0 h0_mem 1 zero_lt_one).trans_le
      ((le_abs_self _).trans (hM_ball 0 h0_mem 1 zero_lt_one))
  have hBt_nn : 0 ≤ B_t := (abs_nonneg _).trans (hBt_ball 0 h0_mem 1 zero_lt_one)
  have hBx_nn : 0 ≤ B_x := (norm_nonneg _).trans (hBx_ball 0 h0_mem 1 zero_lt_one)
  have hM_cl : ∀ x ∈ Metric.closedBall (0 : E N) 1, ∀ t ≥ 0, |u x t| ≤ M := by
    intro x hx t ht
    let inv (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)
    let p (m : ℕ) : E N × ℝ := ((1 - inv m) • x, t + inv m)
    have hinv_pos (m : ℕ) : 0 < inv m := by dsimp [inv]; positivity
    have hinv_lt (m : ℕ) : inv m < 1 :=
      (div_lt_one (by positivity : 0 < (m : ℝ) + 2)).2
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hp_ball (m : ℕ) : (p m).1 ∈ Metric.ball (0 : E N) 1 := by
      rw [mem_ball_zero_iff]
      change ‖(1 - inv m) • x‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hinv_lt m).le)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx)
        (sub_nonneg.2 (hinv_lt m).le)).trans_lt (by linarith [hinv_pos m])
    have hp_mem (m : ℕ) : p m ∈ Metric.closedBall (0 : E N) 1 ×ˢ Set.Ici 0 :=
      ⟨ball_subset_closedBall (hp_ball m), Set.mem_Ici.2 (by linarith [hinv_pos m])⟩
    have hinv_tend : Tendsto inv atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        dsimp [inv]; push_cast; ring
    have hp_tend : Tendsto p atTop (𝓝 (x, t)) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 - inv m) • x) atTop (𝓝 x) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_tend).smul_const x
      have h2 : Tendsto (fun m : ℕ ↦ t + inv m) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.add hinv_tend
      exact h1.prodMk_nhds h2
    have h_u_tend : Tendsto (fun m : ℕ ↦ |u (p m).1 (p m).2|) atTop (𝓝 |u x t|) :=
      ((hu_sol.continuousOn_closedBall (x, t) ⟨hx, ht⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
          (Eventually.of_forall hp_mem))).abs
    exact le_of_tendsto h_u_tend (Eventually.of_forall fun m ↦
      hM_ball _ (hp_ball m) _ (by dsimp [p]; linarith [hinv_pos m]))
  exact ⟨M, hM_pos, B_t, hBt_nn, B_x, hBx_nn, hM_cl, hBt_ball, hBx_ball⟩

private lemma limitCylinderProp_of_standing {N : ℕ} (hN : 1 ≤ N) {M B_x B_t : ℝ} (hM : 0 < M)
    (hBx : 0 ≤ B_x) (hBt : 0 ≤ B_t) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : E N → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∀ x ∈ Metric.closedBall (0 : E N) 1, ∀ t ≥ 0, |u x t| ≤ M)
    (hgrad : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, 0 ≤ deriv (u x) t)
    (hut_bdd : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, |deriv (u x) t| ≤ B_t) :
    ∀ φ ∈ omegaLimitSet u, LimitCylinderProp M u φ := fun _ hφ ↦
  exists_limit_cylinder_of_mem_omegaLimitSet hN hM hBx hBt hf1 hf2 hf3 hu_sol hu_pos hu_bdd
    hgrad hut_nonneg hut_bdd hφ

/-- **Full asymptotic symmetry and monotonicity package** (Section 4 of `arXiv:2409.05366v1`):
under the standing assumptions of Theorem 1.1, `stoppingPosition N u = 0`, `omegaLimitSet u` is
nonempty, and every `φ ∈ omegaLimitSet u` is strictly positive and `C^2` on `B_1(0)`, radially
symmetric on `closedBall 0 1`, has strictly positive conformal outer normal derivative on every
`geodesicPlane N lam`, and satisfies strict conformal radial monotonicity. -/
theorem asymptotic_symmetry_and_monotonicity {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) :
    stoppingPosition N u = 0 ∧
      (omegaLimitSet u).Nonempty ∧
      ∀ φ ∈ omegaLimitSet u,
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, 0 < φ x ∧ ContDiffAt ℝ 2 φ x) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y) ∧
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
          φ x = radialProfile N φ ‖x‖) ∧
        (∀ lam ∈ Set.Ioo 0 1, ∀ x₀ ∈ geodesicPlane N lam,
          normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0 ∧
            0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀) ∧
        (∀ r ∈ Set.Ioo (0 : ℝ) 1,
          DifferentiableAt ℝ
              (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r ∧
            deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r < 0) ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 →
          deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • (‖x‖⁻¹ • x))) ‖x‖ < 0) ∧
        (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
          (1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₂ <
            (1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₁) := by
  obtain ⟨M, hM, B_t, hBt, B_x, hBx, hM_cl, hBt_b, hBx_b⟩ :=
    standing_bounds_extend hu_sol hu_pos hu_bdd hut_bdd hgrad_bdd
  exact asymptotic_symmetry_core hN hM hf1 hf3 hu_sol hu_pos hM_cl hut_nonneg
    (limitCylinderProp_of_standing (by omega) hM hBx hBt hf1 hf2 hf3 hu_sol hu_pos hM_cl hBx_b
      hut_nonneg hBt_b)
    (fun t_seq ht_seq ↦ exists_subseq_orbit_tendstoUniformlyOn hu_sol hM.le hBx hM_cl hBx_b
      t_seq ht_seq)

/-- **Step 2 stopping position** (`\label{stopping_position}`, `main.tex` line 460):
`stoppingPosition N u = 0`. -/
theorem stoppingPosition_eq_zero {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) :
    stoppingPosition N u = 0 :=
  (asymptotic_symmetry_and_monotonicity hN hf1 hf2 hf3 hu_sol hu_pos hu_bdd hut_nonneg hut_bdd
    hgrad_bdd).1

/-- Interior `C^2` regularity of every `ω`-limit profile `φ ∈ omegaLimitSet u`. -/
theorem contDiffAt_two_of_mem_omegaLimitSet {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ContDiffAt ℝ 2 φ x := fun x hx ↦
  ((asymptotic_symmetry_and_monotonicity hN hf1 hf2 hf3 hu_sol hu_pos hu_bdd hut_nonneg hut_bdd
    hgrad_bdd).2.2 φ hφ).1 x hx |>.2

/-- **Hopf normal derivative on `T_λ`** (`\label{partialphipartialn_gep_0}`, `main.tex` lines
622–637): for every `φ ∈ omegaLimitSet u`, `λ ∈ (0, 1)`, and `x₀ ∈ geodesicPlane N lam`,
`∂(psiLambda N lam φ)/∂n(x₀) < 0` and `∂((1 + |x|^2)^{(N - 2)/2} φ)/∂n(x₀) > 0`. -/
theorem normalDeriv_conformal_pos_on_geodesicPlane {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : φ ∈ omegaLimitSet u) :
    ∀ lam ∈ Set.Ioo 0 1, ∀ x₀ ∈ geodesicPlane N lam,
      normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0 ∧
        0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀ :=
  ((asymptotic_symmetry_and_monotonicity hN hf1 hf2 hf3 hu_sol hu_pos hu_bdd hut_nonneg hut_bdd
    hgrad_bdd).2.2 φ hφ).2.2.2.1

/-- **Theorem 1.1** (`\label{main_theorem}`, `main.tex` lines 132–142 in `arXiv:2409.05366v1`):
under `(F1)`, `(F2)`, and `(F3)` for a positive bounded reaction-diffusion solution `u` with
nonnegative bounded `∂_t u` and bounded `∇ u` on `B_1(0) × (0, ∞)` (`N ≥ 2`), `omegaLimitSet u` is
nonempty and every `φ ∈ omegaLimitSet u` is either identically zero on `closedBall 0 1` or
radially symmetric about `0` with strictly negative radial derivative of
`(1 + r^2)^{(N - 2)/2} φ(r)` for `r ∈ (0, 1)` (and strict conformal decrease on `[0, 1]`). -/
theorem main_theorem {N : ℕ} (hN : 2 ≤ N) {f : ℝ → ℝ → ℝ → ℝ}
    (hf1 : SatisfiesF1 f) (hf2 : SatisfiesF2 f) (hf3 : SatisfiesF3 N f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hu_bdd : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, |u x t| ≤ M)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      0 ≤ deriv (u x) t)
    (hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      |deriv (u x) t| ≤ B_t)
    (hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      ‖∇ (fun y ↦ u y t) x‖ ≤ B_x) :
    (omegaLimitSet u).Nonempty ∧
      ∀ φ ∈ omegaLimitSet u,
        (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, φ x = 0) ∨
        ((∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
            ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ‖x‖ = ‖y‖ → φ x = φ y) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1,
            φ x = radialProfile N φ ‖x‖) ∧
          (∀ r ∈ Set.Ioo (0 : ℝ) 1,
            DifferentiableAt ℝ
                (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r ∧
              deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ s) r < 0) ∧
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, x ≠ 0 →
            deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * φ (s • (‖x‖⁻¹ • x))) ‖x‖ < 0) ∧
          (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
            (1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₂ <
              (1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ r₁)) := by
  have hfull := asymptotic_symmetry_and_monotonicity hN hf1 hf2 hf3 hu_sol hu_pos hu_bdd
    hut_nonneg hut_bdd hgrad_bdd
  refine ⟨hfull.2.1, fun φ hφ ↦ Or.inr ?_⟩
  rcases hfull.2.2 φ hφ with ⟨_, hrad, hprof, _, hrad_d, hray_d, hanti⟩
  exact ⟨hrad, hprof, hrad_d, hray_d, hanti⟩

private theorem witnessSol_standing_package {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF1 (witnessNonlinearity N) ∧
      SatisfiesF2 (witnessNonlinearity N) ∧
      SatisfiesF3 N (witnessNonlinearity N) ∧
      IsReactionDiffusionSolution (witnessNonlinearity N) (witnessSol N) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < witnessSol N x t) ∧
      ((0 : ℝ) < 2 ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0,
        |witnessSol N x t| ≤ 2) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
        0 < deriv (witnessSol N x) t ∧ 0 ≤ deriv (witnessSol N x) t ∧
          deriv (witnessSol N x) t ≤ 1 / 2) ∧
      (∃ B_x ≥ 0, ∀ O : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
          ‖∇ (fun y ↦ witnessSol N (O y) t) x‖ ≤ B_x) ∧
      ((fun x ↦ 2 * hemisphereProfile N x) ∈ omegaLimitSet (witnessSol N) ∧
        (fun x : EuclideanSpace ℝ (Fin N) ↦ 2 * hemisphereProfile N x) 0 = 2) := by
  obtain ⟨hpos, hbdd, hdt, ⟨B_x, hBx, hgrad⟩⟩ := witnessSol_pos_and_bounded (N := N)
  obtain ⟨hω, h0, _⟩ := omegaLimitSet_witnessSol (N := N)
  refine ⟨satisfiesF1_witnessNonlinearity, satisfiesF2_witnessNonlinearity hN,
    satisfiesF3_witnessNonlinearity, isReactionDiffusionSolution_witnessSol,
    hpos, ⟨two_pos, hbdd⟩,
    fun x hx t ht ↦ ⟨(hdt x hx t ht).1, (hdt x hx t ht).1.le, (hdt x hx t ht).2⟩,
    ⟨B_x, hBx, fun O x hx t ht ↦ ?_⟩, ⟨hω, h0⟩⟩
  rw [norm_gradient_comp_linearIsometryEquiv]
  exact hgrad (O x) (by simpa [O.norm_map] using hx) t ht

/-- Joint non-vacuity and nontrivial-branch witness for `main_theorem` on `witnessSol N`
for every dimension `N ≥ 2`: `(fun x ↦ 2 * hemisphereProfile N x) ∈ omegaLimitSet (witnessSol N)`
is nonzero at `0` (`= 2`), so it lies in the symmetric conformally decreasing branch of
`main_theorem`. -/
theorem main_theorem_witnessSol {N : ℕ} (hN : 2 ≤ N) :
    let φ₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 2 * hemisphereProfile N x
    stoppingPosition N (witnessSol N) = 0 ∧
      φ₀ ∈ omegaLimitSet (witnessSol N) ∧
      ¬ (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, φ₀ x = 0) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ
            (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ₀ s) r ∧
          deriv (fun s ↦ (1 + s ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ₀ s) r < 0) ∧
      (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ 1 →
        (1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ₀ r₂ <
          (1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * radialProfile N φ₀ r₁) := by
  obtain ⟨hf1, hf2, hf3, hu_sol, hu_pos, ⟨_, hu_bdd⟩, hdt, ⟨B_x, _, hgrad⟩, ⟨hω, h0⟩⟩ :=
    witnessSol_standing_package hN
  have hbdd_ball : ∃ M : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, |witnessSol N x t| ≤ M :=
    ⟨2, fun x hx t ht ↦ hu_bdd x (ball_subset_closedBall hx) t ht.le⟩
  have hut_nn : ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0, 0 ≤ deriv (witnessSol N x) t :=
    fun x hx t ht ↦ (hdt x hx t ht).2.1
  have hut_bdd : ∃ B_t : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0,
      |deriv (witnessSol N x) t| ≤ B_t :=
    ⟨1 / 2, fun x hx t ht ↦ by
      rw [abs_of_nonneg (hdt x hx t ht).2.1]; exact (hdt x hx t ht).2.2⟩
  have hgrad_bdd : ∃ B_x : ℝ, ∀ x ∈ Metric.ball (0 : E N) 1, ∀ t > 0,
      ‖∇ (fun y ↦ witnessSol N y t) x‖ ≤ B_x :=
    ⟨B_x, fun x hx t ht ↦ by
      simpa using hgrad (LinearIsometryEquiv.refl ℝ (E N)) x hx t ht⟩
  have hstop := stoppingPosition_eq_zero hN hf1 hf2 hf3 hu_sol hu_pos hbdd_ball hut_nn hut_bdd
    hgrad_bdd
  have hmain := main_theorem hN hf1 hf2 hf3 hu_sol hu_pos hbdd_ball hut_nn hut_bdd hgrad_bdd
  have hnonzero : ¬ (∀ x ∈ Metric.closedBall (0 : E N) 1,
      (fun y ↦ 2 * hemisphereProfile N y) x = 0) := fun h ↦ by
    have hz := h 0 (Metric.mem_closedBall_self zero_le_one)
    rw [h0] at hz
    norm_num at hz
  rcases hmain.2 _ hω with htriv | ⟨_, _, hrad_d, _, hanti⟩
  · exact absurd htriv hnonzero
  · exact ⟨hstop, hω, hnonzero, hrad_d, hanti⟩

end Papers.arxiv_2409_05366
