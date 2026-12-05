module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sang Bin Moon, Jong Gwang Kim, Ashish
   Chandra, Christopher Brinton, Abolfazl Hashemi, "Beyond Convexity: Proximal-Perturbed
   Lagrangian Methods for Efficient Functional Constrained Optimization", arXiv:2406.17107,
   https://arxiv.org/abs/2406.17107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17107.SoundLemmasPPALARates

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sound PPALA Constraint Bounds and Auxiliary Multiplier Stationarity (`arXiv:2406.17107`)

Formalization of the compactness-derived constraint bounds and the auxiliary-multiplier (`ν_k`)
ergodic primal stationarity rate for PPALA (`alg:ppala`) from Moon–Kim–Chandra–Brinton–Hashemi
(*Beyond Convexity: Proximal-Perturbed Lagrangian Methods for Efficient Functional Constrained
Optimization*, `arXiv:2406.17107`, 2025-10-28):

- `hasBoundedConstraintValAndJac_of_lipschitzGradG`: compactness-derived `B_g, M_g` bounds and
  Lipschitz continuity of `g` (`eq:bound_jacobian_gx`, `arxiv.tex:168-174`).
- `lem_rate_primal_stationarity_ppala_bound`: ergodic primal stationarity rate wrt `ν_k`
  (`eq:nu_ppala`, `lem_rate_primal_stationarity_ppala`; the slow-decay claim
  `‖bar_ν_T - bar_λ_T‖ = O(1/√T)` is refuted in `ConvexSlowRateCounterexample.lean`).

All omitted boundedness hypotheses (`‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ`), `L_ℓ`
calibration, and `k = 0` initialization consistency (`x_0 ∈ dom(r)`, `u_0 ∈ ℝᵐ_+`, `z_0 = optZ`,
`λ_0 = optLambda`) are stated explicitly.
-/

public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2406_17107

section PPALABounds

private lemma norm_add_three_sq_le_ppala_rates {E : Type*} [SeminormedAddCommGroup E]
    (a b c : E) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

private lemma smoothJacobianTransposeMul_norm_le_fderiv_rates {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {Mg : ℝ}
    (hg : DifferentiableAt ℝ g x) (hbd : ‖fderiv ℝ g x‖ ≤ Mg)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖smoothJacobianTransposeMul g x v‖ ≤ Mg * ‖v‖ := by
  set w := smoothJacobianTransposeMul g x v
  by_cases hw : ‖w‖ = 0
  · rw [hw]; exact mul_nonneg (le_trans (norm_nonneg _) hbd) (norm_nonneg _)
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hinner : ⟪w, w⟫_ℝ = ⟪v, fderiv ℝ g x w⟫_ℝ := by
      have hg_j : ∀ j : Fin m, DifferentiableAt ℝ (fun z ↦ g z j) x := fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hg
      have h1 : HasFDerivAt (fun z ↦ ⟪v, g z⟫_ℝ)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) w) x :=
        hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_g hg_j v)
      have h2 : HasFDerivAt (fun z ↦ ⟪v, g z⟫_ℝ)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v).comp (fderiv ℝ g x)) x :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v).hasFDerivAt.comp x
          hg.hasFDerivAt
      simpa [InnerProductSpace.toDual_apply_apply] using DFunLike.congr_fun (h1.unique h2) w
    have hsq : ‖w‖ ^ 2 ≤ (Mg * ‖v‖) * ‖w‖ := by
      calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
        _ = ⟪v, fderiv ℝ g x w⟫_ℝ := hinner
        _ ≤ ‖v‖ * ‖fderiv ℝ g x w‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖fderiv ℝ g x‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm w) (norm_nonneg _)
        _ ≤ ‖v‖ * (Mg * ‖w‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
              (norm_nonneg _)
        _ = (Mg * ‖v‖) * ‖w‖ := by ring
    nlinarith

/-- Derivation of uniform constraint-value, Jacobian-norm, and Lipschitz bounds `B_g, M_g > 0`
on `dom(r)` from compact domain (`Assumption 4`) and `L_g`-Lipschitz `∇g` (`Assumption 3`)
(`eq:bound_jacobian_gx`, `arxiv.tex:168-174`). -/
theorem hasBoundedConstraintValAndJac_of_lipschitzGradG {n m : ℕ}
    {P : FuncConstrainedProb n m} {Lg Dx : ℝ}
    (hr : IsProperClosedConvex P.r) (hLg : HasLipschitzGradG P Lg)
    (hDx : HasBoundedDom P Dx) :
    ∃ Bg Mg : ℝ, HasBoundedConstraintValAndJac P Bg Mg := by
  have hr' := isProperClosedConvex_iff.mp hr
  have hLg' := hasLipschitzGradG_iff.mp hLg
  have hDx' := hasBoundedDom_iff.mp hDx
  have hg_cont : ContinuousOn (fun x ↦ ‖P.g x‖) (effDom P.r) := fun x hx ↦
    ((hLg'.2.1 x hx).continuousAt.norm).continuousWithinAt
  obtain ⟨xg, _, hxg⟩ := hDx'.2.1.exists_isMaxOn hDx'.1 hg_cont
  obtain ⟨x0, hx0⟩ := hDx'.1
  have hDx_nn : 0 ≤ Dx := by
    have h0 := hDx'.2.2 x0 hx0 x0 hx0; rw [sub_self, norm_zero] at h0; exact h0
  set Bg := max 1 ‖P.g xg‖
  set Mg := max 1 (‖fderiv ℝ P.g x0‖ + Lg * Dx)
  have hBg_pos : 0 < Bg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_bd : ∀ x ∈ effDom P.r, ‖P.g x‖ ≤ Bg := fun x hx ↦ (hxg hx).trans (le_max_right _ _)
  have hjac_bd : ∀ x ∈ effDom P.r, ‖fderiv ℝ P.g x‖ ≤ Mg := fun x hx ↦ by
    have h1 := norm_le_norm_sub_add (fderiv ℝ P.g x) (fderiv ℝ P.g x0)
    have h2 := hLg'.2.2 x hx x0 hx0
    have h3 : Lg * ‖x - x0‖ ≤ Lg * Dx := mul_le_mul_of_nonneg_left (hDx'.2.2 x hx x0 hx0) hLg'.1.le
    exact (h1.trans (by linarith)).trans (le_max_right _ _)
  have hconv : Convex ℝ (effDom P.r) := by
    intro x hx y hy a b ha hb hab
    rw [mem_effDom_iff] at hx hy ⊢
    have hpx : (x, (P.r x).toReal) ∈
        {p : EuclideanSpace ℝ (Fin n) × ℝ | P.r p.1 ≤ (p.2 : EReal)} :=
      le_of_eq (EReal.coe_toReal hx (hr'.1.ne_bot x)).symm
    have hpy : (y, (P.r y).toReal) ∈
        {p : EuclideanSpace ℝ (Fin n) × ℝ | P.r p.1 ≤ (p.2 : EReal)} :=
      le_of_eq (EReal.coe_toReal hy (hr'.1.ne_bot y)).symm
    have hcomb := hr'.2.2 hpx hpy ha hb hab
    change P.r (a • x + b • y) ≤ ((a * (P.r x).toReal + b * (P.r y).toReal : ℝ) : EReal) at hcomb
    exact ne_of_lt (lt_of_le_of_lt hcomb (EReal.coe_lt_top _))
  have hglip : ∀ x ∈ effDom P.r, ∀ x' ∈ effDom P.r, ‖P.g x - P.g x'‖ ≤ Mg * ‖x - x'‖ :=
    fun x hx x' hx' ↦ by
      rw [norm_sub_rev (P.g x) (P.g x'), norm_sub_rev x x']
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hLg'.2.1 hjac_bd hconv hx hx'
  exact ⟨Bg, Mg, hasBoundedConstraintValAndJac_iff.mpr ⟨hBg_pos, hMg_pos, hg_bd, hjac_bd, hglip⟩⟩

/-- Ergodic primal stationarity convergence rate and vanishing limit with respect to the
auxiliary nonnegative multiplier `ν_k` (`eq:nu_ppala`, `lem_rate_primal_stationarity_ppala`,
`arxiv.tex:550-556`), noting the exact cancellation of `λ_{k+1} - μ_{k+1}` in
`ν_k - (λ_{k+1} + ρ(g(x_{k+1}) + u_{k+1}))`. All omitted boundedness hypotheses
(`‖λ_k‖ ≤ B_λ`, `‖u_k‖ ≤ B_u`, `‖μ_k‖ ≤ B_μ`), `L_ℓ` calibration, and `k = 0` initialization
consistency are stated explicitly. -/
theorem lem_rate_primal_stationarity_ppala_bound {n m : ℕ} {P : FuncConstrainedProb n m}
    {Lf Lg Bg Mg Dx Bla Bu Bmu Ll : ℝ} {hp : PPALAParams Ll Mg} {wSeq : ℕ → AlgoState n m}
    (hr : IsProperClosedConvex P.r) (hLf : HasLipschitzGradF P Lf)
    (hLg : HasLipschitzGradG P Lg) (hBg : HasBoundedConstraintValAndJac P Bg Mg)
    (hDx : HasBoundedDom P Dx) (htraj : IsPPALATrajectory P hp wSeq)
    (hx0 : (wSeq 0).x ∈ effDom P.r) (hu0 : (wSeq 0).u ∈ nonnegOrthant m)
    (hz0 : (wSeq 0).z = optZ hp.alpha (wSeq 0).lam (wSeq 0).mu)
    (hlam0 : (wSeq 0).lam = optLambda P (rhoParam hp.alpha hp.beta)
      (wSeq 0).x (wSeq 0).u (wSeq 0).mu)
    (hBla : ∀ k : ℕ, ‖(wSeq k).lam‖ ≤ Bla) (hBu : ∀ k : ℕ, ‖(wSeq k).u‖ ≤ Bu)
    (hBmu : ∀ k : ℕ, ‖(wSeq k).mu‖ ≤ Bmu)
    (hLl : Ll = Lf + Lg * Bla + rhoParam hp.alpha hp.beta * (Lg * Bu + Lg * Bg + Mg ^ 2)) :
    (∀ k : ℕ, ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k ∈ nonnegOrthant m) ∧
    ∃ zetaNu : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, ∃ v ∈ convexSubdiff P.r (wSeq (k + 1)).x,
        ∃ w ∈ subgradMulSet P.g (wSeq (k + 1)).x
            (ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k),
          ∇ P.f (wSeq (k + 1)).x + v + w = zetaNu k ∧
          ∇ P.f (wSeq (k + 1)).x + v +
            smoothJacobianTransposeMul P.g (wSeq (k + 1)).x
              (ppalaNu (rhoParam hp.alpha hp.beta) hp.tau wSeq k) = zetaNu k) ∧
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖zetaNu k‖ ^ 2)
        atTop (𝓝 0) ∧
      (hp.q = 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖zetaNu k‖ ^ 2 ≤
            C1' / (T : ℝ) + C2' * Real.log ((T : ℝ) + 1) / (T : ℝ)) ∧
      (hp.q < 1 → ∃ C1' C2' : ℝ, 0 ≤ C1' ∧ 0 ≤ C2' ∧
        ∀ T : ℕ, 1 ≤ T →
          (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖zetaNu k‖ ^ 2 ≤
            C1' / (T : ℝ) + C2' / (T : ℝ) ^ hp.q) := by
  set rho := rhoParam hp.alpha hp.beta
  have hrho : 0 < rho := rhoParam_pos (lt_trans zero_lt_one hp.alpha_gt_one) hp.beta_pos
  have hLg' := hasLipschitzGradG_iff.mp hLg
  have hBg' := hasBoundedConstraintValAndJac_iff.mp hBg
  have hMg_pos : 0 < Mg := hBg'.2.1
  have hsub_all : ∀ k : ℕ, ∃ v ∈ convexSubdiff P.r (wSeq (k + 1)).x,
      gradXppalSmooth P rho (wSeq (k + 1)).x (wSeq (k + 1)).u (wSeq (k + 1)).lam + v =
        (ppalaPrimalResidual P rho hp.eta wSeq k).1 := fun k ↦
    (lem_upper_bound_primal_gradient hr hLf hLg hBg htraj hx0 hlam0 hBla hBu k).2.2.1
  choose v_seq hv_mem hv_eq using hsub_all
  let zetaNu : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    ∇ P.f (wSeq (k + 1)).x + v_seq k +
      smoothJacobianTransposeMul P.g (wSeq (k + 1)).x (ppalaNu rho hp.tau wSeq k)
  refine ⟨ppalaNu_mem_nonnegOrthant htraj, zetaNu, fun k ↦ ⟨v_seq k, hv_mem k,
      smoothJacobianTransposeMul P.g (wSeq (k + 1)).x (ppalaNu rho hp.tau wSeq k), ?_, rfl, rfl⟩,
      ?_⟩
  · have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
    exact smoothJacobianTransposeMul_mem_subgradMulSet_of_differentiableAt _ fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp _ (hLg'.2.1 _ hxk1)
  obtain ⟨K0, K1, hK0, hK1, hres_sum⟩ := ppala_residual_sum_of_iterates hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  obtain ⟨c3, B0, hc3, hB0, hit_sum⟩ := ppala_iterates_sum_core hr hLf hLg hBg hDx htraj
    hx0 hu0 hz0 hlam0 hBla hBu hBmu hLl
  have hzeta_bd : ∀ k : ℕ, ‖zetaNu k‖ ^ 2 ≤
      3 * ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
        (9 * Mg ^ 4 * rho ^ 2) * ‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 +
        (9 * Mg ^ 2 * rho ^ 2 + 3 * Mg ^ 2 * (1 / hp.tau - rho) ^ 2) *
          ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2 +
        (9 * Mg ^ 2 / 4) * (ppalaDelta hp.p hp.q k) ^ 2 := fun k ↦ by
    set wk := wSeq k
    set wk1 := wSeq (k + 1)
    have hxk1 := ppala_traj_mem_effDom htraj hx0 (k + 1)
    have hstep := (isPPALATrajectory_iff P hp wSeq).mp htraj k
    set mul1 := wk1.lam + rho • (P.g wk1.x + wk1.u)
    have hmul1 : mul1 = wk1.lam + (wk1.lam - wk1.mu) := by
      dsimp only [mul1]; rw [hstep.2.2.2.1, add_sub_cancel_left]
    have hdiff_nu : ppalaNu rho hp.tau wSeq k - mul1 =
        (wk.lam - wk1.lam) + (1 / hp.tau - rho) • (wk1.u - wk.u) := by
      rw [ppalaNu_def, hmul1]; dsimp only [wk, wk1]; abel
    have hjac_add : ∀ a b : EuclideanSpace ℝ (Fin m),
        smoothJacobianTransposeMul P.g wk1.x (a + b) =
          smoothJacobianTransposeMul P.g wk1.x a + smoothJacobianTransposeMul P.g wk1.x b :=
      fun a b ↦ by
        simp only [smoothJacobianTransposeMul_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    have hres_rew : ∇ P.f wk1.x + v_seq k + smoothJacobianTransposeMul P.g wk1.x mul1 =
        (ppalaPrimalResidual P rho hp.eta wSeq k).1 := by
      have hv := hv_eq k; rw [gradXppalSmooth_def] at hv; rw [← hv]; abel
    have hsplit : zetaNu k = (ppalaPrimalResidual P rho hp.eta wSeq k).1 +
        smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam) +
        smoothJacobianTransposeMul P.g wk1.x ((1 / hp.tau - rho) • (wk1.u - wk.u)) := by
      dsimp only [zetaNu]
      calc ∇ P.f wk1.x + v_seq k +
            smoothJacobianTransposeMul P.g wk1.x (ppalaNu rho hp.tau wSeq k)
          = (∇ P.f wk1.x + v_seq k + smoothJacobianTransposeMul P.g wk1.x mul1) +
              smoothJacobianTransposeMul P.g wk1.x (ppalaNu rho hp.tau wSeq k - mul1) := by
            rw [smoothJacobianTransposeMul_sub_right]; abel
        _ = (ppalaPrimalResidual P rho hp.eta wSeq k).1 +
              smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam) +
              smoothJacobianTransposeMul P.g wk1.x ((1 / hp.tau - rho) • (wk1.u - wk.u)) := by
            rw [hres_rew, hdiff_nu, hjac_add]; abel
    have h3 := norm_add_three_sq_le_ppala_rates (ppalaPrimalResidual P rho hp.eta wSeq k).1
      (smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam))
      (smoothJacobianTransposeMul P.g wk1.x ((1 / hp.tau - rho) • (wk1.u - wk.u)))
    rw [← hsplit] at h3
    have hlam_n : ‖smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam)‖ ^ 2 ≤
        Mg ^ 2 * ‖wk1.lam - wk.lam‖ ^ 2 := by
      have hjb := smoothJacobianTransposeMul_norm_le_fderiv_rates
        (hLg'.2.1 _ hxk1) (hBg'.2.2.2.1 _ hxk1) (wk.lam - wk1.lam)
      rw [norm_sub_rev] at hjb
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hjb 2
    have hrel := (lem_iterates_relations hBg htraj hx0 hlam0 k).2.2.2.2
    have hlam_scaled : 3 * ‖smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam)‖ ^ 2 ≤
        (9 * Mg ^ 4 * rho ^ 2) * ‖wk1.x - wk.x‖ ^ 2 +
          (9 * Mg ^ 2 * rho ^ 2) * ‖wk1.u - wk.u‖ ^ 2 +
          (9 * Mg ^ 2 / 4) * (ppalaDelta hp.p hp.q k) ^ 2 := by
      calc 3 * ‖smoothJacobianTransposeMul P.g wk1.x (wk.lam - wk1.lam)‖ ^ 2
          ≤ (3 * Mg ^ 2) * ‖wk1.lam - wk.lam‖ ^ 2 := by linarith
        _ ≤ (3 * Mg ^ 2) * (3 * rho ^ 2 * Mg ^ 2 * ‖wk1.x - wk.x‖ ^ 2 +
              3 * rho ^ 2 * ‖wk1.u - wk.u‖ ^ 2 + 3 * (ppalaDelta hp.p hp.q k) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hrel (by positivity)
        _ = _ := by ring
    have hu_n : 3 * ‖smoothJacobianTransposeMul P.g wk1.x
        ((1 / hp.tau - rho) • (wk1.u - wk.u))‖ ^ 2 ≤
        (3 * Mg ^ 2 * (1 / hp.tau - rho) ^ 2) * ‖wk1.u - wk.u‖ ^ 2 := by
      have hjb := smoothJacobianTransposeMul_norm_le_fderiv_rates
        (hLg'.2.1 _ hxk1) (hBg'.2.2.2.1 _ hxk1) ((1 / hp.tau - rho) • (wk1.u - wk.u))
      rw [norm_smul, Real.norm_eq_abs] at hjb
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hjb 2
      rw [mul_pow, mul_pow, sq_abs] at hsq; linarith
    linarith
  set M_it := max (9 * Mg ^ 4 * rho ^ 2)
    (9 * Mg ^ 2 * rho ^ 2 + 3 * Mg ^ 2 * (1 / hp.tau - rho) ^ 2)
  have hM_it : 0 ≤ M_it := le_trans (by positivity) (le_max_left _ _)
  set S2 := 2 + 1 / (hp.p ^ 2 * (2 * hp.q - 1))
  have h2q : 0 < 2 * hp.q - 1 := by linarith [hp.q_gt]
  have hp_pos := hp.p_pos
  have hS2 : 0 ≤ S2 := by positivity
  set A0 := 3 * K0 + M_it * B0 + (9 * Mg ^ 2 / 4) * S2
  set A1 := 3 * K1 + M_it * (1 / (rho * c3))
  have hA0 : 0 ≤ A0 := by dsimp only [A0]; positivity
  have hA1 : 0 ≤ A1 := by dsimp only [A1]; positivity
  refine avg_rates_of_delta_sum (A0 := A0) (A1 := A1)
    (fun k ↦ sq_nonneg _) hp.p_pos (lt_trans (by norm_num) hp.q_gt)
    hp.q_le hA0 hA1 fun T hT ↦ ?_
  have hres_T : ∑ k ∈ Finset.range T, ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 ≤
      K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k :=
    (Finset.sum_le_sum fun k _ ↦ by
      linarith [sq_nonneg ‖(ppalaPrimalResidual P rho hp.eta wSeq k).2.1‖]).trans (hres_sum T hT)
  have hit_T := hit_sum T hT
  have hd2_T := sum_ppalaDelta_sq_le hp.p_pos hp.q_gt T
  calc ∑ k ∈ Finset.range T, ‖zetaNu k‖ ^ 2
      ≤ 3 * ∑ k ∈ Finset.range T, ‖(ppalaPrimalResidual P rho hp.eta wSeq k).1‖ ^ 2 +
          M_it * ∑ k ∈ Finset.range T,
            (‖(wSeq (k + 1)).x - (wSeq k).x‖ ^ 2 + ‖(wSeq (k + 1)).u - (wSeq k).u‖ ^ 2) +
          (9 * Mg ^ 2 / 4) * ∑ k ∈ Finset.range T, (ppalaDelta hp.p hp.q k) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hkx := mul_le_mul_of_nonneg_right (le_max_left _ _ : 9 * Mg ^ 4 * rho ^ 2 ≤ M_it)
          (sq_nonneg ‖(wSeq (k + 1)).x - (wSeq k).x‖)
        have hku := mul_le_mul_of_nonneg_right
          (le_max_right _ _ : 9 * Mg ^ 2 * rho ^ 2 + 3 * Mg ^ 2 * (1 / hp.tau - rho) ^ 2 ≤ M_it)
          (sq_nonneg ‖(wSeq (k + 1)).u - (wSeq k).u‖)
        linarith [hzeta_bd k]
    _ ≤ 3 * (K0 + K1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k) +
          M_it * (B0 + (1 / (rho * c3)) * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k) +
          (9 * Mg ^ 2 / 4) * S2 := by gcongr
    _ = A0 + A1 * ∑ k ∈ Finset.range T, ppalaDelta hp.p hp.q k := by dsimp only [A0, A1]; ring

end PPALABounds

end Papers.arxiv_2406_17107
