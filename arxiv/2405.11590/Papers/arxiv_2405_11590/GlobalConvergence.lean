module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v1), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.SafetyAndStability

/-!
# Global Ergodic Convergence and Complexity of DRFGT (`arXiv:2405.11590v1`)

This module establishes the cumulative consensus-error bound (`cor:sum_x`), global ergodic
stationarity and consensus convergence (`thm:ergodic`), warm-started Algorithm 1 index-shifted
counterparts, and the $\mathcal{O}(1/\mathrm{tol})$ iteration complexity bound for DRFGT from
`arXiv:2405.11590v1` (`root.tex`, Section 4.2; `appendix.tex`, Section A.3), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_11590.ergodicMaxStep`, `ergodicMaxStep_def`, `ergodicMaxStep_pos`:
  global ergodic step-size upper bound combining LTI stability and descent dominance.
* `Papers.arxiv_2405_11590.drfgtIter_sum_consensus_x_sq_le`,
  `drfgtIter_sum_consensus_x_sq_le_of_homogeneous`,
  `drfgtWarmIter_sum_consensus_x_sq_le`,
  `drfgtWarmIter_sum_consensus_x_sq_le_of_homogeneous`:
  cumulative primal consensus bounds (`cor:sum_x`).
* `Papers.arxiv_2405_11590.drfgtIter_sum_ergodic_le`,
  `drfgtIter_ergodic_convergence`,
  `drfgtIter_ergodic_convergence_of_homogeneous`,
  `drfgtWarmIter_ergodic_convergence`,
  `drfgtWarmIter_ergodic_convergence_of_homogeneous`:
  ergodic stationarity and consensus convergence (`thm:ergodic`).
* `Papers.arxiv_2405_11590.drfgtIter_ergodic_complexity`:
  $\mathcal{O}(1/\mathrm{tol})$ iteration complexity for simultaneous landing-field stationarity
  and network consensus on the compact safety region.

## Source correspondence

* Cumulative consensus bound (`root.tex:560-567`; `appendix.tex:625-701`):
  `drfgtIter_sum_consensus_x_sq_le`, `drfgtIter_sum_consensus_x_sq_le_of_homogeneous`,
  `drfgtWarmIter_sum_consensus_x_sq_le`.
* Global ergodic convergence (`root.tex:573-592`; `appendix.tex:706-825`):
  `ergodicMaxStep`, `drfgtIter_sum_ergodic_le`, `drfgtIter_ergodic_convergence`,
  `drfgtIter_ergodic_convergence_of_homogeneous`, `drfgtWarmIter_ergodic_convergence`.
* Iteration complexity (`root.tex:186`): `drfgtIter_ergodic_complexity`.

## Formalization notes

See `Papers/arxiv_2405_11590/README.md#formalization-notes` for the explicit initial
gradient-heterogeneity term $\|\mathbf{y}_0 - \bar{\mathbf{y}}_0\|_{\mathrm{F}}^2$ retained
in the general bounds and Algorithm 1's `k + 1` warm-start index shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Ergodic Step-Size Threshold and Indexing Helpers -/

/-- Step-size upper bound for global ergodic convergence of DRFGT:
$$\min\left\{
  \frac{(1 - \sigma_W^2)^2}{1 + \sigma_W^2}\frac{1}{16 L'},\;
  \sqrt[3]{\frac{\rho(1 - \sigma_W^2)^4}{(1 + \sigma_W^2)^2 C^2}}\frac{1}{4 L'},\;
  \frac{\rho}{8 L'}
\right\}.$$ -/
def ergodicMaxStep (σW Lp ρ C : ℝ) : ℝ :=
  min ((1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp)))
    (min
      ((ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) * (1 / (4 * Lp)))
      (ρ / (8 * Lp)))

theorem ergodicMaxStep_def (σW Lp ρ C : ℝ) :
    ergodicMaxStep σW Lp ρ C =
      min ((1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp)))
        (min
          ((ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) * (1 / (4 * Lp)))
          (ρ / (8 * Lp))) := by rfl

/-- Positivity of `ergodicMaxStep σW Lp ρ C` whenever `0 ≤ σW < 1` and `Lp, ρ, C > 0`. -/
theorem ergodicMaxStep_pos {σW Lp ρ C : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hρ : 0 < ρ) (hC : 0 < C) :
    0 < ergodicMaxStep σW Lp ρ C := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1p : 0 < 1 + σW ^ 2 := by positivity
  have hrad : 0 < ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2) := by positivity
  rw [ergodicMaxStep_def]
  exact lt_min (by positivity)
    (lt_min (mul_pos (Real.rpow_pos_of_pos hrad _) (by positivity)) (by positivity))

private lemma norm_add_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E]
    (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma sum_Icc_pred_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, g (k - 1) = ∑ k ∈ Finset.range K, g k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), Nat.add_sub_cancel, ih, Finset.sum_range_succ]

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (g : ℕ → M) (K : ℕ) :
    ∑ k ∈ Finset.range K, g (k + 1) = ∑ k ∈ Finset.Icc 1 K, g k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos K)]

private lemma sum_range_le_sum_Icc_of_zero {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hgnn : ∀ k : ℕ, 0 ≤ g k) (K : ℕ) :
    ∑ k ∈ Finset.range K, g k ≤ ∑ k ∈ Finset.Icc 1 K, g k := by
  rcases K with _ | K
  · simp
  · rw [Finset.sum_range_succ', hg0, add_zero, sum_range_succ_eq_sum_Icc,
      Finset.sum_Icc_succ_top (Nat.succ_pos K)]
    linarith [hgnn (K + 1)]

private lemma stackMat_sub_stackAvg_drfgtIter_zero_x {n d r : ℕ} (hn : 0 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ) :
    stackMat (drfgtIter W α lam f x₀ 0).x - stackAvg (drfgtIter W α lam f x₀ 0).x = 0 := by
  have hx0 : (drfgtIter W α lam f x₀ 0).x = fun _ ↦ x₀ := by ext i a b; simp
  rw [hx0, stackAvg_def, netAvg_const hn x₀, sub_self]

private lemma stackMat_sub_stackAvg_drfgtIter_zero_y_of_homogeneous {n d r : ℕ} (hn : 0 < n)
    (W : Matrix (Fin n) (Fin n) ℝ) (α lam : ℝ)
    (f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ) (x₀ : Matrix (Fin d) (Fin r) ℝ)
    (hy₀ : ∀ i j : Fin n, landingField lam (f i) x₀ = landingField lam (f j) x₀) :
    stackMat (drfgtIter W α lam f x₀ 0).y - stackAvg (drfgtIter W α lam f x₀ 0).y = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hy0 : (drfgtIter W α lam f x₀ 0).y = fun _ ↦ landingField lam (f i₀) x₀ := by
    ext i a b; simp [hy₀ i i₀]
  rw [hy0, stackAvg_def, netAvg_const hn _, sub_self]

/-! ### 2. Cumulative Primal Consensus Bounds -/

/-- Cumulative primal consensus error bound along `drfgtIter` under safe and stable step sizes,
retaining the explicit initial gradient-heterogeneity residual `‖Y₀ - Ȳ₀‖²`. -/
theorem drfgtIter_sum_consensus_x_sq_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_stab : α < (1 - mixingSecondSingularValue W ^ 2) ^ 2 /
      (1 + mixingSecondSingularValue W ^ 2) * (1 / (16 * combinedLip L γ lam ε f)))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (K : ℕ) :
    let st := drfgtIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    ∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
      8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) *
          ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (st (k - 1)).y‖ ^ 2 := by
  intro st σW Lp
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hσ0 : 0 ≤ σW := mixingSecondSingularValue_nonneg W
  have hσ1 : σW < 1 := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  obtain ⟨hξ, hu1, hstep, _⟩ :=
    drfgtIter_stability_system hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀
  have hlti := lti_two_sum_second_le hσ0 hσ1 hLp_pos hα0.le hα_stab hξ hu1 hstep K
  have hx0_zero : stackMat (drfgtIter W α lam f x₀ 0).x -
      stackAvg (drfgtIter W α lam f x₀ 0).x = 0 :=
    stackMat_sub_stackAvg_drfgtIter_zero_x hn W α lam f x₀
  simp only [stabilityState_one, stabilityState_zero, stabilityInput_zero, hx0_zero, norm_zero,
    zero_pow two_ne_zero, mul_zero, add_zero, ← Finset.mul_sum] at hlti
  have hdiv := (le_div_iff₀' hLp_pos).mpr hlti
  refine hdiv.trans_eq ?_
  dsimp only [st, σW, Lp]
  rw [sum_Icc_pred_eq_sum_range (fun k ↦ ‖stackAvg (drfgtIter W α lam f x₀ k).y‖ ^ 2) K,
    mixingRatio_def]
  have hLp_ne : combinedLip L γ lam ε f ≠ 0 := hLp_pos.ne'
  have h1σ_ne : 1 - mixingSecondSingularValue W ^ 2 ≠ 0 := h1σ.ne'
  field_simp [hLp_ne, h1σ_ne]
  ring

/-- Cumulative primal consensus error bound along `drfgtIter` under homogeneous initial landing
fields `∀ i j, landingField lam (f i) x₀ = landingField lam (f j) x₀`. -/
theorem drfgtIter_sum_consensus_x_sq_le_of_homogeneous {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_stab : α < (1 - mixingSecondSingularValue W ^ 2) ^ 2 /
      (1 + mixingSecondSingularValue W ^ 2) * (1 / (16 * combinedLip L γ lam ε f)))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    (hy₀ : ∀ i j : Fin n, landingField lam (f i) x₀ = landingField lam (f j) x₀) (K : ℕ) :
    let st := drfgtIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    ∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
      (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) *
        ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (st (k - 1)).y‖ ^ 2 := by
  intro st σW Lp
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have h := drfgtIter_sum_consensus_x_sq_le hnet hsm hε0 hε34 hlam hα0 hα_safe hα_stab hx₀ K
  have hy0_zero : stackMat (st 0).y - stackAvg (st 0).y = 0 :=
    stackMat_sub_stackAvg_drfgtIter_zero_y_of_homogeneous hn W α lam f x₀ hy₀
  simpa only [st, σW, Lp, hy0_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] using h

/-- Shifted cumulative primal consensus error bound for the warm-started register trajectory
`drfgtWarmIter` (index-shifted by `k ↦ k + 1`). -/
theorem drfgtWarmIter_sum_consensus_x_sq_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_stab : α < (1 - mixingSecondSingularValue W ^ 2) ^ 2 /
      (1 + mixingSecondSingularValue W ^ 2) * (1 / (16 * combinedLip L γ lam ε f)))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (K : ℕ) :
    let wt := drfgtWarmIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    ∑ k ∈ Finset.Icc 1 K, ‖stackMat (wt (k + 1)).x - stackAvg (wt (k + 1)).x‖ ^ 2 ≤
      8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (wt 1).y - stackAvg (wt 1).y‖ ^ 2 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) *
          ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (wt k).y‖ ^ 2 := by
  intro wt σW Lp
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hx_eq : ∀ k : ℕ, (wt (k + 1)).x = (drfgtIter W α lam f x₀ k).x := fun k ↦ by
    rw [← DRFGTWarmState.toState_x, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have hy_eq : ∀ k : ℕ, (wt (k + 1)).y = (drfgtIter W α lam f x₀ k).y := fun k ↦ by
    rw [← DRFGTWarmState.toState_y, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have h := drfgtIter_sum_consensus_x_sq_le hnet hsm hε0 hε34 hlam hα0 hα_safe hα_stab hx₀ K
  have hsum_y : ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (drfgtIter W α lam f x₀ (k - 1)).y‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (wt k).y‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← hy_eq (k - 1), Nat.sub_add_cancel hk1]
  simpa only [hx_eq, hy_eq 0, hsum_y] using h

/-- Shifted homogeneous cumulative primal consensus error bound for `drfgtWarmIter`. -/
theorem drfgtWarmIter_sum_consensus_x_sq_le_of_homogeneous {n d r : ℕ}
    {G_net : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_stab : α < (1 - mixingSecondSingularValue W ^ 2) ^ 2 /
      (1 + mixingSecondSingularValue W ^ 2) * (1 / (16 * combinedLip L γ lam ε f)))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    (hy₀ : ∀ i j : Fin n, landingField lam (f i) x₀ = landingField lam (f j) x₀) (K : ℕ) :
    let wt := drfgtWarmIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    ∑ k ∈ Finset.Icc 1 K, ‖stackMat (wt (k + 1)).x - stackAvg (wt (k + 1)).x‖ ^ 2 ≤
      (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) *
        ∑ k ∈ Finset.Icc 1 K, ‖stackAvg (wt k).y‖ ^ 2 := by
  intro wt σW Lp
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hy1 : (wt 1).y = (drfgtIter W α lam f x₀ 0).y := by
    rw [← DRFGTWarmState.toState_y, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have hy1_zero : stackMat (wt 1).y - stackAvg (wt 1).y = 0 := by
    rw [hy1]; exact stackMat_sub_stackAvg_drfgtIter_zero_y_of_homogeneous hn W α lam f x₀ hy₀
  have h := drfgtWarmIter_sum_consensus_x_sq_le hnet hsm hε0 hε34 hlam hα0 hα_safe hα_stab hx₀ K
  simpa only [wt, σW, Lp, hy1_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] using h

/-! ### 3. Global Ergodic Convergence and Complexity -/

private lemma ergodic_step_cubic_bound {σW Lp ρ C α : ℝ} (hσ0 : 0 ≤ σW) (hσ1 : σW < 1)
    (hLp : 0 < Lp) (hρ : 0 < ρ) (hC : 0 < C) (hα0 : 0 < α)
    (hα2 : α < (ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) *
      (1 / (4 * Lp))) :
    64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ ≤ 1 := by
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have h1p : 0 < 1 + σW ^ 2 := by positivity
  set R : ℝ := ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2)
  have hR_pos : 0 < R := by positivity
  have h4αLp : 4 * Lp * α < R ^ (1 / 3 : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hα2 (show 0 < 4 * Lp by positivity)
    have hrhs : 4 * Lp * (R ^ (1 / 3 : ℝ) * (1 / (4 * Lp))) = R ^ (1 / 3 : ℝ) := by
      field_simp [hLp.ne']
    linarith
  have hcube : (4 * Lp * α) ^ 3 ≤ R := by
    have hlt := pow_lt_pow_left₀ h4αLp (by positivity) (by decide : 3 ≠ 0)
    have hRcube : (R ^ (1 / 3 : ℝ)) ^ 3 = R := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
    linarith
  have h64 : 64 * α ^ 3 * Lp ^ 3 ≤ R := by
    have hring : (4 * Lp * α) ^ 3 = 64 * α ^ 3 * Lp ^ 3 := by ring
    linarith
  have hden : 0 < ρ * (1 - σW ^ 2) ^ 4 := by positivity
  have hnum : 64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 * C ^ 2) ≤ ρ * (1 - σW ^ 2) ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_right h64 (show 0 ≤ (1 + σW ^ 2) ^ 2 * C ^ 2 by positivity)
    have hrhs : R * ((1 + σW ^ 2) ^ 2 * C ^ 2) = ρ * (1 - σW ^ 2) ^ 4 := by
      simp only [R]; field_simp [h1p.ne', hC.ne']
    linarith
  have hdiv : 64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 * C ^ 2) / (ρ * (1 - σW ^ 2) ^ 4) ≤ 1 :=
    (div_le_one hden).mpr hnum
  refine hdiv.trans_eq' ?_
  field_simp [hρ.ne', h1σ.ne']

/-- Un-divided cumulative ergodic stationarity and consensus bounds along `drfgtIter` for every
horizon `K : ℕ`, retaining the initial gradient-heterogeneity residual `‖Y₀ - Ȳ₀‖²`. -/
theorem drfgtIter_sum_ergodic_le {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) (K : ℕ) :
    let st := drfgtIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    let C := meritGradRatio Lp lam ε
    (∑ k ∈ Finset.range K, ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤
      4 / (α * ρ) * (meritFunc γ (globalObj f) (netAvg (st 0).x) -
          meritFunc γ (globalObj f) (netAvg (st K).x)) +
        32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2) ∧
    (∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
      24 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) *
          (meritFunc γ (globalObj f) (netAvg (st 0).x) -
            meritFunc γ (globalObj f) (netAvg (st K).x))) := by
  intro st σW Lp ρ C
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ0 : 0 ≤ σW := mixingSecondSingularValue_nonneg W
  have hσ1 : σW < 1 := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hγ_pos : 0 < γ := gamma_pos hsm hε34 hlam hγ
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0.le
  have hρ_half : ρ ≤ 1 / 2 := meritRho_le_half γ lam ε
  have hε1 : ε < 1 := by linarith
  have hC_gt2 : 2 < C := two_lt_meritGradRatio hLp_pos hlam hε1
  have hC_pos : 0 < C := by linarith
  rw [ergodicMaxStep_def] at hα_erg
  have hα_stab : α < (1 - σW ^ 2) ^ 2 / (1 + σW ^ 2) * (1 / (16 * Lp)) :=
    lt_of_lt_of_le hα_erg (min_le_left _ _)
  have hα2 : α < (ρ * (1 - σW ^ 2) ^ 4 / ((1 + σW ^ 2) ^ 2 * C ^ 2)) ^ (1 / 3 : ℝ) *
      (1 / (4 * Lp)) :=
    lt_of_lt_of_le hα_erg ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α < ρ / (8 * Lp) :=
    lt_of_lt_of_le hα_erg ((min_le_right _ _).trans (min_le_right _ _))
  have h8αLp : 8 * α * Lp < ρ := by
    have hmul := mul_lt_mul_of_pos_right hα3 (show 0 < 8 * Lp by positivity)
    have hrhs : ρ / (8 * Lp) * (8 * Lp) = ρ := div_mul_cancel₀ ρ (by positivity)
    linarith
  have hcubic : 64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ ≤ 1 :=
    ergodic_step_cubic_bound hσ0 hσ1 hLp_pos hρ_pos hC_pos hα0 hα2
  have hcons_sum := drfgtIter_sum_consensus_x_sq_le hnet hsm hε0 hε34 hlam hα0 hα_safe hα_stab
    hx₀ K
  dsimp only at hcons_sum
  rw [sum_Icc_pred_eq_sum_range (fun k ↦ ‖stackAvg (st k).y‖ ^ 2) K] at hcons_sum
  have hstackAvg_y : ∀ k : ℕ, ‖stackAvg (st k).y‖ ^ 2 = (n : ℝ) * ‖netAvg (st k).y‖ ^ 2 :=
    fun k ↦ frobenius_norm_sq_stackAvg (st k).y
  have hybar_bound : ∀ k : ℕ,
      ‖netAvg (st k).y‖ ^ 2 ≤
        2 * ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 +
          2 * Lp ^ 2 / (n : ℝ) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 := fun k ↦ by
    have hinv := safeStepInvariant_drfgtIter hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀ k
    have hsafe := drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀ k
    have hlip := norm_netAvg_sub_landingField_netAvg_le γ hsm hε0.le hε1 hn
      hsafe.2.2 (safetyRegion_mono (by linarith) hsafe.1) hinv.avg_y_eq
    have hlip_sq : ‖netAvg (st k).y - landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤
        Lp ^ 2 / (n : ℝ) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow, div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hsplit : ‖netAvg (st k).y‖ ^ 2 ≤
        2 * ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 +
          2 * ‖netAvg (st k).y - landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 := by
      conv_lhs =>
        rw [show netAvg (st k).y = landingField lam (globalObj f) (netAvg (st k).x) +
          (netAvg (st k).y - landingField lam (globalObj f) (netAvg (st k).x)) by abel]
      exact norm_add_sq_le_two_mul_sq_add _ _
    have hmul2 : 2 * ‖netAvg (st k).y - landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤
        2 * Lp ^ 2 / (n : ℝ) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hlip_sq zero_le_two).trans_eq (by ring)
    linarith [hsplit, hmul2]
  have hcoeff_lam : 2 * α ^ 2 * Lp ≤ α * ρ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left h8αLp.le hα0.le
    linarith [show α * (8 * α * Lp) = 8 * α ^ 2 * Lp by ring]
  have hcoeff_x : 2 * α ^ 2 * Lp ^ 3 / (n : ℝ) ≤ α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hρC : ρ ^ 2 ≤ 2 * C ^ 2 := by
      have hρsq : ρ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_half 2
      have hCsq : (2 : ℝ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ zero_le_two hC_gt2.le 2
      linarith
    have h1 : 2 * α * Lp ≤ ρ / 4 := by linarith
    have h2 : 4 * α ^ 2 * Lp ^ 3 * ρ ≤ α * C ^ 2 * Lp ^ 2 := by
      have hstep1 : 4 * α ^ 2 * Lp ^ 3 * ρ = (2 * α * Lp) * (2 * α * Lp ^ 2 * ρ) := by ring
      have hstep2 : (2 * α * Lp) * (2 * α * Lp ^ 2 * ρ) ≤ (ρ / 4) * (2 * α * Lp ^ 2 * ρ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hstep3 : (ρ / 4) * (2 * α * Lp ^ 2 * ρ) = α * Lp ^ 2 * (ρ ^ 2 / 2) := by ring
      have hstep4 : α * Lp ^ 2 * (ρ ^ 2 / 2) ≤ α * Lp ^ 2 * C ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hmul_n := mul_le_mul_of_nonneg_right h2 hn_pos.le
    linarith [show 2 * α ^ 2 * Lp ^ 3 * (2 * ρ * n) = (4 * α ^ 2 * Lp ^ 3 * ρ) * n by ring,
      show α * C ^ 2 * Lp ^ 2 * n = (α * C ^ 2 * Lp ^ 2) * n by ring]
  have hcoeff_x_sum : α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) + 2 * α ^ 2 * Lp ^ 3 / (n : ℝ) ≤
      α * C ^ 2 * Lp ^ 2 / (ρ * n) := by
    have hhalf : α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) + α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) =
        α * C ^ 2 * Lp ^ 2 / (ρ * n) := by field_simp [hρ_pos.ne', hn_pos.ne']; ring
    linarith
  have hstep_merit : ∀ k : ℕ,
      (α * ρ / 4) * ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤
        (meritFunc γ (globalObj f) (netAvg (st k).x) -
            meritFunc γ (globalObj f) (netAvg (st (k + 1)).x)) +
          α * C ^ 2 * Lp ^ 2 / (ρ * n) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 -
          α ^ 2 * Lp / 2 * ‖netAvg (st k).y‖ ^ 2 := fun k ↦ by
    have hdesc := drfgtIter_meritFunc_descent_le hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hx₀ k
    have hyk := mul_le_mul_of_nonneg_left (hybar_bound k) (show 0 ≤ α ^ 2 * Lp by positivity)
    have hlam_term : -(α * ρ / 2 - 2 * α ^ 2 * Lp) *
        ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤
        -(α * ρ / 4) * ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hx_term : (α * C ^ 2 * Lp ^ 2 / (2 * ρ * n) + 2 * α ^ 2 * Lp ^ 3 / (n : ℝ)) *
        ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
        α * C ^ 2 * Lp ^ 2 / (ρ * n) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_x_sum (sq_nonneg _)
    have hhy : α ^ 2 * Lp * (2 * Lp ^ 2 / (n : ℝ) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) =
        2 * α ^ 2 * Lp ^ 3 / (n : ℝ) * ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 := by ring
    linarith [hdesc, hyk, hhy, hlam_term, hx_term]
  have hx_range_le : ∑ k ∈ Finset.range K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 :=
    sum_range_le_sum_Icc_of_zero
      (by rw [stackMat_sub_stackAvg_drfgtIter_zero_x hn W α lam f x₀, norm_zero,
        zero_pow two_ne_zero])
      (fun _ ↦ sq_nonneg _) K
  set SLam : ℝ := ∑ k ∈ Finset.range K, ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2
  set SX : ℝ := ∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2
  set SY : ℝ := ∑ k ∈ Finset.range K, ‖netAvg (st k).y‖ ^ 2
  set Y0 : ℝ := ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2
  set ΔL : ℝ := meritFunc γ (globalObj f) (netAvg (st 0).x) -
    meritFunc γ (globalObj f) (netAvg (st K).x)
  have hcons_SY : SX ≤ 8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 +
      (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) * ((n : ℝ) * SY) := by
    have heq : ∑ k ∈ Finset.range K, ‖stackAvg (st k).y‖ ^ 2 = (n : ℝ) * SY := by
      simp_rw [hstackAvg_y, ← Finset.mul_sum]; rfl
    rwa [heq] at hcons_sum
  have hpart1 : SLam ≤ 4 / (α * ρ) * ΔL +
      32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 := by
    have hsum_step : (α * ρ / 4) * SLam ≤ ΔL + α * C ^ 2 * Lp ^ 2 / (ρ * n) * SX -
        α ^ 2 * Lp / 2 * SY := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_merit k
      have htel : ∑ k ∈ Finset.range K,
          (meritFunc γ (globalObj f) (netAvg (st k).x) -
            meritFunc γ (globalObj f) (netAvg (st (k + 1)).x)) = ΔL := by
        simpa [ΔL] using Finset.sum_range_sub' (fun k ↦ meritFunc γ (globalObj f) (netAvg (st k).x))
          K
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel] at h1
      have h2 := mul_le_mul_of_nonneg_left hx_range_le
        (show 0 ≤ α * C ^ 2 * Lp ^ 2 / (ρ * n) by positivity)
      linarith
    have hmul_cons := mul_le_mul_of_nonneg_left hcons_SY
      (show 0 ≤ α * C ^ 2 * Lp ^ 2 / (ρ * n) by positivity)
    have hcoeff_SY : α * C ^ 2 * Lp ^ 2 / (ρ * n) *
        ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) * (n : ℝ)) ≤
        α ^ 2 * Lp / 2 := by
      have hfact : α * C ^ 2 * Lp ^ 2 / (ρ * n) *
          ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) * (n : ℝ)) =
          (α ^ 2 * Lp / 2) *
            (64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ) := by
        field_simp [hρ_pos.ne', hn_pos.ne', h1σ.ne']; ring
      rw [hfact]
      exact (mul_le_mul_of_nonneg_left hcubic (by positivity)).trans_eq (mul_one _)
    have hSY_nonneg : 0 ≤ SY := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdrop : (α * ρ / 4) * SLam ≤ ΔL +
        α * C ^ 2 * Lp ^ 2 / (ρ * n) * (8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0) := by
      have hSY_le := mul_le_mul_of_nonneg_right hcoeff_SY hSY_nonneg
      linarith
    have hdiv := (le_div_iff₀' (show 0 < α * ρ / 4 by positivity)).mpr hdrop
    refine hdiv.trans_eq ?_
    field_simp [hα0.ne', hρ_pos.ne', hn_pos.ne', h1σ.ne']; ring
  have hpart2 : SX ≤ 24 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 +
      (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) * ΔL := by
    have hSY_le : (n : ℝ) * SY ≤ 2 * (n : ℝ) * SLam + 2 * Lp ^ 2 * SX := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hybar_bound k
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rw [mul_add, ← mul_assoc, ← mul_assoc] at h2
      have hcancel : (n : ℝ) * (2 * Lp ^ 2 / (n : ℝ)) = 2 * Lp ^ 2 := by
        field_simp [hn_pos.ne']
      rw [hcancel] at h2
      have h3 : 2 * Lp ^ 2 * ∑ k ∈ Finset.range K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤
          2 * Lp ^ 2 * SX := mul_le_mul_of_nonneg_left hx_range_le (by positivity)
      change (n : ℝ) * SY ≤ (n : ℝ) * 2 * SLam + 2 * Lp ^ 2 *
        ∑ k ∈ Finset.range K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 at h2
      linarith
    have hSX_self : SX ≤ 8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (64 * (n : ℝ) * α ^ 4 * Lp ^ 2) * SLam +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (64 * α ^ 4 * Lp ^ 4) * SX := by
      have hmul := mul_le_mul_of_nonneg_left hSY_le
        (show 0 ≤ (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (32 * α ^ 4 * Lp ^ 2) by positivity)
      linarith
    have hβ_le : (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (64 * α ^ 4 * Lp ^ 4) ≤ 1 / 2 := by
      have hfact : (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (64 * α ^ 4 * Lp ^ 4) =
          (64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ) *
            (α * Lp * ρ / C ^ 2) := by
        field_simp [h1σ.ne', hρ_pos.ne', hC_pos.ne']
      have hsmall : α * Lp * ρ / C ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hC_pos)]
        have hαLp : α * Lp ≤ ρ / 8 := by linarith
        have h1 : α * Lp * ρ ≤ ρ ^ 2 / 8 := by
          have := mul_le_mul_of_nonneg_right hαLp hρ_pos.le
          linarith
        have h2 : ρ ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ hρ_pos.le hρ_half 2
          linarith
        have h3 : 4 ≤ C ^ 2 := by
          have := pow_le_pow_left₀ zero_le_two hC_gt2.le 2
          linarith
        linarith
      rw [hfact]
      exact (mul_le_mul hcubic hsmall (by positivity) zero_le_one).trans_eq (one_mul _)
    have hSX_nonneg : 0 ≤ SX := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSX_half : SX ≤ 16 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (128 * (n : ℝ) * α ^ 4 * Lp ^ 2) * SLam := by
      have hsub := mul_le_mul_of_nonneg_right hβ_le hSX_nonneg
      linarith
    have hsubst := mul_le_mul_of_nonneg_left hpart1
      (show 0 ≤ (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (128 * (n : ℝ) * α ^ 4 * Lp ^ 2) by
        positivity)
    have hΔL_eq : (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (128 * (n : ℝ) * α ^ 4 * Lp ^ 2) *
        (4 / (α * ρ) * ΔL) =
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) * ΔL := by
      field_simp [h1σ.ne', hα0.ne', hρ_pos.ne']; ring
    have hY0_coeff : (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (128 * (n : ℝ) * α ^ 4 * Lp ^ 2) *
        (32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3)) ≤
        8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) := by
      have hfact : (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (128 * (n : ℝ) * α ^ 4 * Lp ^ 2) *
          (32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3)) =
          (64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ) *
            (64 * α * Lp / ρ) * (α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3)) := by
        field_simp [h1σ.ne', hρ_pos.ne', hn_pos.ne']; ring
      have h64_le : 64 * α * Lp / ρ ≤ 8 := by rw [div_le_iff₀ hρ_pos]; linarith
      rw [hfact]
      calc (64 * α ^ 3 * Lp ^ 3 * ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4) * C ^ 2 / ρ) *
              (64 * α * Lp / ρ) * (α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3))
          ≤ (1 * 8) * (α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcubic h64_le (by positivity) zero_le_one)
              (by positivity)
        _ = 8 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) := by ring
    have hY0_mul := mul_le_mul_of_nonneg_right hY0_coeff (show 0 ≤ Y0 by positivity)
    linarith
  exact ⟨hpart1, hpart2⟩

/-- Global ergodic stationarity and consensus convergence of `drfgtIter` for every positive
horizon `0 < K`, retaining the explicit initial gradient-heterogeneity residual `‖Y₀ - Ȳ₀‖²`. -/
theorem drfgtIter_ergodic_convergence {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    {K : ℕ} (hK : 0 < K) :
    let st := drfgtIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    let C := meritGradRatio Lp lam ε
    ((∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (st (k - 1)).x)‖ ^ 2) /
        (K : ℝ) ≤
      (4 / (α * ρ) * (meritFunc γ (globalObj f) (netAvg (st 0).x) -
          meritFunc γ (globalObj f) (netAvg (st K).x)) +
        32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2) / (K : ℝ)) ∧
    ((∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) / (K : ℝ) ≤
      (24 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) *
          (meritFunc γ (globalObj f) (netAvg (st 0).x) -
            meritFunc γ (globalObj f) (netAvg (st K).x))) / (K : ℝ)) := by
  intro st σW Lp ρ C
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨h1, h2⟩ :=
    drfgtIter_sum_ergodic_le hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hα_erg hx₀ K
  rw [← sum_Icc_pred_eq_sum_range
    (fun k ↦ ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2) K] at h1
  exact ⟨div_le_div_of_nonneg_right h1 hK_pos.le, div_le_div_of_nonneg_right h2 hK_pos.le⟩

/-- Global ergodic stationarity and consensus convergence of `drfgtIter` under homogeneous initial
landing fields `∀ i j, landingField lam (f i) x₀ = landingField lam (f j) x₀`. -/
theorem drfgtIter_ergodic_convergence_of_homogeneous {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    (hy₀ : ∀ i j : Fin n, landingField lam (f i) x₀ = landingField lam (f j) x₀)
    {K : ℕ} (hK : 0 < K) :
    let st := drfgtIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    ((∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (st (k - 1)).x)‖ ^ 2) /
        (K : ℝ) ≤
      (4 / (α * ρ) * (meritFunc γ (globalObj f) (netAvg (st 0).x) -
          meritFunc γ (globalObj f) (netAvg (st K).x))) / (K : ℝ)) ∧
    ((∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) / (K : ℝ) ≤
      ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) *
          (meritFunc γ (globalObj f) (netAvg (st 0).x) -
            meritFunc γ (globalObj f) (netAvg (st K).x))) / (K : ℝ)) := by
  intro st σW Lp ρ
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hy0_zero : stackMat (st 0).y - stackAvg (st 0).y = 0 :=
    stackMat_sub_stackAvg_drfgtIter_zero_y_of_homogeneous hn W α lam f x₀ hy₀
  have h :=
    drfgtIter_ergodic_convergence hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hα_erg hx₀ hK
  simpa only [st, σW, Lp, ρ, hy0_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    zero_add] using h

/-- Shifted global ergodic stationarity and consensus convergence for the warm-started register
trajectory `drfgtWarmIter` (index-shifted by `k ↦ k + 1`). -/
theorem drfgtWarmIter_ergodic_convergence {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    {K : ℕ} (hK : 0 < K) :
    let wt := drfgtWarmIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    let C := meritGradRatio Lp lam ε
    ((∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (wt k).x)‖ ^ 2) / (K : ℝ) ≤
      (4 / (α * ρ) * (meritFunc γ (globalObj f) (netAvg (wt 1).x) -
          meritFunc γ (globalObj f) (netAvg (wt (K + 1)).x)) +
        32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (wt 1).y - stackAvg (wt 1).y‖ ^ 2) / (K : ℝ)) ∧
    ((∑ k ∈ Finset.Icc 1 K, ‖stackMat (wt (k + 1)).x - stackAvg (wt (k + 1)).x‖ ^ 2) / (K : ℝ) ≤
      (24 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) *
          ‖stackMat (wt 1).y - stackAvg (wt 1).y‖ ^ 2 +
        (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) *
          (meritFunc γ (globalObj f) (netAvg (wt 1).x) -
            meritFunc γ (globalObj f) (netAvg (wt (K + 1)).x))) / (K : ℝ)) := by
  intro wt σW Lp ρ C
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hx_eq : ∀ k : ℕ, (wt (k + 1)).x = (drfgtIter W α lam f x₀ k).x := fun k ↦ by
    rw [← DRFGTWarmState.toState_x, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have hy_eq : ∀ k : ℕ, (wt (k + 1)).y = (drfgtIter W α lam f x₀ k).y := fun k ↦ by
    rw [← DRFGTWarmState.toState_y, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have h :=
    drfgtIter_ergodic_convergence hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hα_erg hx₀ hK
  have hsum_x : ∑ k ∈ Finset.Icc 1 K,
      ‖landingField lam (globalObj f) (netAvg (drfgtIter W α lam f x₀ (k - 1)).x)‖ ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (wt k).x)‖ ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [← hx_eq (k - 1), Nat.sub_add_cancel hk1]
  simpa only [hx_eq, hy_eq 0, hsum_x] using h

/-- Shifted homogeneous global ergodic convergence for `drfgtWarmIter`. -/
theorem drfgtWarmIter_ergodic_convergence_of_homogeneous {n d r : ℕ}
    {G_net : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2))
    (hy₀ : ∀ i j : Fin n, landingField lam (f i) x₀ = landingField lam (f j) x₀)
    {K : ℕ} (hK : 0 < K) :
    let wt := drfgtWarmIter W α lam f x₀
    let σW := mixingSecondSingularValue W
    let Lp := combinedLip L γ lam ε f
    let ρ := meritRho γ lam ε
    ((∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (wt k).x)‖ ^ 2) / (K : ℝ) ≤
      (4 / (α * ρ) * (meritFunc γ (globalObj f) (netAvg (wt 1).x) -
          meritFunc γ (globalObj f) (netAvg (wt (K + 1)).x))) / (K : ℝ)) ∧
    ((∑ k ∈ Finset.Icc 1 K, ‖stackMat (wt (k + 1)).x - stackAvg (wt (k + 1)).x‖ ^ 2) / (K : ℝ) ≤
      ((1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) *
          (meritFunc γ (globalObj f) (netAvg (wt 1).x) -
            meritFunc γ (globalObj f) (netAvg (wt (K + 1)).x))) / (K : ℝ)) := by
  intro wt σW Lp ρ
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hW : W ∈ doublyStochastic ℝ (Fin n) :=
    ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.1
  have hy1 : (wt 1).y = (drfgtIter W α lam f x₀ 0).y := by
    rw [← DRFGTWarmState.toState_y, drfgtWarmIter_succ_toState_eq_drfgtIter hW]
  have hy1_zero : stackMat (wt 1).y - stackAvg (wt 1).y = 0 := by
    rw [hy1]; exact stackMat_sub_stackAvg_drfgtIter_zero_y_of_homogeneous hn W α lam f x₀ hy₀
  have h :=
    drfgtWarmIter_ergodic_convergence hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hα_erg hx₀ hK
  simpa only [wt, σW, Lp, ρ, hy1_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
    zero_add] using h

/-- `O(1 / tol)` ergodic stationarity and consensus iteration complexity for `drfgtIter`: using
compactness of `safetyRegion d r ε` to bound `meritFunc γ (globalObj f)` uniformly from below,
there exists a horizon constant `M ≥ 0` independent of `tol` such that for every `tol > 0` and
every `K ≥ M / tol` (`0 < K`), both ergodic averages are at most `tol` and some iterate `k < K`
simultaneously satisfies `‖Λ(x̄_k)‖² ≤ tol` and `‖X_{k+1} - X̄_{k+1}‖² ≤ tol`. -/
theorem drfgtIter_ergodic_complexity {n d r : ℕ} {G_net : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} {γ L G lam ε α : ℝ}
    {f : Fin n → Matrix (Fin d) (Fin r) ℝ → ℝ}
    (hnet : IsConnectedMixingNetwork G_net W) (hsm : HasSmoothLocalObjectives L G ε f)
    (hhess : HasLocallyLipschitzHessian (globalObj f))
    (hε0 : 0 < ε) (hε34 : ε < 3 / 4) (hlam : 0 < lam)
    (hγ : gammaLowerBound L lam ε (globalObj f) ≤ γ) (hα0 : 0 < α)
    (hα_safe : α ≤ safeStepSize n (mixingSecondSingularValue W) G lam ε (combinedLip L γ lam ε f))
    (hα_erg : α < ergodicMaxStep (mixingSecondSingularValue W) (combinedLip L γ lam ε f)
      (meritRho γ lam ε) (meritGradRatio (combinedLip L γ lam ε f) lam ε))
    {x₀ : Matrix (Fin d) (Fin r) ℝ} (hx₀ : x₀ ∈ safetyRegion d r (ε / 2)) :
    let st := drfgtIter W α lam f x₀
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {tol : ℝ}, 0 < tol → ∀ {K : ℕ}, 0 < K → M / tol ≤ (K : ℝ) →
      (∑ k ∈ Finset.Icc 1 K, ‖landingField lam (globalObj f) (netAvg (st (k - 1)).x)‖ ^ 2) /
          (K : ℝ) ≤ tol ∧
      (∑ k ∈ Finset.Icc 1 K, ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) / (K : ℝ) ≤ tol ∧
      ∃ k < K,
        ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤ tol ∧
        ‖stackMat (st (k + 1)).x - stackAvg (st (k + 1)).x‖ ^ 2 ≤ tol := by
  intro st
  set σW := mixingSecondSingularValue W
  set Lp := combinedLip L γ lam ε f
  set ρ := meritRho γ lam ε
  set C := meritGradRatio Lp lam ε
  have hn : 0 < n := hn_pos_of_isConnectedMixingNetwork hnet
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ0 : 0 ≤ σW := mixingSecondSingularValue_nonneg W
  have hσ1 : σW < 1 := ((isConnectedMixingNetwork_def G_net W).mp hnet).2.2.2.2
  have h1σ : 0 < 1 - σW ^ 2 := by nlinarith
  have hLp_pos : 0 < Lp := combinedLip_pos γ lam hsm
  have hγ_pos : 0 < γ := gamma_pos hsm hε34 hlam hγ
  have hρ_pos : 0 < ρ := meritRho_pos hγ_pos hlam hε0.le
  have hC_pos : 0 < C := by linarith [two_lt_meritGradRatio hLp_pos hlam (by linarith : ε < 1)]
  have hcont : ContinuousOn (meritFunc γ (globalObj f)) (safetyRegion d r ε) := by
    have hdiff := ((isSmoothOnWith_def _ _ _).mp
      (meritFunc_isSmoothOnWith_combinedLip lam hsm hhess hε0.le (by linarith) hγ_pos.le)).2.1
    exact fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt
  have hne : (safetyRegion d r ε).Nonempty := ⟨x₀, safetyRegion_mono (by linarith) hx₀⟩
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ :=
    (isCompact_safetyRegion d r ε).exists_isMinOn hne hcont
  have hx0_mem : netAvg (st 0).x ∈ safetyRegion d r ε :=
    safetyRegion_mono (by linarith)
      (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀ 0).1
  set ΔL : ℝ := meritFunc γ (globalObj f) (netAvg (st 0).x) - meritFunc γ (globalObj f) xMin
  have hΔL_nn : 0 ≤ ΔL := sub_nonneg.mpr (hxMin_le hx0_mem)
  set Y0 : ℝ := ‖stackMat (st 0).y - stackAvg (st 0).y‖ ^ 2
  set B₁ : ℝ := 4 / (α * ρ) * ΔL +
    32 * α ^ 2 * C ^ 2 * Lp ^ 2 / (ρ ^ 2 * n) * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0
  set B₂ : ℝ := 24 * α ^ 2 * ((1 + σW ^ 2) / (1 - σW ^ 2) ^ 3) * Y0 +
    (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) * ΔL
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hB₂_nn : 0 ≤ B₂ := by positivity
  refine ⟨B₁ + B₂, add_nonneg hB₁_nn hB₂_nn, ?_⟩
  intro tol htol K hK hK_ge
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hMK_le : (B₁ + B₂) / (K : ℝ) ≤ tol := by
    rw [div_le_iff₀ hK_pos]
    have hmul := (div_le_iff₀ htol).mp hK_ge
    linarith
  have hxK_mem : netAvg (st K).x ∈ safetyRegion d r ε :=
    safetyRegion_mono (by linarith)
      (drfgtIter_safe_all hnet hsm hε0 hε34 hlam hα0 hα_safe hx₀ K).1
  have hdiff_le : meritFunc γ (globalObj f) (netAvg (st 0).x) -
      meritFunc γ (globalObj f) (netAvg (st K).x) ≤ ΔL :=
    sub_le_sub_left (hxMin_le hxK_mem) _
  obtain ⟨hsum1, hsum2⟩ :=
    drfgtIter_sum_ergodic_le hnet hsm hhess hε0 hε34 hlam hγ hα0 hα_safe hα_erg hx₀ K
  have hsum1_B₁ : ∑ k ∈ Finset.range K,
      ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤ B₁ := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le (show 0 ≤ 4 / (α * ρ) by positivity)
    linarith
  have hsum2_B₂ : ∑ k ∈ Finset.Icc 1 K,
      ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2 ≤ B₂ := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_le
      (show 0 ≤ (1 + σW ^ 2) ^ 2 / (1 - σW ^ 2) ^ 4 * (512 * n * α ^ 3 * Lp ^ 2 / ρ) by
        positivity)
    linarith
  have havg1 : (∑ k ∈ Finset.Icc 1 K,
      ‖landingField lam (globalObj f) (netAvg (st (k - 1)).x)‖ ^ 2) / (K : ℝ) ≤ tol := by
    rw [sum_Icc_pred_eq_sum_range (fun k ↦ ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2)]
    exact (div_le_div_of_nonneg_right (hsum1_B₁.trans (le_add_of_nonneg_right hB₂_nn))
      hK_pos.le).trans hMK_le
  have havg2 : (∑ k ∈ Finset.Icc 1 K,
      ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2) / (K : ℝ) ≤ tol :=
    (div_le_div_of_nonneg_right (hsum2_B₂.trans (le_add_of_nonneg_left hB₁_nn))
      hK_pos.le).trans hMK_le
  refine ⟨havg1, havg2, ?_⟩
  have hsum_both : ∑ k ∈ Finset.range K,
      (‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 +
        ‖stackMat (st (k + 1)).x - stackAvg (st (k + 1)).x‖ ^ 2) ≤ (K : ℝ) * tol := by
    rw [Finset.sum_add_distrib,
      sum_range_succ_eq_sum_Icc (fun k ↦ ‖stackMat (st k).x - stackAvg (st k).x‖ ^ 2)]
    have hmul := (div_le_iff₀ hK_pos).mp hMK_le
    linarith
  by_contra hno
  push Not at hno
  have hgt : ∑ k ∈ Finset.range K, tol <
      ∑ k ∈ Finset.range K,
        (‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 +
          ‖stackMat (st (k + 1)).x - stackAvg (st (k + 1)).x‖ ^ 2) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne') fun k hk ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    by_cases h1 : ‖landingField lam (globalObj f) (netAvg (st k).x)‖ ^ 2 ≤ tol
    · linarith [hno k hk_lt h1, sq_nonneg ‖landingField lam (globalObj f) (netAvg (st k).x)‖]
    · push Not at h1
      linarith [sq_nonneg ‖stackMat (st (k + 1)).x - stackAvg (st (k + 1)).x‖]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  linarith

end Papers.arxiv_2405_11590

end

end
