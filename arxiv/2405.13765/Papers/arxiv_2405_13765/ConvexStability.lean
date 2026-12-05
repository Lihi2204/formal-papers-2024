module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v1), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_13765.Preliminaries

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Smooth Convex Stability for High-Order Tuner Dynamics

Formalization of the Lyapunov stability and suboptimality convergence theorems for discrete-time
High-Order Tuner (HT) dynamics on smooth time-varying convex objective functions from Gibson,
Acharya, Parashar, Gaudio, and Annaswamy (*On the stability of gradient descent with second order
dynamics for time-varying cost functions*, `arXiv:2405.13765v1`, Sections 2.1–2.2).

## Main declarations

- **Proposition 1 (direct Lyapunov stability and convergence)**:
  `Papers.arxiv_2405_13765.prop1_lyap_step_le_at`,
  `Papers.arxiv_2405_13765.prop1_lyap_succ_le_at`,
  `Papers.arxiv_2405_13765.prop1_lyap_antitone`,
  `Papers.arxiv_2405_13765.prop1_signals_bounded`,
  `Papers.arxiv_2405_13765.prop1_tendsto`,
  `Papers.arxiv_2405_13765.prop1`.
- **Repaired Theorem 1 (general weighted Lyapunov stability and convergence)**:
  `Papers.arxiv_2405_13765.thm2QuadCondCleared`,
  `Papers.arxiv_2405_13765.thm2QuadCondCleared_def`,
  `Papers.arxiv_2405_13765.thm2QuadCondCleared_iff`,
  `Papers.arxiv_2405_13765.thm2QuadCondCleared.c5_neg`,
  `Papers.arxiv_2405_13765.thm2QuadCondCleared.ineq`,
  `Papers.arxiv_2405_13765.thm2QuadCond.to_cleared`,
  `Papers.arxiv_2405_13765.thm2QuadCondCleared.to_thm2QuadCond`,
  `Papers.arxiv_2405_13765.thm2C5_neg_imp_gamma_pos`,
  `Papers.arxiv_2405_13765.thm2_lyap_step_le_at`,
  `Papers.arxiv_2405_13765.thm2_lyap_succ_le_at`,
  `Papers.arxiv_2405_13765.thm2_bounded_cleared`,
  `Papers.arxiv_2405_13765.thm2_bounded`,
  `Papers.arxiv_2405_13765.thm2_convergent_cleared`,
  `Papers.arxiv_2405_13765.thm2_convergent`,
  `Papers.arxiv_2405_13765.thm2`.
- **Corollary 1.1 (explicit time-varying hyperparameter family)**:
  `Papers.arxiv_2405_13765.cor1_quadCondCleared_bounded`,
  `Papers.arxiv_2405_13765.cor1_bounded`,
  `Papers.arxiv_2405_13765.cor1_quadCondCleared_convergent`,
  `Papers.arxiv_2405_13765.cor1_quadCond_convergent`,
  `Papers.arxiv_2405_13765.cor1_convergent`.

## Source correspondence

From `main.tex` (`arXiv:2405.13765v1`):

- Section 2.1, `\label{prop:1}`, `\eqref{eq:thm1:conditions}`–`\eqref{eq:thm1:5}`,
  `\eqref{eq:lyap_diff_bound_1}`:
  `Papers.arxiv_2405_13765.prop1_lyap_step_le_at`,
  `Papers.arxiv_2405_13765.prop1_lyap_succ_le_at`,
  `Papers.arxiv_2405_13765.prop1_lyap_antitone`,
  `Papers.arxiv_2405_13765.prop1_signals_bounded`,
  `Papers.arxiv_2405_13765.prop1_tendsto`,
  `Papers.arxiv_2405_13765.prop1`.
- Section 2.2, `\label{thm:2}` (compiled Theorem 1),
  `\eqref{eq:thm2:conditions}`–`\eqref{eq:thm2:lyap}`:
  `Papers.arxiv_2405_13765.thm2QuadCondCleared`,
  `Papers.arxiv_2405_13765.thm2C5_neg_imp_gamma_pos`,
  `Papers.arxiv_2405_13765.thm2_lyap_step_le_at`,
  `Papers.arxiv_2405_13765.thm2_lyap_succ_le_at`,
  `Papers.arxiv_2405_13765.thm2_bounded_cleared`,
  `Papers.arxiv_2405_13765.thm2_bounded`,
  `Papers.arxiv_2405_13765.thm2_convergent_cleared`,
  `Papers.arxiv_2405_13765.thm2_convergent`,
  `Papers.arxiv_2405_13765.thm2`.
- Section 2.2, `\label{cor:1}` (compiled Corollary 1.1), `\eqref{eq:cor1:hyper}`:
  `Papers.arxiv_2405_13765.cor1_quadCondCleared_bounded`,
  `Papers.arxiv_2405_13765.cor1_bounded`,
  `Papers.arxiv_2405_13765.cor1_quadCondCleared_convergent`,
  `Papers.arxiv_2405_13765.cor1_quadCond_convergent`,
  `Papers.arxiv_2405_13765.cor1_convergent`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2405_13765

section Helpers

private lemma bddAbove_range_of_le {φ : ℕ → ℝ} (C : ℝ) (hC : ∀ t : ℕ, φ t ≤ C) :
    BddAbove (Set.range φ) := by
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hC t

private lemma sum_range_sub_succ (W : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, (W t - W (t + 1)) = W 0 - W n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma tendsto_sub_min_zero_of_lyap_step {E : Type*} {f : ℕ → E → ℝ} {x : ℕ → E}
    {xStar : E} (hmin : HasCommonMinimizer f xStar) {W : ℕ → ℝ} (hW : ∀ t : ℕ, 0 ≤ W t)
    {c : ℝ} (hc : 0 < c) (hstep : ∀ t : ℕ, W (t + 1) - W t ≤ c * (f t xStar - f t (x t))) :
    Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  have hnonneg : ∀ t : ℕ, 0 ≤ f t (x t) - f t xStar :=
    fun t ↦ sub_nonneg.2 (hmin.isMinOn t (Set.mem_univ (x t)))
  have hterm : ∀ t : ℕ, f t (x t) - f t xStar ≤ (1 / c) * (W t - W (t + 1)) := by
    intro t
    have hs := hstep t
    have hmul : c * (f t (x t) - f t xStar) ≤ W t - W (t + 1) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (one_div_nonneg.2 hc.le)
    have hc0 : c ≠ 0 := hc.ne'
    simpa [hc0] using hdiv
  have hsum : ∀ n : ℕ, ∑ t ∈ Finset.range n, (f t (x t) - f t xStar) ≤ (1 / c) * W 0 := by
    intro n
    have h1 : ∑ t ∈ Finset.range n, (f t (x t) - f t xStar) ≤
        ∑ t ∈ Finset.range n, (1 / c) * (W t - W (t + 1)) :=
      Finset.sum_le_sum fun t _ ↦ hterm t
    have h2 : ∑ t ∈ Finset.range n, (1 / c) * (W t - W (t + 1)) =
        (1 / c) * (W 0 - W n) := by
      rw [← Finset.mul_sum, sum_range_sub_succ]
    have h3 : (1 / c) * (W 0 - W n) ≤ (1 / c) * W 0 :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (hW n)) (one_div_nonneg.2 hc.le)
    exact h1.trans (h2.trans_le h3)
  exact (summable_of_sum_range_le hnonneg hsum).tendsto_atTop_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma signals_bounded_of_norm_bounds {f : ℕ → E → ℝ} {g : ℕ → E → E} {L : ℕ → ℝ}
    {x y z : ℕ → E} {xStar : E} (hf : IsSmoothConvexBounded f g L)
    (hmin : HasCommonMinimizer f xStar)
    (hz : BddAbove (Set.range fun t ↦ ‖z t - xStar‖))
    (hyz : BddAbove (Set.range fun t ↦ ‖y t - z t‖))
    (hxz : BddAbove (Set.range fun t ↦ ‖x t - z t‖)) :
    BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) := by
  have ⟨Mz, hMz⟩ := hz
  have ⟨Myz, hMyz⟩ := hyz
  have ⟨Mxz, hMxz⟩ := hxz
  obtain ⟨LMax, hLMax⟩ := hf.exists_upperBound
  have hz_le : ∀ t : ℕ, ‖z t - xStar‖ ≤ Mz := fun t ↦ hMz (Set.mem_range_self t)
  have hyz_le : ∀ t : ℕ, ‖y t - z t‖ ≤ Myz := fun t ↦ hMyz (Set.mem_range_self t)
  have hxz_le : ∀ t : ℕ, ‖x t - z t‖ ≤ Mxz := fun t ↦ hMxz (Set.mem_range_self t)
  have hLMax_nonneg : 0 ≤ LMax := (hf.hasLipschitzGrad 0).nonneg.trans (hLMax 0)
  have hz_norm : BddAbove (Set.range fun t ↦ ‖z t‖) :=
    bddAbove_range_of_le (Mz + ‖xStar‖) fun t ↦ by
      have htri : ‖z t‖ ≤ ‖z t - xStar‖ + ‖xStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (z t - xStar) xStar
      linarith [hz_le t]
  have hy_norm : BddAbove (Set.range fun t ↦ ‖y t‖) := by
    obtain ⟨MzN, hMzN⟩ := hz_norm
    refine bddAbove_range_of_le (Myz + MzN) fun t ↦ ?_
    have htri : ‖y t‖ ≤ ‖y t - z t‖ + ‖z t‖ := by
      simpa [sub_add_cancel] using norm_add_le (y t - z t) (z t)
    linarith [hyz_le t, hMzN (Set.mem_range_self t)]
  have hx_sub : BddAbove (Set.range fun t ↦ ‖x t - xStar‖) :=
    bddAbove_range_of_le (Mxz + Mz) fun t ↦ by
      have htri : ‖x t - xStar‖ ≤ ‖x t - z t‖ + ‖z t - xStar‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x t - z t) (z t - xStar)
      linarith [hxz_le t, hz_le t]
  have ⟨MxSub, hMxSub⟩ := hx_sub
  have hxSub_le : ∀ t : ℕ, ‖x t - xStar‖ ≤ MxSub := fun t ↦ hMxSub (Set.mem_range_self t)
  have hxSub_nonneg : 0 ≤ MxSub := (norm_nonneg _).trans (hxSub_le 0)
  have hx_norm : BddAbove (Set.range fun t ↦ ‖x t‖) :=
    bddAbove_range_of_le (MxSub + ‖xStar‖) fun t ↦ by
      have htri : ‖x t‖ ≤ ‖x t - xStar‖ + ‖xStar‖ := by
        simpa [sub_add_cancel] using norm_add_le (x t - xStar) xStar
      linarith [hxSub_le t]
  have hg_norm : BddAbove (Set.range fun t ↦ ‖g t (x t)‖) :=
    bddAbove_range_of_le (LMax * MxSub) fun t ↦ by
      have hlip := (hf.hasLipschitzGrad t).lipschitz (x t) xStar
      rw [hmin.grad_eq_zero (hf.hasLipschitzGrad t), sub_zero] at hlip
      have h1 : L t * ‖x t - xStar‖ ≤ LMax * ‖x t - xStar‖ :=
        mul_le_mul_of_nonneg_right (hLMax t) (norm_nonneg _)
      have h2 : LMax * ‖x t - xStar‖ ≤ LMax * MxSub :=
        mul_le_mul_of_nonneg_left (hxSub_le t) hLMax_nonneg
      exact hlip.trans (h1.trans h2)
  have hf_sub : BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) :=
    bddAbove_range_of_le (LMax / 2 * MxSub ^ 2) fun t ↦ by
      have hdist := (smoothConvex_dist_min (hf.convexOn t) (hf.hasLipschitzGrad t)
        (hmin.isMinOn t) (x t)).2
      have h1 : L t / 2 * ‖x t - xStar‖ ^ 2 ≤ LMax / 2 * ‖x t - xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hLMax t) zero_le_two)
          (sq_nonneg _)
      have hsq : ‖x t - xStar‖ ^ 2 ≤ MxSub ^ 2 := by
        have hn := hxSub_le t
        have hnn := norm_nonneg (x t - xStar)
        nlinarith
      have h2 : LMax / 2 * ‖x t - xStar‖ ^ 2 ≤ LMax / 2 * MxSub ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg hLMax_nonneg zero_le_two)
      exact hdist.trans (h1.trans h2)
  refine ⟨hz, hz_norm, hyz, hy_norm, hxz, hx_sub, hx_norm, hg_norm, hf_sub, fun hfStar ↦ ?_⟩
  obtain ⟨Msub, hMsub⟩ := hf_sub
  obtain ⟨Mstar, hMstar⟩ := hfStar
  refine bddAbove_range_of_le (Msub + Mstar) fun t ↦ ?_
  have hnn : 0 ≤ f t (x t) - f t xStar := sub_nonneg.2 (hmin.isMinOn t (Set.mem_univ (x t)))
  have habs : |f t (x t)| ≤ |f t (x t) - f t xStar| + |f t xStar| := by
    simpa [sub_add_cancel] using abs_add_le (f t (x t) - f t xStar) (f t xStar)
  rw [abs_of_nonneg hnn] at habs
  linarith [hMsub (Set.mem_range_self t), hMstar (Set.mem_range_self t)]

end Helpers

/-! ### Proposition 1: Direct Lyapunov stability and convergence -/

section Proposition1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step Lyapunov decrease bound for Proposition 1 (`\label{prop:1}`): when
`γ_t = μ_t / 2`, `μ_t ∈ [0, 1]`, `β_t ∈ [0, 1]`, and `L_t ≤ normP_t` (`0 < normP_t`),
`V_{t+1} - V_t ≤ (μ_t / normP_t) * (f_t(x*) - f_t(x_t))`. -/
theorem prop1_lyap_step_le_at {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hβ : β t ∈ Set.Icc (0 : ℝ) 1) (hμ : μ t ∈ Set.Icc (0 : ℝ) 1) (hγ : γ t = μ t / 2)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapV xStar y z (t + 1) - lyapV xStar y z t ≤ (μ t / normP t) * (f t xStar - f t (x t)) := by
  let ξ : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → ℝ := fun _ ↦ 0
  have hγ0 : 0 ≤ γ t := by linarith [hμ.1]
  have hW := lyapW_succ_sub_lyapW_le (ξ := ξ) (lam := lam) hf hsmooth hmin hLN hN hγ0 le_rfl
    hx hy hz
  rw [lyapW_one_eq_lyapV, lyapW_one_eq_lyapV] at hW
  have hc5 : thm2C5 γ μ ξ lam t ≤ 0 := by
    rw [thm2C5_def]
    dsimp only [ξ, lam]
    rw [hγ]
    have hμ0 : 0 ≤ μ t := hμ.1
    have hμ1 : μ t ≤ 1 := hμ.2
    nlinarith
  have hc6 : thm2C6 γ μ ξ t = 0 := by
    rw [thm2C6_def]
    dsimp only [ξ]
    rw [hγ]
    ring
  have hd7 : thm2D7 ξ β t ≤ 0 := by
    rw [thm2D7_def]
    dsimp only [ξ]
    have hβ0 : 0 ≤ β t := hβ.1
    have hβ1 : β t ≤ 1 := hβ.2
    nlinarith
  have hdisc : (thm2C6 γ μ ξ t * (1 - β t)) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t := by
    rw [hc6, zero_mul]
    nlinarith
  have hquad := quadForm_nonpos_of_nonpos hc5 hd7 hdisc ((1 / normP t) • g t (x t)) (y t - z t)
  have hlin : 2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) =
      (μ t / normP t) * (f t xStar - f t (x t)) := by
    dsimp only [lam]
    rw [hγ]
    ring
  linarith

/-- Single-step Lyapunov monotonicity `V_{t+1} ≤ V_t` under the hypotheses of
`prop1_lyap_step_le_at`. -/
theorem prop1_lyap_succ_le_at {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hβ : β t ∈ Set.Icc (0 : ℝ) 1) (hμ : μ t ∈ Set.Icc (0 : ℝ) 1) (hγ : γ t = μ t / 2)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapV xStar y z (t + 1) ≤ lyapV xStar y z t := by
  have hstep := prop1_lyap_step_le_at hf hsmooth hmin hLN hN hβ hμ hγ hx hy hz
  have hsub : f t xStar - f t (x t) ≤ 0 := sub_nonpos.2 (hmin (Set.mem_univ (x t)))
  have hcoeff : 0 ≤ μ t / normP t := div_nonneg hμ.1 hN.le
  have hrhs : (μ t / normP t) * (f t xStar - f t (x t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff hsub
  linarith

/-- Non-increasing monotonicity and uniform boundedness of `lyapV xStar y z` under the hypotheses
of Proposition 1 (`\label{prop:1}`). -/
theorem prop1_lyap_antitone {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    Antitone (lyapV xStar y z) ∧ BddAbove (Set.range (lyapV xStar y z)) := by
  have hanti : Antitone (lyapV xStar y z) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hμ01 : μ t ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.le.trans (hμ t).1, (hμ t).2⟩
    exact prop1_lyap_succ_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) (hmin.isMinOn t)
      (hN.le t) (hNpos t) (hβ t) hμ01 (hγ t) (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
  exact ⟨hanti, bddAbove_range_of_le (lyapV xStar y z 0) fun t ↦ hanti (Nat.zero_le t)⟩

/-- Uniform boundedness of all High-Order Tuner states, gradients, and suboptimality gaps under
the hypotheses of Proposition 1 (`\label{prop:1}`). -/
theorem prop1_signals_bounded {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) := by
  have hanti := (prop1_lyap_antitone hf hmin hN hNpos hht hε hβ hμ hγ).1
  set V0 : ℝ := lyapV xStar y z 0
  have hz : BddAbove (Set.range fun t ↦ ‖z t - xStar‖) :=
    bddAbove_range_of_le √V0 fun t ↦ by
      have hle : ‖z t - xStar‖ ^ 2 ≤ V0 := by
        have hVt : lyapV xStar y z t ≤ V0 := hanti (Nat.zero_le t)
        rw [lyapV_def] at hVt
        linarith [sq_nonneg ‖y t - z t‖]
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
  have hyz : BddAbove (Set.range fun t ↦ ‖y t - z t‖) :=
    bddAbove_range_of_le √V0 fun t ↦ by
      have hle : ‖y t - z t‖ ^ 2 ≤ V0 := by
        have hVt : lyapV xStar y z t ≤ V0 := hanti (Nat.zero_le t)
        rw [lyapV_def] at hVt
        linarith [sq_nonneg ‖z t - xStar‖]
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
  have hxz : BddAbove (Set.range fun t ↦ ‖x t - z t‖) := by
    obtain ⟨Myz, hMyz⟩ := hyz
    refine bddAbove_range_of_le Myz fun t ↦ ?_
    rw [hht.x_sub_z t, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hβ t).2)]
    have h1β : 1 - β t ≤ 1 := sub_le_self 1 (hβ t).1
    exact (mul_le_of_le_one_left (norm_nonneg _) h1β).trans (hMyz (Set.mem_range_self t))
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10⟩ :=
    signals_bounded_of_norm_bounds hf hmin hz hyz hxz
  exact ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10⟩

/-- Asymptotic convergence `f_t(x_t) - f_t(x*) → 0` under the hypotheses of Proposition 1
(`\label{prop:1}`). -/
theorem prop1_tendsto {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  obtain ⟨normPMax, hnormPMax⟩ := hN.exists_upperBound
  have hnormP_pos : 0 < normPMax := (hNpos 0).trans_le (hnormPMax 0)
  have hc_pos : 0 < ε / normPMax := div_pos hε hnormP_pos
  refine tendsto_sub_min_zero_of_lyap_step hmin (fun t ↦ lyapV_nonneg xStar y z t) hc_pos
    fun t ↦ ?_
  have hμ01 : μ t ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.le.trans (hμ t).1, (hμ t).2⟩
  have hstep := prop1_lyap_step_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) (hmin.isMinOn t)
    (hN.le t) (hNpos t) (hβ t) hμ01 (hγ t) (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
  have hsub : f t xStar - f t (x t) ≤ 0 := sub_nonpos.2 (hmin.isMinOn t (Set.mem_univ (x t)))
  have hratio : ε / normPMax ≤ μ t / normP t := by
    have h1 : ε / normPMax ≤ ε / normP t :=
      div_le_div_of_nonneg_left hε.le (hNpos t) (hnormPMax t)
    have h2 : ε / normP t ≤ μ t / normP t :=
      div_le_div_of_nonneg_right (hμ t).1 (hNpos t).le
    exact h1.trans h2
  have hmul : (μ t / normP t) * (f t xStar - f t (x t)) ≤
      (ε / normPMax) * (f t xStar - f t (x t)) :=
    mul_le_mul_of_nonpos_right hratio hsub
  exact hstep.trans hmul

/-- **Proposition 1 (`\label{prop:1}`):** for time-varying `L_t`-smooth convex objectives
`f_t` (`L ∈ ℓ_∞`) sharing a global minimizer `x*`, smoothness upper bounds `L_t ≤ normP_t`
(`0 < normP_t`, `normP ∈ ℓ_∞`), and High-Order Tuner hyperparameters `β_t ∈ [0, 1]`,
`μ_t ∈ [ε, 1]` (`ε > 0`), `γ_t = μ_t / 2`, the Lyapunov candidate
`V_t = ‖z_t - x*‖ ^ 2 + ‖y_t - z_t‖ ^ 2` is non-increasing and uniformly bounded, all
trajectories and gradients remain uniformly bounded, and `f_t(x_t) - f_t(x*) → 0`. -/
theorem prop1 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1) (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2) :
    Antitone (lyapV xStar y z) ∧
      BddAbove (Set.range (lyapV xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  obtain ⟨hanti, hV⟩ := prop1_lyap_antitone hf hmin hN hNpos hht hε hβ hμ hγ
  obtain ⟨hz, hzN, hyz, hyN, hxS, hxN, hgN, hfS, hfAbs⟩ :=
    prop1_signals_bounded hf hmin hN hNpos hht hε hβ hμ hγ
  exact ⟨hanti, hV, hz, hzN, hyz, hyN, hxS, hxN, hgN, hfS, hfAbs,
    prop1_tendsto hf hmin hN hNpos hht hε hβ hμ hγ⟩

end Proposition1

/-! ### Repaired Theorem 2: General weighted Lyapunov stability and convergence -/

section Theorem2

/-- Cleared-denominator quadratic stability condition for Theorem 2 (`\label{thm:2}`):
`c_5 < 0` and `c_6 ^ 2 (1 - β_t) ^ 2 ≤ 4 c_5 d_7`, avoiding division by `(1 - β_t) ^ 2`
and `4 c_5`. -/
def thm2QuadCondCleared (γ μ β ξ lam : ℕ → ℝ) (t : ℕ) : Prop :=
  thm2C5 γ μ ξ lam t < 0 ∧
    thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t

/-- Defining predicate for `Papers.arxiv_2405_13765.thm2QuadCondCleared`. -/
theorem thm2QuadCondCleared_def (γ μ β ξ lam : ℕ → ℝ) (t : ℕ) :
    thm2QuadCondCleared γ μ β ξ lam t =
      (thm2C5 γ μ ξ lam t < 0 ∧
        thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t) := rfl

/-- Characterization of `Papers.arxiv_2405_13765.thm2QuadCondCleared`. -/
@[simp, grind =]
theorem thm2QuadCondCleared_iff {γ μ β ξ lam : ℕ → ℝ} {t : ℕ} :
    thm2QuadCondCleared γ μ β ξ lam t ↔
      thm2C5 γ μ ξ lam t < 0 ∧
        thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t := Iff.rfl

/-- Strict negativity `c_5 < 0` from `thm2QuadCondCleared`. -/
theorem thm2QuadCondCleared.c5_neg {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCondCleared γ μ β ξ lam t) : thm2C5 γ μ ξ lam t < 0 := h.1

/-- Cleared-denominator discriminant inequality `c_6 ^ 2 (1 - β_t) ^ 2 ≤ 4 c_5 d_7` from
`thm2QuadCondCleared`. -/
theorem thm2QuadCondCleared.ineq {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCondCleared γ μ β ξ lam t) :
    thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t := h.2

/-- Whenever `0 < ξ_{t+1}`, `thm2QuadCond` implies `thm2QuadCondCleared`. -/
theorem thm2QuadCond.to_cleared {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCond γ μ β ξ lam t) (hξ : 0 < ξ (t + 1)) :
    thm2QuadCondCleared γ μ β ξ lam t :=
  ⟨h.c5_neg, h.four_mul_c5_mul_d7_ge (h.beta_ne_one hξ)⟩

/-- Whenever `β_t ≠ 1`, `thm2QuadCondCleared` implies `thm2QuadCond`. -/
theorem thm2QuadCondCleared.to_thm2QuadCond {γ μ β ξ lam : ℕ → ℝ} {t : ℕ}
    (h : thm2QuadCondCleared γ μ β ξ lam t) (hβ : β t ≠ 1) :
    thm2QuadCond γ μ β ξ lam t :=
  (thm2QuadCond_iff_of_beta_ne_one h.c5_neg hβ).2 h.ineq

/-- Whenever `0 ≤ λ_t` and `0 ≤ ξ_{t+1}`, the strict inequality `c_5 < 0` forces `0 < γ_t`. -/
theorem thm2C5_neg_imp_gamma_pos {γ μ ξ lam : ℕ → ℝ} {t : ℕ}
    (hlam : 0 ≤ lam t) (hξ : 0 ≤ ξ (t + 1)) (hc5 : thm2C5 γ μ ξ lam t < 0) :
    0 < γ t := by
  rw [thm2C5_def] at hc5
  by_contra! hγ
  have h1 : 0 ≤ γ t ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ξ (t + 1) * (γ t - μ t) ^ 2 := mul_nonneg hξ (sq_nonneg _)
  have h3 : 0 ≤ -(1 + lam t) * γ t := by nlinarith
  linarith

section Theorem2Spaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step weighted Lyapunov decrease bound for Theorem 2 (`\label{thm:2}`): under
`thm2QuadCondCleared` with `0 ≤ λ_t` and `0 ≤ ξ_{t+1}`,
`W_{t+1} - W_t ≤ 2 (1 - λ_t) (γ_t / normP_t) (f_t(x*) - f_t(x_t))`. -/
theorem thm2_lyap_step_le_at {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hlam : 0 ≤ lam t) (hξ : 0 ≤ ξ (t + 1))
    (hquad : thm2QuadCondCleared γ μ β ξ lam t)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapW ξ xStar y z (t + 1) - lyapW ξ xStar y z t ≤
      2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) := by
  have hγpos : 0 < γ t := thm2C5_neg_imp_gamma_pos hlam hξ hquad.c5_neg
  have hW := lyapW_succ_sub_lyapW_le (ξ := ξ) (lam := lam) hf hsmooth hmin hLN hN hγpos.le hlam
    hx hy hz
  have hdisc : (thm2C6 γ μ ξ t * (1 - β t)) ^ 2 ≤ 4 * thm2C5 γ μ ξ lam t * thm2D7 ξ β t := by
    simpa [mul_pow] using hquad.ineq
  have hqf := quadForm_nonpos_of_four_mul_le hquad.c5_neg hdisc
    ((1 / normP t) • g t (x t)) (y t - z t)
  linarith

/-- Single-step weighted Lyapunov monotonicity `W_{t+1} ≤ W_t` under `thm2QuadCondCleared` when
`0 ≤ λ_t ≤ 1` and `0 ≤ ξ_{t+1}`. -/
theorem thm2_lyap_succ_le_at {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hf : ConvexOn ℝ Set.univ (f t)) (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hlam0 : 0 ≤ lam t) (hlam1 : lam t ≤ 1) (hξ : 0 ≤ ξ (t + 1))
    (hquad : thm2QuadCondCleared γ μ β ξ lam t)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapW ξ xStar y z (t + 1) ≤ lyapW ξ xStar y z t := by
  have hγpos : 0 < γ t := thm2C5_neg_imp_gamma_pos hlam0 hξ hquad.c5_neg
  have hstep := thm2_lyap_step_le_at hf hsmooth hmin hLN hN hlam0 hξ hquad hx hy hz
  have hsub : f t xStar - f t (x t) ≤ 0 := sub_nonpos.2 (hmin (Set.mem_univ (x t)))
  have hcoeff : 0 ≤ 2 * (1 - lam t) * γ t / normP t :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 hlam1)) hγpos.le) hN.le
  have hrhs : 2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff hsub
  linarith

private lemma thm2_bounded_cleared_of_Icc_zero_one {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) 1)
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    Antitone (lyapW ξ xStar y z) ∧
      BddAbove (Set.range (lyapW ξ xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) := by
  have hanti : Antitone (lyapW ξ xStar y z) :=
    antitone_nat_of_succ_le fun t ↦ thm2_lyap_succ_le_at (hf.convexOn t)
      (hf.hasLipschitzGrad t) (hmin.isMinOn t) (hN.le t) (hNpos t) (hlam t).1 (hlam t).2
      (hε.le.trans (hξ (t + 1))) (hquad t) (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
  set W0 : ℝ := lyapW ξ xStar y z 0
  have hW_bdd : BddAbove (Set.range (lyapW ξ xStar y z)) :=
    bddAbove_range_of_le W0 fun t ↦ hanti (Nat.zero_le t)
  have hz : BddAbove (Set.range fun t ↦ ‖z t - xStar‖) :=
    bddAbove_range_of_le √W0 fun t ↦ by
      have hle : ‖z t - xStar‖ ^ 2 ≤ W0 := by
        have hWt : lyapW ξ xStar y z t ≤ W0 := hanti (Nat.zero_le t)
        rw [lyapW_def] at hWt
        have hterm : 0 ≤ ξ t * ‖y t - z t‖ ^ 2 :=
          mul_nonneg (hε.le.trans (hξ t)) (sq_nonneg _)
        linarith
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle
  have hyz : BddAbove (Set.range fun t ↦ ‖y t - z t‖) :=
    bddAbove_range_of_le √(W0 / ε) fun t ↦ by
      have hWt : lyapW ξ xStar y z t ≤ W0 := hanti (Nat.zero_le t)
      rw [lyapW_def] at hWt
      have heps_mul : ε * ‖y t - z t‖ ^ 2 ≤ ξ t * ‖y t - z t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hξ t) (sq_nonneg _)
      have hle_W0 : ε * ‖y t - z t‖ ^ 2 ≤ W0 := by linarith [sq_nonneg ‖z t - xStar‖]
      have hle_div : ‖y t - z t‖ ^ 2 ≤ W0 / ε := (le_div_iff₀' hε).2 hle_W0
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle_div
  have hxz : BddAbove (Set.range fun t ↦ ‖x t - z t‖) :=
    bddAbove_range_of_le √(W0 / ε) fun t ↦ by
      have hd7 : thm2D7 ξ β t ≤ 0 := by
        have hineq := (hquad t).ineq
        have hc5 := (hquad t).c5_neg
        have hsq : 0 ≤ thm2C6 γ μ ξ t ^ 2 * (1 - β t) ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith
      rw [thm2D7_def] at hd7
      have hξ_step : ξ (t + 1) * (1 - β t) ^ 2 ≤ ξ t := sub_nonpos.1 hd7
      have hxz_norm : ‖x t - z t‖ ^ 2 = (1 - β t) ^ 2 * ‖y t - z t‖ ^ 2 := by
        rw [hht.x_sub_z t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have heps_mul : ε * ‖x t - z t‖ ^ 2 ≤ ξ (t + 1) * ‖x t - z t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hξ (t + 1)) (sq_nonneg _)
      have hstep_mul : ξ (t + 1) * ‖x t - z t‖ ^ 2 ≤ ξ t * ‖y t - z t‖ ^ 2 := by
        rw [hxz_norm, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hξ_step (sq_nonneg _)
      have hWt : lyapW ξ xStar y z t ≤ W0 := hanti (Nat.zero_le t)
      rw [lyapW_def] at hWt
      have hle_W0 : ε * ‖x t - z t‖ ^ 2 ≤ W0 := by linarith [sq_nonneg ‖z t - xStar‖]
      have hle_div : ‖x t - z t‖ ^ 2 ≤ W0 / ε := (le_div_iff₀' hε).2 hle_W0
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle_div
  exact ⟨hanti, hW_bdd, signals_bounded_of_norm_bounds hf hmin hz hyz hxz⟩

/-- Monotonicity and uniform boundedness of `lyapW` and all trajectory, gradient, and
suboptimality signals under the cleared-denominator quadratic condition `thm2QuadCondCleared`. -/
theorem thm2_bounded_cleared {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    Antitone (lyapW ξ xStar y z) ∧
      BddAbove (Set.range (lyapW ξ xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) :=
  thm2_bounded_cleared_of_Icc_zero_one hf hmin hN hNpos hht hε
    (fun t ↦ ⟨(hlam t).1, (hlam t).2.trans (sub_le_self 1 hε.le)⟩) hξ hquad

/-- Monotonicity and uniform boundedness of `lyapW` and all trajectory, gradient, and
suboptimality signals under `thm2QuadCond` (Theorem 2, `\label{thm:2}`). -/
theorem thm2_bounded {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hquad : ∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) :
    Antitone (lyapW ξ xStar y z) ∧
      BddAbove (Set.range (lyapW ξ xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) :=
  thm2_bounded_cleared hf hmin hN hNpos hht hε hlam hξ
    fun t ↦ (hquad t).to_cleared (hε.trans_le (hξ (t + 1)))

/-- Repaired suboptimality convergence `f_t(x_t) - f_t(x*) → 0` under `thm2QuadCondCleared` and
uniform positive lower bound `0 < γMin ≤ γ_t`. -/
theorem thm2_convergent_cleared {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε γMin : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)
    (hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t) :
    Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  obtain ⟨normPMax, hnormPMax⟩ := hN.exists_upperBound
  have hnormP_pos : 0 < normPMax := (hNpos 0).trans_le (hnormPMax 0)
  have hc_pos : 0 < (2 * ε * γMin) / normPMax := by positivity
  refine tendsto_sub_min_zero_of_lyap_step hmin
    (fun t ↦ lyapW_nonneg xStar y z (hε.le.trans (hξ t))) hc_pos fun t ↦ ?_
  have hstep := thm2_lyap_step_le_at (hf.convexOn t) (hf.hasLipschitzGrad t) (hmin.isMinOn t)
    (hN.le t) (hNpos t) (hlam t).1 (hε.le.trans (hξ (t + 1))) (hquad t)
    (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
  have hsub : f t xStar - f t (x t) ≤ 0 := sub_nonpos.2 (hmin.isMinOn t (Set.mem_univ (x t)))
  have hnum : 2 * ε * γMin ≤ 2 * (1 - lam t) * γ t := by
    have h1lam : ε ≤ 1 - lam t := by linarith [(hlam t).2]
    have hmul1 : 2 * ε ≤ 2 * (1 - lam t) := by linarith
    have hnonneg : 0 ≤ 2 * (1 - lam t) := by linarith
    exact mul_le_mul hmul1 (hγ t) hγMin.le hnonneg
  have hratio : (2 * ε * γMin) / normPMax ≤ 2 * (1 - lam t) * γ t / normP t := by
    have h1 : (2 * ε * γMin) / normPMax ≤ (2 * ε * γMin) / normP t :=
      div_le_div_of_nonneg_left (by positivity) (hNpos t) (hnormPMax t)
    have h2 : (2 * ε * γMin) / normP t ≤ 2 * (1 - lam t) * γ t / normP t :=
      div_le_div_of_nonneg_right hnum (hNpos t).le
    exact h1.trans h2
  have hmul : 2 * (1 - lam t) * γ t / normP t * (f t xStar - f t (x t)) ≤
      (2 * ε * γMin) / normPMax * (f t xStar - f t (x t)) :=
    mul_le_mul_of_nonpos_right hratio hsub
  exact hstep.trans hmul

/-- Repaired suboptimality convergence `f_t(x_t) - f_t(x*) → 0` under `thm2QuadCond` and
uniform positive lower bound `0 < γMin ≤ γ_t`. -/
theorem thm2_convergent {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε γMin : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)
    (hquad : ∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) :
    Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) :=
  thm2_convergent_cleared hf hmin hN hNpos hht hε hlam hξ hγMin hγ
    fun t ↦ (hquad t).to_cleared (hε.trans_le (hξ (t + 1)))

/-- **Repaired Theorem 2 (`\label{thm:2}`):** under Assumptions 1–3, `0 < normP_t`,
`IsHighOrderTuner`, `λ_t ∈ [0, 1 - ε]`, `ξ_t ≥ ε > 0`, uniform positive step lower bound
`0 < γMin ≤ γ_t`, and the quadratic stability condition `thm2QuadCond`, the weighted Lyapunov
candidate `W_t = ‖z_t - x*‖ ^ 2 + ξ_t ‖y_t - z_t‖ ^ 2` is non-increasing and uniformly bounded,
all trajectories and gradients remain uniformly bounded, and `f_t(x_t) - f_t(x*) → 0`. -/
theorem thm2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP ξ lam : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {ε γMin : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hε : 0 < ε)
    (hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε))
    (hξ : ∀ t : ℕ, ε ≤ ξ t)
    (hγMin : 0 < γMin) (hγ : ∀ t : ℕ, γMin ≤ γ t)
    (hquad : ∀ t : ℕ, thm2QuadCond γ μ β ξ lam t) :
    Antitone (lyapW ξ xStar y z) ∧
      BddAbove (Set.range (lyapW ξ xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  obtain ⟨hanti, hW, hz, hzN, hyz, hyN, hxz, hxS, hxN, hgN, hfS, hfAbs⟩ :=
    thm2_bounded hf hmin hN hNpos hht hε hlam hξ hquad
  exact ⟨hanti, hW, hz, hzN, hyz, hyN, hxz, hxS, hxN, hgN, hfS, hfAbs,
    thm2_convergent hf hmin hN hNpos hht hε hlam hξ hγMin hγ hquad⟩

end Theorem2Spaces

end Theorem2

/-! ### Corollary 2.1: Explicit time-varying hyperparameter family -/

section Corollary1

private lemma cor1_discriminant_identity (g lam : ℝ) (hg : g ≠ 0) :
    4 * (g ^ 2 + 1 * (g - 1) ^ 2 - (1 + lam) * g) * (1 * (1 - 1 / g) ^ 2 - 1) -
      (2 * (1 * (g - 1) + g)) ^ 2 * (1 - 1 / g) ^ 2 =
      (4 * (2 * g - 1) * (lam - (2 * g - 1) * (g - 1))) / g := by
  field_simp
  ring

/-- Verification of `thm2QuadCondCleared` for the Corollary 2.1 (`\label{cor:1}`) boundedness
parameter family `γ_t ∈ [1, 3/2]`, `μ_t = 1`, `β_t = 1 / γ_t` with `ξ_t = 1` and `λ_t = 1`. -/
theorem cor1_quadCondCleared_bounded {γ μ β : ℕ → ℝ} {t : ℕ}
    (hγ : γ t ∈ Set.Icc (1 : ℝ) (3 / 2)) (hμ : μ t = 1) (hβ : β t = 1 / γ t) :
    thm2QuadCondCleared γ μ β (fun _ ↦ 1) (fun _ ↦ 1) t := by
  rw [thm2QuadCondCleared_iff, thm2C5_def, thm2C6_def, thm2D7_def, hμ, hβ]
  have h1 : 1 ≤ γ t := hγ.1
  have h2 : γ t ≤ 3 / 2 := hγ.2
  have hg0 : γ t ≠ 0 := by linarith
  have hc5 : γ t ^ 2 + 1 * (γ t - 1) ^ 2 - (1 + 1) * γ t < 0 := by
    have hsq : (γ t - 1) ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  refine ⟨hc5, ?_⟩
  have hid := cor1_discriminant_identity (γ t) 1 hg0
  have hnum : 0 ≤ 4 * (2 * γ t - 1) * (1 - (2 * γ t - 1) * (γ t - 1)) := by
    have hfac : 1 - (2 * γ t - 1) * (γ t - 1) = γ t * (3 - 2 * γ t) := by ring
    rw [hfac]
    have ha : 0 ≤ 2 * γ t - 1 := by linarith
    have hb : 0 ≤ 3 - 2 * γ t := by linarith
    positivity
  have hdiv : 0 ≤ (4 * (2 * γ t - 1) * (1 - (2 * γ t - 1) * (γ t - 1))) / γ t :=
    div_nonneg hnum (by linarith)
  linarith

/-- Boundedness part of **Corollary 2.1 (`\label{cor:1}`):** for `γ_t ∈ [1, 3/2]`, `μ_t = 1`,
and `β_t = 1 / γ_t`, the Lyapunov function `V_t` and all states, gradients, and suboptimality gaps
remain uniformly bounded. -/
theorem cor1_bounded {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hγ : ∀ t : ℕ, γ t ∈ Set.Icc (1 : ℝ) (3 / 2))
    (hμ : ∀ t : ℕ, μ t = 1) (hβ : ∀ t : ℕ, β t = 1 / γ t) :
    BddAbove (Set.range (lyapV xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) := by
  obtain ⟨_, hW, hz, hzN, hyz, hyN, _, hxS, hxN, hgN, hfS, hfAbs⟩ :=
    thm2_bounded_cleared_of_Icc_zero_one hf hmin hN hNpos hht zero_lt_one
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ le_rfl)
      (fun t ↦ cor1_quadCondCleared_bounded (hγ t) (hμ t) (hβ t))
  have hV : BddAbove (Set.range (lyapV xStar y z)) := by
    simpa only [← funext (lyapW_one_eq_lyapV xStar y z)] using hW
  exact ⟨hV, hz, hzN, hyz, hyN, hxS, hxN, hgN, hfS, hfAbs⟩

/-- Verification of `thm2QuadCondCleared` and parameter bounds on the full closed interval
`γ_t ∈ [1, γBar]` (`γBar < 3/2`) for Corollary 2.1 (`\label{cor:1}`). -/
theorem cor1_quadCondCleared_convergent {γ μ β : ℕ → ℝ} {γBar : ℝ} (hγBar : γBar < 3 / 2)
    {t : ℕ} (hγ : γ t ∈ Set.Icc (1 : ℝ) γBar) (hμ : μ t = 1) (hβ : β t = 1 / γ t) :
    let ξ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun s ↦ max (1 / 2) ((2 * γ s - 1) * (γ s - 1))
    let ε : ℝ := min (1 / 2) (1 - (2 * γBar - 1) * (γBar - 1))
    0 < ε ∧ lam t ∈ Set.Icc (0 : ℝ) (1 - ε) ∧ ε ≤ ξ t ∧ 1 ≤ γ t ∧
      thm2QuadCondCleared γ μ β ξ lam t := by
  intro ξ lam ε
  have h1 : 1 ≤ γ t := hγ.1
  have h2 : γ t ≤ γBar := hγ.2
  have hBar1 : 1 ≤ γBar := h1.trans h2
  have hBar_lt : (2 * γBar - 1) * (γBar - 1) < 1 := by nlinarith
  have hε_pos : 0 < ε := lt_min (by norm_num) (sub_pos.2 hBar_lt)
  have hlam0 : 0 ≤ lam t := le_trans (by norm_num) (le_max_left _ _)
  have hlam_ub : lam t ≤ 1 - ε := by
    have hmono : (2 * γ t - 1) * (γ t - 1) ≤ (2 * γBar - 1) * (γBar - 1) := by
      have ha : 0 ≤ 2 * γBar - 1 := by linarith
      have hb : 0 ≤ γ t - 1 := by linarith
      exact mul_le_mul (by linarith) (by linarith) hb ha
    have hmax : lam t ≤ max (1 / 2) ((2 * γBar - 1) * (γBar - 1)) :=
      max_le_max le_rfl hmono
    have h1ε : max (1 / 2) ((2 * γBar - 1) * (γBar - 1)) = 1 - ε := by
      dsimp only [ε]
      rcases le_total (1 / 2 : ℝ) (1 - (2 * γBar - 1) * (γBar - 1)) with hle | hle
      · rw [min_eq_left hle, max_eq_left (by linarith)]
        ring
      · rw [min_eq_right hle, max_eq_right (by linarith)]
        ring
    exact hmax.trans_eq h1ε
  have hξ_ge : ε ≤ ξ t := (min_le_left _ _).trans (by norm_num)
  refine ⟨hε_pos, ⟨hlam0, hlam_ub⟩, hξ_ge, h1, ?_⟩
  rw [thm2QuadCondCleared_iff, thm2C5_def, thm2C6_def, thm2D7_def]
  dsimp only [ξ]
  rw [hμ, hβ]
  have hlam_half : 1 / 2 ≤ lam t := le_max_left _ _
  have hlam_quad : (2 * γ t - 1) * (γ t - 1) ≤ lam t := le_max_right _ _
  have hc5 : γ t ^ 2 + 1 * (γ t - 1) ^ 2 - (1 + lam t) * γ t < 0 := by
    have hid5 : γ t ^ 2 + 1 * (γ t - 1) ^ 2 - (1 + lam t) * γ t =
        (2 * γ t - 1) * (γ t - 1) - lam t * γ t := by ring
    rw [hid5]
    rcases h1.eq_or_lt with hEq1 | hGt1
    · rw [← hEq1]
      linarith
    · have hlam_pos : 0 < lam t := lt_of_lt_of_le (by norm_num) hlam_half
      have hmul : lam t * 1 < lam t * γ t := mul_lt_mul_of_pos_left hGt1 hlam_pos
      linarith
  refine ⟨hc5, ?_⟩
  have hg0 : γ t ≠ 0 := by linarith
  have hid := cor1_discriminant_identity (γ t) (lam t) hg0
  have hnum : 0 ≤ 4 * (2 * γ t - 1) * (lam t - (2 * γ t - 1) * (γ t - 1)) := by
    have ha : 0 ≤ 2 * γ t - 1 := by linarith
    have hb : 0 ≤ lam t - (2 * γ t - 1) * (γ t - 1) := sub_nonneg.2 hlam_quad
    positivity
  have hdiv : 0 ≤ (4 * (2 * γ t - 1) * (lam t - (2 * γ t - 1) * (γ t - 1))) / γ t :=
    div_nonneg hnum (by linarith)
  linarith

/-- Verification of `thm2QuadCond` and parameter bounds on `γ_t ∈ (1, γBar]` (`γBar < 3/2`)
for Corollary 2.1 (`\label{cor:1}`). -/
theorem cor1_quadCond_convergent {γ μ β : ℕ → ℝ} {γBar : ℝ} (hγBar : γBar < 3 / 2)
    {t : ℕ} (hγ : γ t ∈ Set.Ioc (1 : ℝ) γBar) (hμ : μ t = 1) (hβ : β t = 1 / γ t) :
    let ξ : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun s ↦ max (1 / 2) ((2 * γ s - 1) * (γ s - 1))
    let ε : ℝ := min (1 / 2) (1 - (2 * γBar - 1) * (γBar - 1))
    0 < ε ∧ lam t ∈ Set.Icc (0 : ℝ) (1 - ε) ∧ ε ≤ ξ t ∧ 1 ≤ γ t ∧
      thm2QuadCond γ μ β ξ lam t := by
  obtain ⟨hε, hlam, hξ, hγ1, hcleared⟩ :=
    cor1_quadCondCleared_convergent hγBar ⟨hγ.1.le, hγ.2⟩ hμ hβ
  have hβne : β t ≠ 1 := by
    rw [hβ, one_div]
    exact inv_ne_one.2 hγ.1.ne'
  exact ⟨hε, hlam, hξ, hγ1, hcleared.to_thm2QuadCond hβne⟩

/-- Full **Corollary 2.1 (`\label{cor:1}`):** when `γBar < 3/2`, `γ_t ∈ [1, γBar]`, `μ_t = 1`,
and `β_t = 1 / γ_t`, all boundedness conclusions of `cor1_bounded` hold together with
asymptotic convergence `f_t(x_t) - f_t(x*) → 0`. -/
theorem cor1_convergent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {γBar : ℝ}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hNpos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z) (hγBar : γBar < 3 / 2)
    (hγ : ∀ t : ℕ, γ t ∈ Set.Icc (1 : ℝ) γBar)
    (hμ : ∀ t : ℕ, μ t = 1) (hβ : ∀ t : ℕ, β t = 1 / γ t) :
    BddAbove (Set.range (lyapV xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) ∧
      (BddAbove (Set.range fun t ↦ |f t xStar|) → BddAbove (Set.range fun t ↦ |f t (x t)|)) ∧
      Filter.Tendsto (fun t ↦ f t (x t) - f t xStar) Filter.atTop (𝓝 0) := by
  let ξ : ℕ → ℝ := fun _ ↦ 1
  let lam : ℕ → ℝ := fun s ↦ max (1 / 2) ((2 * γ s - 1) * (γ s - 1))
  let ε : ℝ := min (1 / 2) (1 - (2 * γBar - 1) * (γBar - 1))
  have hpt : ∀ t : ℕ, 0 < ε ∧ lam t ∈ Set.Icc (0 : ℝ) (1 - ε) ∧ ε ≤ ξ t ∧ 1 ≤ γ t ∧
      thm2QuadCondCleared γ μ β ξ lam t :=
    fun t ↦ cor1_quadCondCleared_convergent hγBar (hγ t) (hμ t) (hβ t)
  have hε : 0 < ε := (hpt 0).1
  have hlam : ∀ t : ℕ, lam t ∈ Set.Icc (0 : ℝ) (1 - ε) := fun t ↦ (hpt t).2.1
  have hξ : ∀ t : ℕ, ε ≤ ξ t := fun t ↦ (hpt t).2.2.1
  have hγ1 : ∀ t : ℕ, 1 ≤ γ t := fun t ↦ (hpt t).2.2.2.1
  have hquad : ∀ t : ℕ, thm2QuadCondCleared γ μ β ξ lam t := fun t ↦ (hpt t).2.2.2.2
  obtain ⟨_, hW, hz, hzN, hyz, hyN, _, hxS, hxN, hgN, hfS, hfAbs⟩ :=
    thm2_bounded_cleared hf hmin hN hNpos hht hε hlam hξ hquad
  have hV : BddAbove (Set.range (lyapV xStar y z)) := by
    simpa only [← funext (lyapW_one_eq_lyapV xStar y z)] using hW
  exact ⟨hV, hz, hzN, hyz, hyN, hxS, hxN, hgN, hfS, hfAbs,
    thm2_convergent_cleared hf hmin hN hNpos hht hε hlam hξ zero_lt_one hγ1 hquad⟩

end Corollary1

end Papers.arxiv_2405_13765

end
