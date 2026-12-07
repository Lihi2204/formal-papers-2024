module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_06778.DisagreementOneStep

/-!
# Cumulative `ℓ₂` Contraction and Coefficient Definitions for Unconstrained DQN

Establishes the mean-sequence recurrences (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`),
one-step consensus-disagreement inequalities (`\label{lem:sequence_bounds}`,
`eq:disagreement_x`–`eq:lemma_disagreement_z`), self-contained cumulative `ℓ₂` contraction
(`cum_l2_contraction_le`), coupled cumulative bounds on `X^{(k)}` and `V^{(k)}`
(`eq:sqrt_X_V_definition`–`eq:V_bound`), constructive step-size smallness thresholds, and the
constant step-size remark (`sections/convergence_analysis.tex` Remark 1) for `arXiv:2402.06778v2`,
under standard Lean axioms.

## Main declarations

* **Mean-sequence recurrences**: `agentMean_x_succ`, `agentMeanVec_x_succ`, `agentMean_v_succ`,
  `agentMean_v_eq_agentMean_jointGrad`, `agentMeanVec_v_eq_agentMeanVec_jointGrad`,
  `agentMean_z_zero`, `agentMean_z_succ`.
* **One-step disagreement bounds (Lemma 2)**: `agentDisagreement_x_succ`,
  `agentDisagreement_v_succ`, `agentDisagreement_z_zero`, `agentDisagreement_z_succ`,
  `norm_d_le_mul_v`, `norm_d_le_q_mul_v`, `one_le_stepSizeRatio`,
  `norm_agentDisagreement_scaleAgents_le`, `disagreement_z_le`, `disagreement_z_succ_le`,
  `disagreement_x_succ_le`, `norm_x_succ_sub_x_le`, `disagreement_v_succ_le`.
* **Cumulative `ℓ₂` bounds**: `cumDisagreementX`, `cumDisagreementV`, `cumProgressR`,
  `cum_l2_contraction_le`, `cum_l2_triangle_le`, `cumDisagreementX_le`, `cumDisagreementV_le`,
  `dqnAlphaCrit`, `dqnLamV_lt_one_of_lt_crit`, `dqnRho_mul_lt_half_of_lt_crit`.
* **Constant step-size remark**: `isBoundedStepSchedule_const`, `remark1_const_stepsize_cond`.

## Source correspondence

* `sections/appendices/appendix.tex` (`arXiv:2402.06778v2`, §A `L14–116`): mean updates
  (`eq:dqn_mean_x_update`–`eq:dqn_mean_z_update`), Lemma 2 (`\label{lem:sequence_bounds}`),
  and cumulative bounds (`eq:sqrt_X_V_definition`–`eq:V_bound`).
* `sections/convergence_analysis.tex` (`arXiv:2402.06778v2`, `L27–29`): Remark 1 on constant
  step-sizes.
-/

namespace Papers.arxiv_2402_06778

open scoped InnerProductSpace Matrix

public section


/-! ### 3. Cumulative `ℓ₂` Bounds and Xu et al. Contraction Lemma -/

section CumulativeBounds

/-- Cumulative `ℓ₂` disagreement norm `X^{(k)} = √(∑_{l=0}^k ‖\tilde{x}^{(l)}‖²)`. -/
noncomputable def cumDisagreementX {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ℕ → AgentState ι κ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.range (k + 1), ‖agentDisagreement (x l)‖ ^ 2)

theorem cumDisagreementX_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ℕ → AgentState ι κ) (k : ℕ) :
    cumDisagreementX x k =
      Real.sqrt (∑ l ∈ Finset.range (k + 1), ‖agentDisagreement (x l)‖ ^ 2) := (rfl)

theorem cumDisagreementX_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ℕ → AgentState ι κ) (k : ℕ) : 0 ≤ cumDisagreementX x k :=
  Real.sqrt_nonneg _

/-- Cumulative `ℓ₂` gradient-tracking disagreement `V^{(k)} = √(∑_{l=0}^k ‖\tilde{v}^{(l)}‖²)`. -/
noncomputable def cumDisagreementV {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ℕ → AgentState ι κ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.range (k + 1), ‖agentDisagreement (v l)‖ ^ 2)

theorem cumDisagreementV_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ℕ → AgentState ι κ) (k : ℕ) :
    cumDisagreementV v k =
      Real.sqrt (∑ l ∈ Finset.range (k + 1), ‖agentDisagreement (v l)‖ ^ 2) := (rfl)

theorem cumDisagreementV_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ℕ → AgentState ι κ) (k : ℕ) : 0 ≤ cumDisagreementV v k :=
  Real.sqrt_nonneg _

/-- Cumulative `ℓ₂` progress residual
`R^{(k)} = √(∑_{l=0}^k (‖mean(α^{(l)} z^{(l)})‖² + ‖mean(g^{(l+1)})‖²))`. -/
noncomputable def cumProgressR {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x z : ℕ → AgentState ι κ) (α : ℕ → ι → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∑ l ∈ Finset.range (k + 1),
    (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 + ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2))

theorem cumProgressR_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x z : ℕ → AgentState ι κ) (α : ℕ → ι → ℝ) (k : ℕ) :
    cumProgressR g x z α k = Real.sqrt (∑ l ∈ Finset.range (k + 1),
      (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
        ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2)) := (rfl)

theorem cumProgressR_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (x z : ℕ → AgentState ι κ) (α : ℕ → ι → ℝ) (k : ℕ) :
    0 ≤ cumProgressR g x z α k :=
  Real.sqrt_nonneg _

theorem cum_l2_triangle_le (S : Finset ℕ) (u v : ℕ → ℝ) :
    Real.sqrt (∑ l ∈ S, (u l + v l) ^ 2) ≤
      Real.sqrt (∑ l ∈ S, u l ^ 2) + Real.sqrt (∑ l ∈ S, v l ^ 2) := by
  have hu : 0 ≤ ∑ l ∈ S, u l ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ ∑ l ∈ S, v l ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : ∑ l ∈ S, u l * v l ≤
      Real.sqrt (∑ l ∈ S, u l ^ 2) * Real.sqrt (∑ l ∈ S, v l ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S u v
    rw [← Real.sqrt_mul hu]
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hu hv)]; exact hsq)
      (Real.sqrt_nonneg _)
  have hsum : ∑ l ∈ S, (u l + v l) ^ 2 ≤
      (Real.sqrt (∑ l ∈ S, u l ^ 2) + Real.sqrt (∑ l ∈ S, v l ^ 2)) ^ 2 := by
    have hexp : ∑ l ∈ S, (u l + v l) ^ 2 =
        (∑ l ∈ S, u l ^ 2) + 2 * (∑ l ∈ S, u l * v l) + ∑ l ∈ S, v l ^ 2 := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  exact le_of_sq_le_sq
    (by rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem cum_l2_contraction_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {a w : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hstep : ∀ k, a (k + 1) ≤ c * a k + w k)
    (k : ℕ) :
    Real.sqrt (∑ l ∈ Finset.range (k + 1), a l ^ 2) ≤
      a 0 / Real.sqrt (1 - c) + Real.sqrt (∑ l ∈ Finset.range k, w l ^ 2) / (1 - c) := by
  let A : ℝ := Real.sqrt (∑ l ∈ Finset.range (k + 1), a l ^ 2)
  let A' : ℝ := Real.sqrt (∑ l ∈ Finset.range k, a l ^ 2)
  let W : ℝ := Real.sqrt (∑ l ∈ Finset.range k, w l ^ 2)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA'0 : 0 ≤ A' := Real.sqrt_nonneg _
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hA'A : A' ≤ A := by
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ k))
      fun _ _ _ ↦ sq_nonneg _
  have hsum_A : A ^ 2 = a 0 ^ 2 + ∑ l ∈ Finset.range k, a (l + 1) ^ 2 := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_range_succ']
    ring
  have hsum_step : ∑ l ∈ Finset.range k, a (l + 1) ^ 2 ≤
      ∑ l ∈ Finset.range k, (c * a l + w l) ^ 2 := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact pow_le_pow_left₀ (ha (l + 1)) (hstep l) 2
  have htri : Real.sqrt (∑ l ∈ Finset.range k, (c * a l + w l) ^ 2) ≤ c * A' + W := by
    have h1 := cum_l2_triangle_le (Finset.range k) (fun l ↦ c * a l) w
    have hcA' : Real.sqrt (∑ l ∈ Finset.range k, (c * a l) ^ 2) = c * A' := by
      have hex : ∑ l ∈ Finset.range k, (c * a l) ^ 2 =
          c ^ 2 * ∑ l ∈ Finset.range k, a l ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hex, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0]
    rwa [hcA'] at h1
  have hsq_rhs : ∑ l ∈ Finset.range k, (c * a l + w l) ^ 2 ≤ (c * A + W) ^ 2 := by
    have hsq1 : ∑ l ∈ Finset.range k, (c * a l + w l) ^ 2 ≤ (c * A' + W) ^ 2 := by
      have hnn : 0 ≤ ∑ l ∈ Finset.range k, (c * a l + w l) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
    have hle : c * A' + W ≤ c * A + W := add_le_add (mul_le_mul_of_nonneg_left hA'A hc0) le_rfl
    exact hsq1.trans (pow_le_pow_left₀ (add_nonneg (mul_nonneg hc0 hA'0) hW0) hle 2)
  have hquad_A : (1 - c ^ 2) * A ^ 2 - 2 * c * W * A - (a 0 ^ 2 + W ^ 2) ≤ 0 := by
    have h1 : A ^ 2 ≤ a 0 ^ 2 + (c * A + W) ^ 2 := by linarith
    linarith
  let s : ℝ := Real.sqrt (1 - c)
  have h1mc : 0 < 1 - c := sub_pos.mpr hc1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mc
  have hs_sq : s ^ 2 = 1 - c := Real.sq_sqrt h1mc.le
  have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
  let B : ℝ := a 0 / s + W / (1 - c)
  have hB0 : 0 ≤ B := add_nonneg (div_nonneg (ha 0) hs_pos.le) (div_nonneg hW0 h1mc.le)
  have hid : (1 - c ^ 2) * B ^ 2 - 2 * c * W * B - (a 0 ^ 2 + W ^ 2) =
      c * a 0 ^ 2 + 2 * a 0 * W / s := by
    have hsne : s ≠ 0 := hs_pos.ne'
    have h1ne : 1 - c ≠ 0 := h1mc.ne'
    dsimp only [B]
    have h1mc_eq : c = 1 - s ^ 2 := by linarith [hs_sq]
    rw [h1mc_eq]
    field_simp [hsne, h1ne]
    ring
  have hquad_B : 0 ≤ (1 - c ^ 2) * B ^ 2 - 2 * c * W * B - (a 0 ^ 2 + W ^ 2) := by
    rw [hid]
    exact add_nonneg (mul_nonneg hc0 (sq_nonneg _))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha 0)) hW0) hs_pos.le)
  by_contra hlt
  push Not at hlt
  have hBA : B < A := hlt
  have hdiff_pos : 0 < A - B := sub_pos.mpr hBA
  have hfac_pos : 0 < (1 - c ^ 2) * (A + B) - 2 * c * W := by
    have hWB : W ≤ (1 - c) * B := by
      dsimp only [B]
      rw [mul_add, mul_div_cancel₀ _ h1mc.ne']
      exact le_add_of_nonneg_left (mul_nonneg h1mc.le (div_nonneg (ha 0) hs_pos.le))
    have hB_ge : (1 + c) * W ≤ (1 - c ^ 2) * B := by
      calc (1 + c) * W ≤ (1 + c) * ((1 - c) * B) :=
            mul_le_mul_of_nonneg_left hWB (by linarith)
        _ = (1 - c ^ 2) * B := by ring
    have h2c : 2 * c * W ≤ (1 + c) * W :=
      mul_le_mul_of_nonneg_right (by linarith) hW0
    have hA_pos : 0 < (1 - c ^ 2) * A := mul_pos h1mc2 (hB0.trans_lt hBA)
    linarith
  have hprod : (A - B) * ((1 - c ^ 2) * (A + B) - 2 * c * W) =
      ((1 - c ^ 2) * A ^ 2 - 2 * c * W * A - (a 0 ^ 2 + W ^ 2)) -
        ((1 - c ^ 2) * B ^ 2 - 2 * c * W * B - (a 0 ^ 2 + W ^ 2)) := by ring
  have hpos : 0 < (A - B) * ((1 - c ^ 2) * (A + B) - 2 * c * W) := mul_pos hdiff_pos hfac_pos
  linarith [hquad_A, hquad_B, hprod, hpos]

section ContractionCoefficients

/-- Coupled contraction coefficient `λ_v = λ + λ³ L_max α_max (1 + r_α) γ`. -/
noncomputable def dqnLamV (lam Lmax αmax rα γ : ℝ) : ℝ :=
  lam + lam ^ 3 * Lmax * αmax * (1 + rα) * γ

theorem dqnLamV_def (lam Lmax αmax rα γ : ℝ) :
    dqnLamV lam Lmax αmax rα γ = lam + lam ^ 3 * Lmax * αmax * (1 + rα) * γ := (rfl)

/-- Coupling coefficient `ρ_{xv} = λ² α_max (1 + r_α) γ / (1 - λ)`. -/
noncomputable def dqnRhoXV (lam αmax rα γ : ℝ) : ℝ :=
  lam ^ 2 * αmax * (1 + rα) * γ / (1 - lam)

theorem dqnRhoXV_def (lam αmax rα γ : ℝ) :
    dqnRhoXV lam αmax rα γ = lam ^ 2 * αmax * (1 + rα) * γ / (1 - lam) := (rfl)

/-- Coupling coefficient `ρ_{vx} = λ L_max (1 + λ) / (1 - λ_v)`. -/
noncomputable def dqnRhoVX (lam Lmax αmax rα γ : ℝ) : ℝ :=
  lam * Lmax * (1 + lam) / (1 - dqnLamV lam Lmax αmax rα γ)

theorem dqnRhoVX_def (lam Lmax αmax rα γ : ℝ) :
    dqnRhoVX lam Lmax αmax rα γ =
      lam * Lmax * (1 + lam) / (1 - dqnLamV lam Lmax αmax rα γ) := (rfl)

/-- Progress-to-`X` coefficient `ρ_{xr} = (λ r_α + λ² α_max (1 + r_α) γ) / (1 - λ)`. -/
noncomputable def dqnRhoXR (lam αmax rα γ : ℝ) : ℝ :=
  (lam * rα + lam ^ 2 * αmax * (1 + rα) * γ) / (1 - lam)

theorem dqnRhoXR_def (lam αmax rα γ : ℝ) :
    dqnRhoXR lam αmax rα γ =
      (lam * rα + lam ^ 2 * αmax * (1 + rα) * γ) / (1 - lam) := (rfl)

/-- Progress-to-`V` coefficient
`ρ_{vr} = (λ³ L_max α_max (1 + r_α) γ + λ L_max (1 + λ r_α)) / (1 - λ_v)`. -/
noncomputable def dqnRhoVR (lam Lmax αmax rα γ : ℝ) : ℝ :=
  (lam ^ 3 * Lmax * αmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα)) /
    (1 - dqnLamV lam Lmax αmax rα γ)

theorem dqnRhoVR_def (lam Lmax αmax rα γ : ℝ) :
    dqnRhoVR lam Lmax αmax rα γ =
      (lam ^ 3 * Lmax * αmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα)) /
        (1 - dqnLamV lam Lmax αmax rα γ) := (rfl)

/-- Decoupling denominator `η = 1 - ρ_{vx} ρ_{xv}`. -/
noncomputable def dqnEta (lam Lmax αmax rα γ : ℝ) : ℝ :=
  1 - dqnRhoVX lam Lmax αmax rα γ * dqnRhoXV lam αmax rα γ

theorem dqnEta_def (lam Lmax αmax rα γ : ℝ) :
    dqnEta lam Lmax αmax rα γ =
      1 - dqnRhoVX lam Lmax αmax rα γ * dqnRhoXV lam αmax rα γ := (rfl)

/-- Initial offset `ε_x` for the cumulative `X^{(k)}` bound. -/
noncomputable def dqnEpsX (lam αmax rα γ x0Norm g0Norm : ℝ) : ℝ :=
  x0Norm / Real.sqrt (1 - lam) + dqnRhoXV lam αmax rα γ * g0Norm

theorem dqnEpsX_def (lam αmax rα γ x0Norm g0Norm : ℝ) :
    dqnEpsX lam αmax rα γ x0Norm g0Norm =
      x0Norm / Real.sqrt (1 - lam) + dqnRhoXV lam αmax rα γ * g0Norm := (rfl)

/-- Initial offset `ε_v` for the cumulative `V^{(k)}` bound. -/
noncomputable def dqnEpsV (lam Lmax αmax rα γ v0Norm g0Norm : ℝ) : ℝ :=
  v0Norm / Real.sqrt (1 - dqnLamV lam Lmax αmax rα γ) +
    (lam ^ 3 * Lmax * αmax * (1 + rα) * γ / (1 - dqnLamV lam Lmax αmax rα γ)) * g0Norm

theorem dqnEpsV_def (lam Lmax αmax rα γ v0Norm g0Norm : ℝ) :
    dqnEpsV lam Lmax αmax rα γ v0Norm g0Norm =
      v0Norm / Real.sqrt (1 - dqnLamV lam Lmax αmax rα γ) +
        (lam ^ 3 * Lmax * αmax * (1 + rα) * γ /
          (1 - dqnLamV lam Lmax αmax rα γ)) * g0Norm := (rfl)

/-- Decoupled `R^{(k)}` coefficient `μ_{xr} = (ρ_{xr} + ρ_{xv} ρ_{vr}) / η`. -/
noncomputable def dqnMuXR (lam Lmax αmax rα γ : ℝ) : ℝ :=
  (dqnRhoXR lam αmax rα γ + dqnRhoXV lam αmax rα γ * dqnRhoVR lam Lmax αmax rα γ) /
    dqnEta lam Lmax αmax rα γ

theorem dqnMuXR_def (lam Lmax αmax rα γ : ℝ) :
    dqnMuXR lam Lmax αmax rα γ =
      (dqnRhoXR lam αmax rα γ + dqnRhoXV lam αmax rα γ * dqnRhoVR lam Lmax αmax rα γ) /
        dqnEta lam Lmax αmax rα γ := (rfl)

/-- Decoupled constant term `μ_{xc} = (ρ_{xv} ε_v + ε_x) / η`. -/
noncomputable def dqnMuXC (lam Lmax αmax rα γ x0Norm v0Norm g0Norm : ℝ) : ℝ :=
  (dqnRhoXV lam αmax rα γ * dqnEpsV lam Lmax αmax rα γ v0Norm g0Norm +
      dqnEpsX lam αmax rα γ x0Norm g0Norm) /
    dqnEta lam Lmax αmax rα γ

theorem dqnMuXC_def (lam Lmax αmax rα γ x0Norm v0Norm g0Norm : ℝ) :
    dqnMuXC lam Lmax αmax rα γ x0Norm v0Norm g0Norm =
      (dqnRhoXV lam αmax rα γ * dqnEpsV lam Lmax αmax rα γ v0Norm g0Norm +
          dqnEpsX lam αmax rα γ x0Norm g0Norm) /
        dqnEta lam Lmax αmax rα γ := (rfl)

/-- Decoupled `R^{(k)}` coefficient `θ_{vr} = (ρ_{vx} ρ_{xr} + ρ_{vr}) / η`. -/
noncomputable def dqnThetaVR (lam Lmax αmax rα γ : ℝ) : ℝ :=
  (dqnRhoVX lam Lmax αmax rα γ * dqnRhoXR lam αmax rα γ + dqnRhoVR lam Lmax αmax rα γ) /
    dqnEta lam Lmax αmax rα γ

theorem dqnThetaVR_def (lam Lmax αmax rα γ : ℝ) :
    dqnThetaVR lam Lmax αmax rα γ =
      (dqnRhoVX lam Lmax αmax rα γ * dqnRhoXR lam αmax rα γ + dqnRhoVR lam Lmax αmax rα γ) /
        dqnEta lam Lmax αmax rα γ := (rfl)

/-- Decoupled constant term `θ_{vc} = (ρ_{vx} ε_x + ε_v) / η`. -/
noncomputable def dqnThetaVC (lam Lmax αmax rα γ x0Norm v0Norm g0Norm : ℝ) : ℝ :=
  (dqnRhoVX lam Lmax αmax rα γ * dqnEpsX lam αmax rα γ x0Norm g0Norm +
      dqnEpsV lam Lmax αmax rα γ v0Norm g0Norm) /
    dqnEta lam Lmax αmax rα γ

theorem dqnThetaVC_def (lam Lmax αmax rα γ x0Norm v0Norm g0Norm : ℝ) :
    dqnThetaVC lam Lmax αmax rα γ x0Norm v0Norm g0Norm =
      (dqnRhoVX lam Lmax αmax rα γ * dqnEpsX lam αmax rα γ x0Norm g0Norm +
          dqnEpsV lam Lmax αmax rα γ v0Norm g0Norm) /
        dqnEta lam Lmax αmax rα γ := (rfl)

end ContractionCoefficients

end CumulativeBounds

end

end Papers.arxiv_2402_06778
