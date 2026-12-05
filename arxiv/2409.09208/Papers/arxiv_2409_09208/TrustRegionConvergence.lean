

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09208.LocalReduction

import Mathlib.Data.Nat.Nth

/-!
# Global Stationarity Convergence of Trust-Region Funnel-SQP (`arXiv:2409.09208`)

Formalizes Section 5.2 (Global Convergence to First-Order Stationary Points, Theorem 2) of David
Kiessling, Sven Leyffer, and Charlie Vanaret, *A Unified Funnel Restoration SQP Algorithm*
(`arXiv:2409.09208`), with all documented errata repaired:

1. **Funnel-SQP trust-region upper cap & forced `f`-step** (`05-convergence.tex:284-301`):
   `trUpperCap` guarding zero dimensions (`m = 0 ∨ n = 0`), radius interval localization
   `exists_mem_Icc_of_contraction_ge_half` (`1 / 2 ≤ γ₁ ≤ γ₂ < 1`), predicted reduction
   monotonicity `funnelPredObjRed_le_of_isTRQPPrimalOpt`, and the local inner-loop analysis
   `local_mfcq_non_kkt_forced_f_step` near feasible MFCQ non-KKT points.
2. **Abnormal Fritz-John & unconstrained-Hessian KKT bridges**:
   `exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ` proving that every feasible point
   failing MFCQ is a normalized Fritz-John point with `ρ = 0`, and
   `isNCOKKT_of_zero_solves_trqp_general` symmetrizing `W₁` for Outcome (2).
3. **Outer Algorithm 3 specification & global convergence** (`04:71-184`, `05:264-303`):
   `IsTROuterStep`, invariants `trOuterStep_invariants`, Outcome (1) restoration failure analysis
   `tr_funnel_sqp_restoration_failure_limit`, Case (3a)/(3b) infinite-run convergence
   `tr_funnel_sqp_infinite_run_convergence`, and the full three-outcome Theorem 2
   `tr_funnel_sqp_global_convergence`.

## Main declarations

- `Optimization.trUpperCap`, `Optimization.trUpperCap_pos`, `Optimization.trUpperCap_le_kappa`,
  `Optimization.mn_mul_trUpperCap_sq_mul_le`, `Optimization.tendsto_trUpperCap_zero`.
- `Optimization.funnelPredObjRed_le_of_isTRQPPrimalOpt`,
  `Optimization.exists_mem_Icc_of_contraction_ge_half`,
  `Optimization.exists_radius_in_interval_or_initial`,
  `Optimization.local_mfcq_non_kkt_forced_f_step`.
- `Optimization.exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ`,
  `Optimization.isNCOKKT_of_zero_solves_trqp_general`.
- `Optimization.IsTROuterStep`, `Optimization.trOuterStep_invariants`,
  `Optimization.tr_funnel_sqp_restoration_failure_limit`,
  `Optimization.tr_funnel_sqp_infinite_run_convergence`,
  `Optimization.tr_funnel_sqp_global_convergence`.

## Source correspondence

- `05-convergence.tex`: Section 5.2 Theorem 2 (lines 264–303),
  Fritz-John remark (line 98).
- `03-unified-abstraction.tex`: Restoration globalization
  (lines 112–115).
- `04-funnel-sqp-algorithm.tex`: Algorithm 3 (lines 71–112) and
  Algorithm 5 (lines 162–184).

## Formalization notes

Repairs documented gaps in `05-convergence.tex:264-303`: adds `0 < ΔCirc` (minimum initial outer
trust-region radius, cf. `exists_tr_zero_radius_stalls_at_non_kkt_fin1`), inner trust-region
contraction lower bound `1 / 2 ≤ γ₁ ≤ γ₂ < 1`
(cf. `exists_tr_interval_skip_of_contraction_lt_half`), uniform model-Hessian bound
`∀ x ∈ X, ‖W₁ x‖ ≤ M_W`, `0 < σ < 1`, and `0 < δ`; notes the filter notation slip `h_{\max}^{(k)}`
on `05:285` for funnel width `τ^{(k)}` (`05:298`).
-/

@[expose] public section

open Filter Matrix Metric Optimization Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2409_09208

section InternalHelpers

private lemma ncoInfeasibility_eq_funnelViolation {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ncoInfeasibility c x = funnelViolation (fun j y ↦ c y j) x := by
  rw [ncoInfeasibility_def, l1VecNorm_def, ← funnelViolation_apply (fun j y ↦ c y j) x]

private lemma continuousOn_ncoInfeasibility {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M) :
    ContinuousOn (ncoInfeasibility c) X := by
  have hfun : ncoInfeasibility c = funnelViolation (fun j y ↦ c y j) :=
    funext (ncoInfeasibility_eq_funnelViolation c)
  rw [hfun]
  exact continuousOn_funnelViolation fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hA.continuousOn_con

private lemma isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  have heq : nonnegOrthant n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp [mem_nonnegOrthant_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma qpObj_eq_neg_funnelPredObjRed {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    qpObj W (∇ f x).ofLp d.ofLp = -funnelPredObjRed f W x d := by
  rw [qpObj_def, funnelPredObjRed_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial]; ring

private lemma tendsto_sub_succ_zero_of_antitone_tail_bdd {a : ℕ → ℝ} {B : ℝ} {kBar : ℕ}
    (hbdd : ∀ k, B ≤ a k) (hant : ∀ k ≥ kBar, a (k + 1) ≤ a k) :
    Filter.Tendsto (fun k ↦ a k - a (k + 1)) Filter.atTop (nhds 0) := by
  let b : ℕ → ℝ := fun r ↦ a (r + kBar)
  have hb_ant : Antitone b := antitone_nat_of_succ_le fun r ↦ by
    simpa only [b, Nat.add_right_comm] using hant (r + kBar) (by omega)
  have hb_bdd : BddBelow (Set.range b) := ⟨B, by rintro _ ⟨r, rfl⟩; exact hbdd (r + kBar)⟩
  have hlim_b : Filter.Tendsto b Filter.atTop (nhds (⨅ r, b r)) :=
    tendsto_atTop_ciInf hb_ant hb_bdd
  have hlim_a : Filter.Tendsto a Filter.atTop (nhds (⨅ r, b r)) :=
    (tendsto_add_atTop_iff_nat kBar).1 hlim_b
  have hlim_succ : Filter.Tendsto (fun k ↦ a (k + 1)) Filter.atTop (nhds (⨅ r, b r)) :=
    (tendsto_add_atTop_iff_nat 1).2 hlim_a
  simpa using hlim_a.sub hlim_succ

end InternalHelpers

/-! ### 1. Funnel Upper Cap, Radius Localization, and Local Forced `f`-Step -/

section LocalForcedFStep

/-- Quadratic funnel-acceptability radius upper bound `min (√(2 * β * τ / (m * n * M_loc))) κ`,
guarded to return `κ` when `m = 0 ∨ n = 0` (where quadratic infeasibility error vanishes). -/
noncomputable def trUpperCap (m n : ℕ) (β τ M_loc κ : ℝ) : ℝ :=
  if m = 0 ∨ n = 0 then κ else min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ

theorem trUpperCap_def (m n : ℕ) (β τ M_loc κ : ℝ) :
    trUpperCap m n β τ M_loc κ =
      if m = 0 ∨ n = 0 then κ
      else min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ := rfl

@[simp, grind =]
theorem trUpperCap_apply (m n : ℕ) (β τ M_loc κ : ℝ) :
    trUpperCap m n β τ M_loc κ =
      if m = 0 ∨ n = 0 then κ
      else min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ := rfl

/-- Positivity of `Optimization.trUpperCap` for positive parameters. -/
theorem trUpperCap_pos {m n : ℕ} {β τ M_loc κ : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (hM : 0 < M_loc) (hκ : 0 < κ) : 0 < trUpperCap m n β τ M_loc κ := by
  rw [trUpperCap_apply]
  split_ifs with h
  · exact hκ
  · push Not at h
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.1)
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.2)
    exact lt_min (Real.sqrt_pos.2 (div_pos (by positivity) (by positivity))) hκ

/-- Upper bound `trUpperCap m n β τ M_loc κ ≤ κ`. -/
theorem trUpperCap_le_kappa (m n : ℕ) (β τ M_loc κ : ℝ) :
    trUpperCap m n β τ M_loc κ ≤ κ := by
  rw [trUpperCap_apply]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- Quadratic constraint-tail bound `(m : ℝ) * (n : ℝ) * U ^ 2 * M_loc ≤ 2 * β * τ` for
`U = trUpperCap m n β τ M_loc κ` when `0 ≤ κ`. -/
theorem mn_mul_trUpperCap_sq_mul_le (m n : ℕ) {β τ M_loc κ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hM : 0 < M_loc) (hκ : 0 ≤ κ) :
    (m : ℝ) * (n : ℝ) * (trUpperCap m n β τ M_loc κ) ^ 2 * M_loc ≤ 2 * β * τ := by
  rw [trUpperCap_apply]
  split_ifs with h
  · rcases h with rfl | rfl
    · simp only [CharP.cast_eq_zero, zero_mul]
      positivity
    · simp only [CharP.cast_eq_zero, mul_zero, zero_mul]
      positivity
  · push Not at h
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.1)
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.2)
    have hdenom : 0 < (m : ℝ) * (n : ℝ) * M_loc := by positivity
    have hnn : 0 ≤ min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ :=
      le_min (Real.sqrt_nonneg _) hκ
    have hsq : (min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ) ^ 2 ≤
        2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc) := by
      have h1 := pow_le_pow_left₀ hnn
        (min_le_left (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ) 2
      rwa [Real.sq_sqrt (div_nonneg (by positivity) hdenom.le)] at h1
    calc (m : ℝ) * (n : ℝ) *
          (min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ) ^ 2 * M_loc
        = (min (Real.sqrt (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc))) κ) ^ 2 *
            ((m : ℝ) * (n : ℝ) * M_loc) := by ring
      _ ≤ (2 * β * τ / ((m : ℝ) * (n : ℝ) * M_loc)) * ((m : ℝ) * (n : ℝ) * M_loc) :=
          mul_le_mul_of_nonneg_right hsq hdenom.le
      _ = 2 * β * τ := div_mul_cancel₀ _ hdenom.ne'

/-- When `0 < m`, `0 < n`, `0 ≤ κ`, and `τ k → 0`, `trUpperCap m n β (τ k) M_loc κ → 0`. -/
theorem tendsto_trUpperCap_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {β M_loc κ : ℝ}
    {τ : ℕ → ℝ} (hκ : 0 ≤ κ)
    (hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ trUpperCap m n β (τ k) M_loc κ) Filter.atTop (nhds 0) := by
  have heq : (fun k ↦ trUpperCap m n β (τ k) M_loc κ) =
      fun k ↦ min (Real.sqrt (2 * β * τ k / ((m : ℝ) * (n : ℝ) * M_loc))) κ := by
    ext k; rw [trUpperCap_apply]; simp [hm.ne', hn.ne']
  rw [heq]
  have hrad : Filter.Tendsto (fun k ↦ Real.sqrt (2 * β * τ k / ((m : ℝ) * (n : ℝ) * M_loc)))
      Filter.atTop (nhds 0) := by
    have harg : Filter.Tendsto (fun k ↦ 2 * β * τ k / ((m : ℝ) * (n : ℝ) * M_loc))
        Filter.atTop (nhds 0) := by
      simpa using (hτ_lim.const_mul (2 * β)).div_const ((m : ℝ) * (n : ℝ) * M_loc)
    have hcomp :
        (fun k ↦ Real.sqrt (2 * β * τ k / ((m : ℝ) * (n : ℝ) * M_loc))) =
          Real.sqrt ∘ (fun k ↦ 2 * β * τ k / ((m : ℝ) * (n : ℝ) * M_loc)) := rfl
    rw [hcomp]
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp harg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrad
    (fun k ↦ le_min (Real.sqrt_nonneg _) hκ) (fun k ↦ min_le_left _ _)

/-- Any primal `(TR-QP)` minimizer `d` at radius `Δ₂ ≥ Δ₁` achieves at least the predicted
objective reduction of every `(TR-QP)`-feasible direction `d₀` at radius `Δ₁`. -/
theorem funnelPredObjRed_le_of_isTRQPPrimalOpt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d₀ d : EuclideanSpace ℝ (Fin n)} {Δ₁ Δ₂ : ℝ}
    (hΔ : Δ₁ ≤ Δ₂) (hd₀ : IsTRQPFeasible c x Δ₁ d₀) (hd : IsTRQPPrimalOpt f c W x Δ₂ d) :
    funnelPredObjRed f W x d₀ ≤ funnelPredObjRed f W x d := by
  have hd₀' : IsTRQPFeasible c x Δ₂ d₀ :=
    (mem_trqpFeasibleSet_iff c x Δ₂ d₀).1 (trqpFeasibleSet_mono c x hΔ hd₀)
  have hle := hd.le_of_feasible hd₀'
  rw [qpObj_eq_neg_funnelPredObjRed, qpObj_eq_neg_funnelPredObjRed] at hle
  linarith

/-- Radius interval landing: if `1 / 2 ≤ γ₁ ≤ γ₂ < 1`, `0 < U < Δ 0`, and
`γ₁ * Δ j ≤ Δ (j + 1) ≤ γ₂ * Δ j` for all `j`, then some index `lStar` lands in `[U / 2, U]`. -/
theorem exists_mem_Icc_of_contraction_ge_half {Δ : ℕ → ℝ} {U γ₁ γ₂ : ℝ}
    (hU : 0 < U) (hU0 : U < Δ 0) (hγ₁ : 1 / 2 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (hstep : ∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j) :
    ∃ lStar : ℕ, U / 2 ≤ Δ lStar ∧ Δ lStar ≤ U := by
  classical
  have hγ₁_pos : 0 < γ₁ := lt_of_lt_of_le (by norm_num) hγ₁
  have hΔ_pos : ∀ j : ℕ, 0 < Δ j := fun j ↦ by
    induction j with
    | zero => exact hU.trans hU0
    | succ j ih => exact lt_of_lt_of_le (mul_pos hγ₁_pos ih) (hstep j).1
  have hΔ_lim : Filter.Tendsto Δ Filter.atTop (nhds 0) :=
    tendsto_zero_of_radius_contraction (hγ₁_pos.le.trans hγ₁₂) hγ₂
      (fun j ↦ (hΔ_pos j).le) (fun j ↦ (hstep j).2)
  have hex : ∃ j : ℕ, Δ j ≤ U := ((hΔ_lim.eventually (gt_mem_nhds hU)).mono fun _ h ↦ h.le).exists
  let lStar := Nat.find hex
  have hl_pos : lStar ≠ 0 := by
    intro h0
    have hle0 : Δ 0 ≤ U := h0 ▸ Nat.find_spec hex
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos
  have hk_gt : U < Δ k := lt_of_not_ge (Nat.find_min hex (by omega))
  refine ⟨lStar, ?_, Nat.find_spec hex⟩
  have h1 : (1 / 2 : ℝ) * U ≤ (1 / 2 : ℝ) * Δ k := by linarith
  have h2 : (1 / 2 : ℝ) * Δ k ≤ γ₁ * Δ k := mul_le_mul_of_nonneg_right hγ₁ (hΔ_pos k).le
  have h3 : γ₁ * Δ k ≤ Δ (k + 1) := (hstep k).1
  rw [hk]
  linarith

/-- Combined initial-or-contracted radius guarantee for `Δ' := min (U / 2) ΔCirc` when
`ΔCirc ≤ Δ 0` and `1 / 2 ≤ γ₁ ≤ γ₂ < 1`. -/
theorem exists_radius_in_interval_or_initial {Δ : ℕ → ℝ} {U ΔCirc γ₁ γ₂ : ℝ}
    (hU : 0 < U) (hΔ0 : ΔCirc ≤ Δ 0)
    (hγ₁ : 1 / 2 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (hstep : ∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j) :
    ∃ lStar : ℕ, min (U / 2) ΔCirc ≤ Δ lStar ∧ Δ lStar ≤ U := by
  by_cases hU0 : U < Δ 0
  · obtain ⟨lStar, hl1, hl2⟩ :=
      exists_mem_Icc_of_contraction_ge_half hU hU0 hγ₁ hγ₁₂ hγ₂ hstep
    exact ⟨lStar, (min_le_left _ _).trans hl1, hl2⟩
  · exact ⟨0, (min_le_right _ _).trans hΔ0, not_lt.1 hU0⟩

/-- Core inner-loop exclusion and lower bound near a feasible MFCQ non-KKT point: given local
`(TR-QP)` reduction and feasibility bounds around `x ∈ N₀ ∩ X ∩ nonnegOrthant n`, if
`Δ' := min (U / 2) ΔCirc` satisfies `μ * h(x) ≤ Δ' ≤ U ≤ κ`, `(m * n) * U^2 * M_loc ≤ 2 * β * τ`,
and `3 * δ * h(x) ≤ μ * ε`, then:
1. There is an inner index `lStar` where `Δ lStar ∈ [Δ', U]`, `(TR-QP)` is feasible, and every
   primal optimum satisfies switching and funnel `f`-step acceptance.
2. Any inner stopping index `l` whose predecessors rejected `funnelOptimalityAccepted` satisfies
   `(TR-QP)` feasibility, rules out `d = 0` and `h`-steps (`funnelSwitching` always holds), and
   delivers `Δf ≥ (1 / 3) * σ * ε * Δ'` whenever accepted. -/
theorem local_mfcq_non_kkt_forced_f_step {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X N₀ : Set (EuclideanSpace ℝ (Fin n))}
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {ε μ κ M_loc β δ σ τ ΔCirc γ₁ γ₂ U : ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℕ → ℝ}
    (hbounds : ∀ y ∈ N₀ ∩ X, y ∈ nonnegOrthant n →
      ∀ r : ℝ, μ * ncoInfeasibility c y ≤ r → r ≤ κ →
        (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c y r d₀ ∧
          (1 / 3 : ℝ) * r * ε ≤ funnelPredObjRed f (W₁ y) y d₀) ∧
        ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c y r d →
          ncoInfeasibility c (y + d) ≤ (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * r ^ 2 ∧
          ((1 / 3 : ℝ) * r * ε ≤ funnelPredObjRed f (W₁ y) y d →
            σ * funnelPredObjRed f (W₁ y) y d ≤ funnelActualObjRed f y d ∧
            r * σ * ncoInfeasibility c (y + d) ≤ funnelActualObjRed f y d))
    (hxNX : x ∈ N₀ ∩ X) (hx_orth : x ∈ nonnegOrthant n)
    (hε : 0 < ε) (hM_nn : 0 ≤ M_loc)
    (hβ₁ : β ≤ 1) (hσ₀ : 0 < σ) (hτ : 0 < τ)
    (hΔCirc : 0 < ΔCirc) (hΔ0 : ΔCirc ≤ Δ 0)
    (hγ₁ : 1 / 2 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (hstep : ∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j)
    (hU_pos : 0 < U) (hU_κ : U ≤ κ)
    (hU_fun : (m : ℝ) * (n : ℝ) * U ^ 2 * M_loc ≤ 2 * β * τ)
    (hμ_le : μ * ncoInfeasibility c x ≤ min (U / 2) ΔCirc)
    (hδ_le : 3 * δ * ncoInfeasibility c x ≤ μ * ε) :
    (∃ lStar : ℕ, min (U / 2) ΔCirc ≤ Δ lStar ∧ Δ lStar ≤ U ∧
      (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ lStar) d₀) ∧
      ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ lStar) d →
        funnelSwitching δ (funnelPredObjRed f (W₁ x) x d) (ncoInfeasibility c x) ∧
        funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
          (ncoInfeasibility c (x + d)) (funnelPredObjRed f (W₁ x) x d)
          (funnelActualObjRed f x d)) ∧
    (∀ l : ℕ,
      (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ j) d' ∧
        ¬ funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
            (ncoInfeasibility c (x + d')) (funnelPredObjRed f (W₁ x) x d')
            (funnelActualObjRed f x d')) →
      (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x (Δ l) d₀ ∧
        (1 / 3 : ℝ) * min (U / 2) ΔCirc * ε ≤ funnelPredObjRed f (W₁ x) x d₀) ∧
      ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ l) d →
        d ≠ 0 ∧
        funnelSwitching δ (funnelPredObjRed f (W₁ x) x d) (ncoInfeasibility c x) ∧
        (funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
            (ncoInfeasibility c (x + d)) (funnelPredObjRed f (W₁ x) x d)
            (funnelActualObjRed f x d) →
          (1 / 3 : ℝ) * σ * ε * min (U / 2) ΔCirc ≤ funnelActualObjRed f x d)) := by
  let Δ' : ℝ := min (U / 2) ΔCirc
  have hΔ'_pos : 0 < Δ' := lt_min (half_pos hU_pos) hΔCirc
  have hΔ_ant : Antitone Δ := antitone_nat_of_succ_le fun j ↦ by
    have hΔj_pos : 0 < Δ j := by
      induction j with
      | zero => exact hΔCirc.trans_le hΔ0
      | succ j ih =>
        exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by norm_num) hγ₁) ih) (hstep j).1
    exact (hstep j).2.trans (mul_le_of_le_one_left hΔj_pos.le hγ₂.le)
  obtain ⟨lStar, hl_lb, hl_ub⟩ :=
    exists_radius_in_interval_or_initial hU_pos hΔ0 hγ₁ hγ₁₂ hγ₂ hstep
  have hl_μ : μ * ncoInfeasibility c x ≤ Δ lStar := hμ_le.trans hl_lb
  have hl_κ : Δ lStar ≤ κ := hl_ub.trans hU_κ
  obtain ⟨⟨d₀, hd₀_feas, hd₀_pred⟩, hlocal⟩ := hbounds x hxNX hx_orth (Δ lStar) hl_μ hl_κ
  have hlStar_pos : 0 < Δ lStar := hΔ'_pos.trans_le hl_lb
  have hpred_sw_lb : δ * (ncoInfeasibility c x) ^ 2 ≤ (1 / 3 : ℝ) * Δ' * ε := by
    have hh_nn : 0 ≤ ncoInfeasibility c x := ncoInfeasibility_nonneg c x
    calc δ * (ncoInfeasibility c x) ^ 2
        = (1 / 3 : ℝ) * ((3 * δ * ncoInfeasibility c x) * ncoInfeasibility c x) := by ring
      _ ≤ (1 / 3 : ℝ) * ((μ * ε) * ncoInfeasibility c x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le hh_nn) (by norm_num)
      _ = (1 / 3 : ℝ) * (μ * ncoInfeasibility c x) * ε := by ring
      _ ≤ (1 / 3 : ℝ) * Δ' * ε :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le (by norm_num)) hε.le
  have hlStar_acc :
      (∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ lStar) d₀) ∧
      ∀ d : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c (W₁ x) x (Δ lStar) d →
        funnelSwitching δ (funnelPredObjRed f (W₁ x) x d) (ncoInfeasibility c x) ∧
        funnelOptimalityAccepted β δ σ τ (ncoInfeasibility c x)
          (ncoInfeasibility c (x + d)) (funnelPredObjRed f (W₁ x) x d)
          (funnelActualObjRed f x d) := by
    refine ⟨exists_isTRQPPrimalOpt f c (W₁ x) x (Δ lStar) ⟨d₀, hd₀_feas⟩, fun d hd_opt ↦ ?_⟩
    have hpred_d : (1 / 3 : ℝ) * Δ lStar * ε ≤ funnelPredObjRed f (W₁ x) x d :=
      hd₀_pred.trans (funnelPredObjRed_le_of_isTRQPPrimalOpt le_rfl hd₀_feas hd_opt)
    obtain ⟨hinf_d, harm_fn⟩ := hlocal d hd_opt.feasible
    obtain ⟨harm, _⟩ := harm_fn hpred_d
    have hsw : funnelSwitching δ (funnelPredObjRed f (W₁ x) x d) (ncoInfeasibility c x) := by
      rw [funnelSwitching_iff]
      have h1 : (1 / 3 : ℝ) * Δ' * ε ≤ (1 / 3 : ℝ) * Δ lStar * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_lb (by norm_num)) hε.le
      exact hpred_sw_lb.trans (h1.trans hpred_d)
    have hfun_beta : ncoInfeasibility c (x + d) ≤ β * τ := by
      have hsq : (Δ lStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hlStar_pos.le hl_ub 2
      have hmn : (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * M_loc * (Δ lStar) ^ 2 ≤
          (1 / 2 : ℝ) * ((m : ℝ) * (n : ℝ) * U ^ 2 * M_loc) := by
        have : (m : ℝ) * (n : ℝ) * M_loc * (Δ lStar) ^ 2 ≤
            (m : ℝ) * (n : ℝ) * M_loc * U ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
      linarith
    exact ⟨hsw, funnelOptimalityAccepted_f_step
      (hfun_beta.trans (mul_le_of_le_one_left hτ.le hβ₁)) hsw harm⟩
  refine ⟨⟨lStar, hl_lb, hl_ub, hlStar_acc⟩, fun l hl_prev ↦ ?_⟩
  have hl_le : l ≤ lStar := by
    by_contra hlt
    push Not at hlt
    obtain ⟨d', hd', hnot⟩ := hl_prev lStar hlt
    exact hnot (hlStar_acc.2 d' hd').2
  have hΔ_le : Δ lStar ≤ Δ l := hΔ_ant hl_le
  have hd₀_feas_l : IsTRQPFeasible c x (Δ l) d₀ :=
    (mem_trqpFeasibleSet_iff c x (Δ l) d₀).1 (trqpFeasibleSet_mono c x hΔ_le hd₀_feas)
  have hd₀_pred_l : (1 / 3 : ℝ) * Δ' * ε ≤ funnelPredObjRed f (W₁ x) x d₀ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl_lb (by norm_num)) hε.le).trans
      hd₀_pred
  refine ⟨⟨d₀, hd₀_feas_l, hd₀_pred_l⟩, fun d hd_opt ↦ ?_⟩
  have hpred_d : (1 / 3 : ℝ) * Δ' * ε ≤ funnelPredObjRed f (W₁ x) x d :=
    hd₀_pred_l.trans (funnelPredObjRed_le_of_isTRQPPrimalOpt le_rfl hd₀_feas_l hd_opt)
  have hd_ne : d ≠ 0 := by
    intro h0
    have hzero : funnelPredObjRed f (W₁ x) x d = 0 := by rw [h0, funnelPredObjRed_zero]
    linarith [show (0 : ℝ) < (1 / 3 : ℝ) * Δ' * ε by positivity]
  have hsw : funnelSwitching δ (funnelPredObjRed f (W₁ x) x d) (ncoInfeasibility c x) := by
    rw [funnelSwitching_iff]; exact hpred_sw_lb.trans hpred_d
  refine ⟨hd_ne, hsw, fun hacc ↦ ?_⟩
  rw [funnelOptimalityAccepted_iff] at hacc
  rcases hacc.2 with ⟨_, harm⟩ | ⟨hnosw, _⟩
  · have hmul := mul_le_mul_of_nonneg_left hpred_d hσ₀.le
    linarith [show σ * ((1 / 3 : ℝ) * Δ' * ε) = (1 / 3 : ℝ) * σ * ε * Δ' by ring]
  · exact absurd ((funnelSwitching_iff _ _ _).1 hsw) (not_le.2 hnosw)

end LocalForcedFStep

/-! ### 2. Fritz-John at MFCQ Failure and Generalized `d = 0` KKT Bridge -/

section FritzJohnAndKKT

private lemma exists_nonneg_combo_eq_zero_of_not_exists_pos_tangent {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hno : ¬ ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ (∀ i : Fin n, x i = 0 → 0 < d i)) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin n, 0 ≤ mu i) ∧ hadamardProd x mu = 0 ∧
      0 < l1VecNorm lam + l1VecNorm mu ∧
      (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu = 0 := by
  classical
  have hno' : ∀ d : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) → (∀ i : Fin n, x i = 0 → 0 ≤ d i) →
      ∃ i₀ : Fin n, x i₀ = 0 ∧ d i₀ = 0 := fun d hd_lin hd_nn ↦ by
    by_contra hall
    push Not at hall
    exact hno ⟨d, hd_lin, fun i hi ↦ lt_of_le_of_ne (hd_nn i hi) (Ne.symm (hall i hi))⟩
  have hex_i0 : ∃ i₀ : Fin n, x i₀ = 0 ∧ ∀ d : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) → (∀ i : Fin n, x i = 0 → 0 ≤ d i) →
      d i₀ = 0 := by
    by_contra hall
    push Not at hall
    have hfor : ∀ i : Fin n, ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ (∀ k : Fin n, x k = 0 → 0 ≤ d k) ∧
        (x i = 0 → 0 < d i) := fun i ↦ by
      by_cases hi : x i = 0
      · obtain ⟨d, hd_lin, hd_nn, hne⟩ := hall i hi
        exact ⟨d, hd_lin, hd_nn, fun _ ↦ lt_of_le_of_ne (hd_nn i hi) (Ne.symm hne)⟩
      · exact ⟨0, fun _ ↦ inner_zero_right _, fun _ _ ↦ le_rfl, fun h ↦ absurd h hi⟩
    choose ds hds_lin hds_nn hds_pos using hfor
    let dSum : EuclideanSpace ℝ (Fin n) := ∑ i : Fin n, ds i
    refine hno ⟨dSum, fun j ↦ ?_, fun k hk ↦ ?_⟩
    · simp [dSum, inner_sum, hds_lin _ j]
    · have hxk : 0 < ds k k := hds_pos k hk
      have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase k, ds i k :=
        Finset.sum_nonneg fun i _ ↦ hds_nn i k hk
      have hsplit : dSum k = ds k k + ∑ i ∈ Finset.univ.erase k, ds i k := by
        change (EuclideanSpace.proj (𝕜 := ℝ) k) (∑ i : Fin n, ds i) = _
        rw [map_sum]
        change ∑ i : Fin n, ds i k = ds k k + ∑ i ∈ Finset.univ.erase k, ds i k
        exact (Finset.add_sum_erase Finset.univ (fun i ↦ ds i k) (Finset.mem_univ k)).symm
      linarith
  obtain ⟨i₀, hxi₀, hi₀_zero⟩ := hex_i0
  let φ : (Fin m ⊕ Fin m) ⊕ Fin n → StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := Sum.elim
    (Sum.elim (fun j ↦ InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ c y j) x))
      (fun j ↦ -InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ c y j) x)))
    (fun i ↦ if x i = 0 then EuclideanSpace.proj (𝕜 := ℝ) i else 0)
  obtain ⟨coeff, hnn, hsum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg φ
    (-(EuclideanSpace.proj (𝕜 := ℝ) i₀)) fun d hd ↦ by
      have hd_lin : ∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0 := fun j ↦ by
        linarith [show 0 ≤ ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ from hd (Sum.inl (Sum.inl j)),
          show 0 ≤ -⟪∇ (fun y ↦ c y j) x, d⟫_ℝ from hd (Sum.inl (Sum.inr j))]
      have hd_nn : ∀ i : Fin n, x i = 0 → 0 ≤ d i := fun i hi ↦ by
        simpa [φ, hi] using hd (Sum.inr i)
      change 0 ≤ -(d i₀)
      rw [hi₀_zero d hd_lin hd_nn, neg_zero]
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ coeff (Sum.inl (Sum.inl j)) - coeff (Sum.inl (Sum.inr j))
  let mu : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (if i = i₀ then (1 : ℝ) else 0) +
      (if x i = 0 then coeff (Sum.inr i) else 0)
  have hmu_nn : ∀ i : Fin n, 0 ≤ mu i := fun i ↦ by
    dsimp only [mu]; split_ifs <;> linarith [hnn (Sum.inr i)]
  have hcomp : hadamardProd x mu = 0 := by
    rw [hadamardProd_eq_zero_iff]; intro i; dsimp only [mu]
    by_cases h1 : i = i₀
    · subst h1; simp [hxi₀]
    · by_cases h2 : x i = 0 <;> simp [h1, h2]
  have hsum_vec : (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu = 0 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [map_add, map_sum, map_zero]
    have hlam : ∑ j : Fin m, (InnerProductSpace.toDual ℝ _) (lam j • ∇ (fun y ↦ c y j) x) =
        (∑ j : Fin m, coeff (Sum.inl (Sum.inl j)) • φ (Sum.inl (Sum.inl j))) +
        (∑ j : Fin m, coeff (Sum.inl (Sum.inr j)) • φ (Sum.inl (Sum.inr j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext v; simp [φ, lam, sub_eq_add_neg]; ring
    have hmu : (InnerProductSpace.toDual ℝ _) mu =
        (EuclideanSpace.proj (𝕜 := ℝ) i₀) + ∑ i : Fin n, coeff (Sum.inr i) • φ (Sum.inr i) := by
      ext v
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, add_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, φ, Sum.elim_inr]
      have hphi : ∀ i : Fin n, coeff (Sum.inr i) *
          (if x i = 0 then EuclideanSpace.proj (𝕜 := ℝ) i else 0) v =
          coeff (Sum.inr i) * (if x i = 0 then v i else 0) := fun i ↦ by
        by_cases h2 : x i = 0 <;> simp [h2]
      simp only [hphi]
      have hsp : ∀ i : Fin n, v i * mu i =
          (if i = i₀ then v i₀ else 0) + coeff (Sum.inr i) * (if x i = 0 then v i else 0) :=
        fun i ↦ by
          dsimp only [mu]
          by_cases h1 : i = i₀
          · subst h1; simp [hxi₀]; ring
          · by_cases h2 : x i = 0
            · simp [h1, h2]; ring
            · simp [h1, h2]
      simp only [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hlam, hmu]
    ext v
    have hv := DFunLike.congr_fun hsum v
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hv
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, neg_apply, zero_apply] at hv ⊢
    linarith
  have hnorm_pos : 0 < l1VecNorm lam + l1VecNorm mu := by
    have h1 : 1 ≤ l1VecNorm mu := by
      rw [l1VecNorm_def]
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ abs_nonneg (mu i)) (Finset.mem_univ i₀))
      rw [abs_of_nonneg (hmu_nn i₀)]
      dsimp only [mu]; simp [hxi₀]; linarith [hnn (Sum.inr i₀)]
    linarith [l1VecNorm_nonneg lam]
  exact ⟨lam, mu, hmu_nn, hcomp, hnorm_pos, hsum_vec⟩

/-- Every `(NCO)`-feasible point failing MFCQ (`¬ IsNCOMFCQ c x`) admits normalized Fritz-John
multipliers `(0, λ, μ)` for any `f`. -/
theorem exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hfeas : IsNCOFeasible c x) (hnot : ¬ IsNCOMFCQ c x) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      IsNCOFritzJohn f c x 0 lam mu := by
  rw [isNCOMFCQ_iff] at hnot
  obtain ⟨lam₀, mu₀, hmu_nn, hcomp, hnorm_pos, hstat⟩ :
      ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
        (∀ i : Fin n, 0 ≤ mu i) ∧ hadamardProd x mu = 0 ∧
        0 < l1VecNorm lam + l1VecNorm mu ∧
        (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu = 0 := by
    by_cases hind : LinearIndependent ℝ (fun j : Fin m ↦ ∇ (fun y ↦ c y j) x)
    · have hno : ¬ ∃ d : EuclideanSpace ℝ (Fin n),
          (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ (∀ i : Fin n, x i = 0 → 0 < d i) :=
        fun hex ↦ hnot ⟨hfeas, hind, hex⟩
      exact exists_nonneg_combo_eq_zero_of_not_exists_pos_tangent hno
    · rw [Fintype.linearIndependent_iff] at hind
      push Not at hind
      obtain ⟨a, ha_sum, j₀, hj₀⟩ := hind
      let lam : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 a
      have hlam_pos : 0 < l1VecNorm lam := by
        refine lt_of_le_of_ne (l1VecNorm_nonneg lam) (Ne.symm fun h0 ↦ hj₀ ?_)
        have hlam0 := (l1VecNorm_eq_zero_iff lam).1 h0
        change lam.ofLp j₀ = 0
        rw [hlam0]; rfl
      refine ⟨lam, (0 : EuclideanSpace ℝ (Fin n)), fun _ ↦ le_rfl, ?_,
        by linarith [l1VecNorm_nonneg (0 : EuclideanSpace ℝ (Fin n))], ?_⟩
      · ext i; simp [hadamardProd_apply]
      · simpa [lam] using ha_sum
  let s : ℝ := l1VecNorm lam₀ + l1VecNorm mu₀
  refine ⟨s⁻¹ • lam₀, s⁻¹ • mu₀, le_rfl, fun i ↦ mul_nonneg (inv_nonneg.2 hnorm_pos.le) (hmu_nn i),
    ?_, hfeas, ?_, ?_⟩
  · have hl1_smul : ∀ {k : ℕ} (v : EuclideanSpace ℝ (Fin k)),
        l1VecNorm (s⁻¹ • v) = s⁻¹ * l1VecNorm v := fun v ↦ by
      rw [l1VecNorm_def, l1VecNorm_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hnorm_pos)]
    rw [zero_add, hl1_smul, hl1_smul, ← mul_add, inv_mul_cancel₀ hnorm_pos.ne']
  · rw [hadamardProd_eq_zero_iff]; intro i
    have hci := (hadamardProd_eq_zero_iff x mu₀).1 hcomp i
    have hmul : x i * (s⁻¹ * mu₀ i) = s⁻¹ * (x i * mu₀ i) := by ring
    change x i * (s⁻¹ * mu₀ i) = 0
    rw [hmul, hci, mul_zero]
  · rw [scaledLagrangianGrad_def, zero_smul, zero_sub, sub_eq_add_neg]
    have hsum : (∑ j : Fin m, (s⁻¹ • lam₀) j • ∇ (fun y ↦ c y j) x) + s⁻¹ • mu₀ = 0 := by
      have heq : (∑ j : Fin m, (s⁻¹ • lam₀) j • ∇ (fun y ↦ c y j) x) + s⁻¹ • mu₀ =
          s⁻¹ • ((∑ j : Fin m, lam₀ j • ∇ (fun y ↦ c y j) x) + mu₀) := by
        rw [smul_add, Finset.smul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_smul]
      rw [heq, hstat, smul_zero]
    rw [← neg_add, hsum, neg_zero]

/-- Generalized KKT termination at `d = 0`: if `0 < Δ` and `d = 0` solves `(TR-QP)`
at `(x, Δ)` for arbitrary `W₁`, then `x` admits `(NCO)` KKT multipliers (symmetrizing `W₁`). -/
theorem isNCOKKT_of_zero_solves_trqp_general {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hΔ : 0 < Δ) (hopt : IsTRQPPrimalOpt f c W₁ x Δ 0) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      IsNCOKKT f c x lam mu := by
  let Wsym : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (W₁ + W₁ᵀ)
  have hsymm : Wsym.IsSymm := by
    ext i j; simp [Wsym, Matrix.transpose_apply]; ring
  have hqp_eq : ∀ q : EuclideanSpace ℝ (Fin n),
      qpObj Wsym (∇ f x).ofLp q.ofLp = qpObj W₁ (∇ f x).ofLp q.ofLp := fun q ↦ by
    rw [qpObj_def, qpObj_def]
    have htr : q.ofLp ⬝ᵥ (W₁ᵀ *ᵥ q.ofLp) = q.ofLp ⬝ᵥ (W₁ *ᵥ q.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hsm : q.ofLp ⬝ᵥ (Wsym *ᵥ q.ofLp) = q.ofLp ⬝ᵥ (W₁ *ᵥ q.ofLp) := by
      simp only [Wsym, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        smul_eq_mul, htr]; ring
    rw [hsm]
  refine isNCOKKT_of_zero_solves_trqp hsymm hΔ ⟨hopt.feasible, fun q hq ↦ ?_⟩
  rw [hqp_eq, hqp_eq]; exact hopt.le_of_feasible hq

end FritzJohnAndKKT

/-! ### 3. Outer Algorithm Loop, Invariants, and Global Convergence (Theorem 2) -/

section GlobalConvergence

/-- One outer iteration of trust-region funnel restoration SQP: either the inner `(TR-QP)` loop
accepts an optimality `f`- or `h`-step (`τNext` unchanged or contracted via `funnelUpdateWidth`),
or `(TR-QP)` becomes empty and feasibility restoration returns an acceptable iterate with
`h(xNext) ≤ β * τCurr` and `τNext = funnelUpdateWidth κ τCurr (h xNext)`. -/
def IsTROuterStep {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (β δ σ κ ΔCirc γ₁ γ₂ : ℝ) (xCurr xNext : EuclideanSpace ℝ (Fin n))
    (τCurr τNext : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ΔCirc ≤ Δ 0 ∧ (∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j) ∧
  xNext ∈ X ∩ nonnegOrthant n ∧
  ((∃ l : ℕ, ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
        IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
        ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
            (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
            (funnelActualObjRed f xCurr d')) ∧
      IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ l) d ∧
      funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
        (ncoInfeasibility c (xCurr + d)) (funnelPredObjRed f (W₁ xCurr) xCurr d)
        (funnelActualObjRed f xCurr d) ∧
      xNext = xCurr + d ∧
      ((funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d) (ncoInfeasibility c xCurr) ∧
          τNext = τCurr) ∨
        (¬ funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d)
            (ncoInfeasibility c xCurr) ∧
          τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))) ∨
   ((∃ l : ℕ,
      (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
        IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
        ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
            (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
            (funnelActualObjRed f xCurr d')) ∧
      trqpFeasibleSet c xCurr (Δ l) = ∅) ∧
    ncoInfeasibility c xNext ≤ β * τCurr ∧
    τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))

theorem isTROuterStep_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (β δ σ κ ΔCirc γ₁ γ₂ : ℝ) (xCurr xNext : EuclideanSpace ℝ (Fin n))
    (τCurr τNext : ℝ) (Δ : ℕ → ℝ) :
    IsTROuterStep f c X W₁ β δ σ κ ΔCirc γ₁ γ₂ xCurr xNext τCurr τNext Δ =
      (ΔCirc ≤ Δ 0 ∧ (∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j) ∧
      xNext ∈ X ∩ nonnegOrthant n ∧
      ((∃ l : ℕ, ∃ d : EuclideanSpace ℝ (Fin n),
          (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
            IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
            ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
                (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
                (funnelActualObjRed f xCurr d')) ∧
          IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ l) d ∧
          funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
            (ncoInfeasibility c (xCurr + d)) (funnelPredObjRed f (W₁ xCurr) xCurr d)
            (funnelActualObjRed f xCurr d) ∧
          xNext = xCurr + d ∧
          ((funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d)
              (ncoInfeasibility c xCurr) ∧ τNext = τCurr) ∨
            (¬ funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d)
                (ncoInfeasibility c xCurr) ∧
              τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))) ∨
       ((∃ l : ℕ,
          (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
            IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
            ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
                (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
                (funnelActualObjRed f xCurr d')) ∧
          trqpFeasibleSet c xCurr (Δ l) = ∅) ∧
        ncoInfeasibility c xNext ≤ β * τCurr ∧
        τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))) := rfl

@[simp, grind =]
theorem isTROuterStep_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (β δ σ κ ΔCirc γ₁ γ₂ : ℝ) (xCurr xNext : EuclideanSpace ℝ (Fin n))
    (τCurr τNext : ℝ) (Δ : ℕ → ℝ) :
    IsTROuterStep f c X W₁ β δ σ κ ΔCirc γ₁ γ₂ xCurr xNext τCurr τNext Δ ↔
      (ΔCirc ≤ Δ 0 ∧ (∀ j : ℕ, γ₁ * Δ j ≤ Δ (j + 1) ∧ Δ (j + 1) ≤ γ₂ * Δ j) ∧
      xNext ∈ X ∩ nonnegOrthant n ∧
      ((∃ l : ℕ, ∃ d : EuclideanSpace ℝ (Fin n),
          (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
            IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
            ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
                (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
                (funnelActualObjRed f xCurr d')) ∧
          IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ l) d ∧
          funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
            (ncoInfeasibility c (xCurr + d)) (funnelPredObjRed f (W₁ xCurr) xCurr d)
            (funnelActualObjRed f xCurr d) ∧
          xNext = xCurr + d ∧
          ((funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d)
              (ncoInfeasibility c xCurr) ∧ τNext = τCurr) ∨
            (¬ funnelSwitching δ (funnelPredObjRed f (W₁ xCurr) xCurr d)
                (ncoInfeasibility c xCurr) ∧
              τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))) ∨
       ((∃ l : ℕ,
          (∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
            IsTRQPPrimalOpt f c (W₁ xCurr) xCurr (Δ j) d' ∧
            ¬ funnelOptimalityAccepted β δ σ τCurr (ncoInfeasibility c xCurr)
                (ncoInfeasibility c (xCurr + d')) (funnelPredObjRed f (W₁ xCurr) xCurr d')
                (funnelActualObjRed f xCurr d')) ∧
          trqpFeasibleSet c xCurr (Δ l) = ∅) ∧
        ncoInfeasibility c xNext ≤ β * τCurr ∧
        τNext = funnelUpdateWidth κ τCurr (ncoInfeasibility c xNext)))) := Iff.rfl

/-- Domain, orthant, positivity, and funnel-width invariants along any outer trust-region
funnel-SQP run, together with feasibility convergence `ncoInfeasibility c (x k) → 0`. -/
theorem trOuterStep_invariants {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
    {β δ σ κ τBar κBar ΔCirc γ₁ γ₂ : ℝ}
    (hA : HasNCOAssumptions f c X M)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hδ : 0 < δ) (hσ : 0 < σ) (hτBar : 0 < τBar) (hκBar : 1 ≤ κBar)
    (hx0 : x 0 ∈ X ∩ nonnegOrthant n)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (ncoInfeasibility c (x 0)))
    (hstep : ∀ k : ℕ, IsTROuterStep f c X W₁ β δ σ κ ΔCirc γ₁ γ₂
      (x k) (x (k + 1)) (τ k) (τ (k + 1)) (Δ k)) :
    (∀ k : ℕ, x k ∈ X ∩ nonnegOrthant n ∧ 0 < τ k ∧ ncoInfeasibility c (x k) ≤ τ k ∧
      τ (k + 1) ≤ τ k) ∧
    Filter.Tendsto (fun k ↦ ncoInfeasibility c (x k)) Filter.atTop (nhds 0) := by
  have hx_mem : ∀ k : ℕ, x k ∈ X ∩ nonnegOrthant n := fun k ↦ by
    cases k with
    | zero => exact hx0
    | succ k => exact (hstep k).2.2.1
  have hf_bdd : BddBelow (Set.range fun k ↦ f (x k)) := by
    obtain ⟨B, hB⟩ := hA.bddBelow_obj
    exact ⟨B, by rintro _ ⟨k, rfl⟩; exact hB ⟨x k, (hx_mem k).1, rfl⟩⟩
  have hstep_abs : ∀ k : ℕ,
      (ncoInfeasibility c (x (k + 1)) ≤ β * τ k ∧
        τ (k + 1) = funnelUpdateWidth κ (τ k) (ncoInfeasibility c (x (k + 1)))) ∨
      (τ (k + 1) = τ k ∧ σ * δ * (ncoInfeasibility c (x k)) ^ 2 ≤ f (x k) - f (x (k + 1))) :=
    fun k ↦ by
      rcases (hstep k).2.2.2 with ⟨_, d, _, _, hacc, hx_eq, hτ_or⟩ | ⟨_, hbeta, hτ_eq⟩
      · rw [funnelOptimalityAccepted_iff] at hacc
        rcases hτ_or with ⟨hsw, hτ_eq⟩ | ⟨hns, hτ_eq⟩
        · refine Or.inr ⟨hτ_eq, ?_⟩
          rcases hacc.2 with ⟨_, harm⟩ | ⟨hnosw, _⟩
          · rw [funnelActualObjRed_apply, ← hx_eq] at harm
            rw [funnelSwitching_iff] at hsw
            have hm := mul_le_mul_of_nonneg_left hsw hσ.le
            linarith
          · exact absurd ((funnelSwitching_iff _ _ _).1 hsw) (not_le.2 hnosw)
        · refine Or.inl ⟨?_, hτ_eq⟩
          rw [hx_eq]
          rcases hacc.2 with ⟨hsw', _⟩ | ⟨_, hbeta⟩
          · exact absurd ((funnelSwitching_iff _ _ _).2 hsw') hns
          · exact hbeta
      · exact Or.inl ⟨hbeta, hτ_eq⟩
  have hinv_le : ∀ k : ℕ, ncoInfeasibility c (x k) ≤ τ k := fun k ↦ by
    induction k with
    | zero => rw [hτ0]; exact le_funnelInitWidth τBar (ncoInfeasibility_nonneg c (x 0)) hκBar
    | succ k ih =>
      rcases hstep_abs k with ⟨hbeta, hτ_eq⟩ | ⟨hτ_eq, _⟩
      · have hτk_nn : 0 ≤ τ k := (ncoInfeasibility_nonneg c (x k)).trans ih
        have hle : ncoInfeasibility c (x (k + 1)) ≤ τ k :=
          hbeta.trans (mul_le_of_le_one_left hτk_nn hβ₁.le)
        rw [hτ_eq]; exact hTrial_le_funnelUpdateWidth hκ₀.le hle
      · rw [hτ_eq]
        rcases (hstep k).2.2.2 with ⟨_, d, _, _, hacc, hx_eq, _⟩ | ⟨_, hbeta, _⟩
        · rw [hx_eq]; exact hacc.1
        · exact hbeta.trans (mul_le_of_le_one_left ((ncoInfeasibility_nonneg c (x k)).trans ih)
            hβ₁.le)
  have hτ_pos : ∀ k : ℕ, 0 < τ k := fun k ↦ by
    induction k with
    | zero => rw [hτ0]; exact funnelInitWidth_pos hτBar κBar _
    | succ k ih =>
      rcases hstep_abs k with ⟨_, hτ_eq⟩ | ⟨hτ_eq, _⟩
      · rw [hτ_eq]
        exact funnelUpdateWidth_pos hκ₀ hκ₁.le (ncoInfeasibility_nonneg c (x (k + 1))) ih
      · rwa [hτ_eq]
  obtain ⟨hτ_mono, hlim⟩ := tendsto_violation_zero_of_funnel_sequence hβ₀ hβ₁ hκ₀ hκ₁ hσ hδ
    (fun k ↦ ncoInfeasibility_nonneg c (x k)) hinv_le hf_bdd hstep_abs
  exact ⟨fun k ↦ ⟨hx_mem k, hτ_pos k, hinv_le k, hτ_mono k⟩, hlim⟩

/-- Restoration-failure limit guarantee: if a restoration sequence `y` in compact
`X ∩ nonnegOrthant n` fails to find a point that is both funnel-acceptable
(`h(y r) ≤ β * τCurr`) and `(TR-QP)`-feasible for some `Δ' ≥ ΔCirc`, then `y` has an accumulation
point `yLim ∈ X ∩ nonnegOrthant n` that is either infeasible (`0 < h(yLim)`) or feasible while
failing MFCQ (and hence admits normalized Fritz-John multipliers with `ρ = 0`). In particular, if
MFCQ holds at every feasible point of `X`, `y` accumulates strictly at an infeasible limit point. -/
theorem tr_funnel_sqp_restoration_failure_limit {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} (hA : HasNCOAssumptions f c X M)
    {β τCurr ΔCirc : ℝ} (hβ : 0 < β) (hτ : 0 < τCurr)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy_mem : ∀ r : ℕ, y r ∈ X ∩ nonnegOrthant n)
    (hfail : ∀ r : ℕ, ∀ Δ' : ℝ, ΔCirc ≤ Δ' →
      ¬ (ncoInfeasibility c (y r) ≤ β * τCurr ∧
          ∃ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c (y r) Δ' d)) :
    ∃ yLim ∈ X ∩ nonnegOrthant n, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun r ↦ y (ψ r)) Filter.atTop (nhds yLim) ∧
      (0 < ncoInfeasibility c yLim ∨
        (IsNCOFeasible c yLim ∧ ¬ IsNCOMFCQ c yLim ∧
          ∃ lam mu, IsNCOFritzJohn f c yLim 0 lam mu)) ∧
      ((∀ z ∈ X, IsNCOFeasible c z → IsNCOMFCQ c z) → 0 < ncoInfeasibility c yLim) := by
  obtain ⟨yLim, hyLimX, ψ, hψ_mono, hψ_lim⟩ :=
    hA.2.1.tendsto_subseq (x := y) fun r ↦ (hy_mem r).1
  have hyLim_orth : yLim ∈ nonnegOrthant n :=
    (isClosed_nonnegOrthant n).mem_of_tendsto hψ_lim
      (Eventually.of_forall fun r ↦ (hy_mem (ψ r)).2)
  have hcase : 0 < ncoInfeasibility c yLim ∨
      (IsNCOFeasible c yLim ∧ ¬ IsNCOMFCQ c yLim ∧
        ∃ lam mu, IsNCOFritzJohn f c yLim 0 lam mu) := by
    by_cases hpos : 0 < ncoInfeasibility c yLim
    · exact Or.inl hpos
    · have hyLim_h0 : ncoInfeasibility c yLim = 0 :=
        le_antisymm (not_lt.1 hpos) (ncoInfeasibility_nonneg c yLim)
      have hyLim_feas : IsNCOFeasible c yLim :=
        (isNCOFeasible_iff_infeasibility_and_nonneg c yLim).2 ⟨hyLim_h0, hyLim_orth⟩
      have hnot_mfcq : ¬ IsNCOMFCQ c yLim := by
        intro hmfcq
        obtain ⟨N₀, μ, κ, hN₀, hyLimN₀, hμ, hκ, hloc⟩ :=
          exists_local_trqp_feasible_near_mfcq hA hyLimX hmfcq
        have hinf_lim : Filter.Tendsto (fun r ↦ ncoInfeasibility c (y (ψ r)))
            Filter.atTop (nhds 0) := by
          rw [← hyLim_h0]
          exact ((continuousOn_ncoInfeasibility hA).continuousWithinAt hyLimX).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_lim
              (Eventually.of_forall fun r ↦ (hy_mem (ψ r)).1))
        have hev_N₀ : ∀ᶠ r in Filter.atTop, y (ψ r) ∈ N₀ := hψ_lim (hN₀.mem_nhds hyLimN₀)
        have hev_beta : ∀ᶠ r in Filter.atTop, ncoInfeasibility c (y (ψ r)) ≤ β * τCurr :=
          ((hinf_lim.eventually (gt_mem_nhds (mul_pos hβ hτ))).mono fun _ h ↦ h.le)
        have hμ_pos_κ : 0 < κ / μ := div_pos hκ hμ
        have hev_μ : ∀ᶠ r in Filter.atTop, μ * ncoInfeasibility c (y (ψ r)) ≤ κ :=
          ((hinf_lim.eventually (gt_mem_nhds hμ_pos_κ)).mono fun r h ↦ by
            have := mul_le_mul_of_nonneg_left h.le hμ.le
            rwa [mul_div_cancel₀ _ hμ.ne'] at this)
        obtain ⟨r, hrN₀, hr_beta, hr_μ⟩ := (hev_N₀.and (hev_beta.and hev_μ)).exists
        obtain ⟨d, hd⟩ := hloc (y (ψ r)) ⟨hrN₀, (hy_mem (ψ r)).1⟩ (hy_mem (ψ r)).2 κ hr_μ le_rfl
        have hd' : IsTRQPFeasible c (y (ψ r)) (max κ ΔCirc) d :=
          (mem_trqpFeasibleSet_iff c (y (ψ r)) (max κ ΔCirc) d).1
            (trqpFeasibleSet_mono c (y (ψ r)) (le_max_left _ _) hd)
        exact hfail (ψ r) (max κ ΔCirc) (le_max_right _ _) ⟨hr_beta, d, hd'⟩
      obtain ⟨lam, mu, hfj⟩ :=
        exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ f hyLim_feas hnot_mfcq
      exact Or.inr ⟨hyLim_feas, hnot_mfcq, lam, mu, hfj⟩
  refine ⟨yLim, ⟨hyLimX, hyLim_orth⟩, ψ, hψ_mono, hψ_lim, hcase, fun hmfcq_all ↦ ?_⟩
  rcases hcase with hpos | ⟨hyLim_feas, hnot_mfcq, _⟩
  · exact hpos
  · exact absurd (hmfcq_all yLim hyLimX hyLim_feas) hnot_mfcq

/-- Infinite-run convergence of trust-region funnel restoration SQP: along any infinite outer
sequence `(x, τ, Δ)` satisfying `IsTROuterStep`, `τ` is antitone, `ncoInfeasibility c (x k) → 0`,
and there exists an accumulation point `xLim ∈ X ∩ nonnegOrthant n` that is `(NCO)`-feasible,
satisfies `(IsNCOMFCQ c xLim → ∃ lam mu, IsNCOKKT f c xLim lam mu)`, hence either is KKT or fails
MFCQ, and unconditionally satisfies normalized `IsNCOFritzJohn`. -/
theorem tr_funnel_sqp_infinite_run_convergence {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
    {M M_W β δ σ κ τBar κBar ΔCirc γ₁ γ₂ : ℝ}
    (hA : HasNCOAssumptions f c X M) (hW : ∀ y ∈ X, ‖W₁ y‖ ≤ M_W)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hδ : 0 < δ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hτBar : 0 < τBar) (hκBar : 1 ≤ κBar)
    (hΔCirc : 0 < ΔCirc) (hγ₁ : 1 / 2 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (hx0 : x 0 ∈ X ∩ nonnegOrthant n)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (ncoInfeasibility c (x 0)))
    (hstep : ∀ k : ℕ, IsTROuterStep f c X W₁ β δ σ κ ΔCirc γ₁ γ₂
      (x k) (x (k + 1)) (τ k) (τ (k + 1)) (Δ k)) :
    (∀ k : ℕ, τ (k + 1) ≤ τ k) ∧
    Filter.Tendsto (fun k ↦ ncoInfeasibility c (x k)) Filter.atTop (nhds 0) ∧
    ∃ xLim ∈ X ∩ nonnegOrthant n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) ∧
      IsNCOFeasible c xLim ∧
      (IsNCOMFCQ c xLim → ∃ lam mu, IsNCOKKT f c xLim lam mu) ∧
      ((∃ lam mu, IsNCOKKT f c xLim lam mu) ∨ ¬ IsNCOMFCQ c xLim) ∧
      (∃ ρ lam mu, IsNCOFritzJohn f c xLim ρ lam mu) := by
  obtain ⟨hinv, hlim⟩ :=
    trOuterStep_invariants hA hβ₀ hβ₁ hκ₀ hκ₁ hδ hσ₀ hτBar hκBar hx0 hτ0 hstep
  let S : Set ℕ := {k : ℕ | ncoInfeasibility c (x (k + 1)) ≤ β * τ k ∧
    τ (k + 1) = funnelUpdateWidth κ (τ k) (ncoInfeasibility c (x (k + 1)))}
  have hnotS_fstep : ∀ k : ℕ, k ∉ S →
      ∃ l d, (∀ j < l, ∃ d', IsTRQPPrimalOpt f c (W₁ (x k)) (x k) (Δ k j) d' ∧
        ¬ funnelOptimalityAccepted β δ σ (τ k) (ncoInfeasibility c (x k))
            (ncoInfeasibility c (x k + d')) (funnelPredObjRed f (W₁ (x k)) (x k) d')
            (funnelActualObjRed f (x k) d')) ∧
      IsTRQPPrimalOpt f c (W₁ (x k)) (x k) (Δ k l) d ∧
      funnelOptimalityAccepted β δ σ (τ k) (ncoInfeasibility c (x k))
        (ncoInfeasibility c (x k + d)) (funnelPredObjRed f (W₁ (x k)) (x k) d)
        (funnelActualObjRed f (x k) d) ∧
      x (k + 1) = x k + d ∧
      funnelSwitching δ (funnelPredObjRed f (W₁ (x k)) (x k) d) (ncoInfeasibility c (x k)) ∧
      τ (k + 1) = τ k := fun k hkS ↦ by
    rcases (hstep k).2.2.2 with ⟨l, d, hprev, hopt, hacc, hxeq, hτ_or⟩ | ⟨_, hbeta, hτeq⟩
    · rcases hτ_or with ⟨hsw, hτeq⟩ | ⟨hns, hτeq⟩
      · exact ⟨l, d, hprev, hopt, hacc, hxeq, hsw, hτeq⟩
      · exfalso; apply hkS
        rw [funnelOptimalityAccepted_iff] at hacc
        rcases hacc.2 with ⟨hsw', _⟩ | ⟨_, hbeta⟩
        · exact absurd ((funnelSwitching_iff _ _ _).2 hsw') hns
        · exact ⟨by rwa [hxeq], hτeq⟩
    · exact absurd ⟨hbeta, hτeq⟩ hkS
  have hfeasible_kkt_of_lim : ∀ {φ : ℕ → ℕ} {xLim : EuclideanSpace ℝ (Fin n)},
      xLim ∈ X → xLim ∈ nonnegOrthant n → StrictMono φ →
      Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) →
      (IsNCOMFCQ c xLim → ∃ lam mu, IsNCOKKT f c xLim lam mu) →
      ∃ xLim ∈ X ∩ nonnegOrthant n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) ∧
        IsNCOFeasible c xLim ∧
        (IsNCOMFCQ c xLim → ∃ lam mu, IsNCOKKT f c xLim lam mu) ∧
        ((∃ lam mu, IsNCOKKT f c xLim lam mu) ∨ ¬ IsNCOMFCQ c xLim) ∧
        (∃ ρ lam mu, IsNCOFritzJohn f c xLim ρ lam mu) := by
    intro φ xLim hxLimX hxLim_orth hφ_mono hφ_lim hkkt_imp
    have hxLim_h0 : ncoInfeasibility c xLim = 0 := by
      have h1 : Filter.Tendsto (fun r ↦ ncoInfeasibility c (x (φ r))) Filter.atTop
          (nhds (ncoInfeasibility c xLim)) :=
        ((continuousOn_ncoInfeasibility hA).continuousWithinAt hxLimX).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Eventually.of_forall fun r ↦ (hinv (φ r)).1.1))
      have h2 : Filter.Tendsto (fun r ↦ ncoInfeasibility c (x (φ r))) Filter.atTop (nhds 0) :=
        hlim.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hxLim_feas : IsNCOFeasible c xLim :=
      (isNCOFeasible_iff_infeasibility_and_nonneg c xLim).2 ⟨hxLim_h0, hxLim_orth⟩
    have hdisj : (∃ lam mu, IsNCOKKT f c xLim lam mu) ∨ ¬ IsNCOMFCQ c xLim := by
      by_cases hm : IsNCOMFCQ c xLim
      · exact Or.inl (hkkt_imp hm)
      · exact Or.inr hm
    have hfj : ∃ ρ lam mu, IsNCOFritzJohn f c xLim ρ lam mu := by
      rcases hdisj with ⟨lam, mu, hkkt⟩ | hnotm
      · exact ⟨_, _, _, hkkt.toFritzJohn.2⟩
      · obtain ⟨lam, mu, hfj0⟩ :=
          exists_isNCOFritzJohn_zero_of_isNCOFeasible_not_isNCOMFCQ f hxLim_feas hnotm
        exact ⟨0, lam, mu, hfj0⟩
    exact ⟨xLim, ⟨hxLimX, hxLim_orth⟩, φ, hφ_mono, hφ_lim, hxLim_feas, hkkt_imp, hdisj, hfj⟩
  refine ⟨fun k ↦ (hinv k).2.2.2, hlim, ?_⟩
  by_cases hS : S.Infinite
  · let u : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ x (Nat.nth (· ∈ S) r)
    obtain ⟨xLim, hxLimX, ψ, hψ_mono, hψ_lim⟩ :=
      hA.2.1.tendsto_subseq (x := u) fun r ↦ (hinv (Nat.nth (· ∈ S) r)).1.1
    let φ : ℕ → ℕ := (Nat.nth (· ∈ S)) ∘ ψ
    have hφ_mono : StrictMono φ := (Nat.nth_strictMono hS).comp hψ_mono
    have hφ_S : ∀ r : ℕ, φ r ∈ S := fun r ↦ Nat.nth_mem_of_infinite hS (ψ r)
    have hφ_lim : Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) := hψ_lim
    have hxLim_orth : xLim ∈ nonnegOrthant n :=
      (isClosed_nonnegOrthant n).mem_of_tendsto hφ_lim
        (Eventually.of_forall fun r ↦ (hinv (φ r)).1.2)
    refine hfeasible_kkt_of_lim hxLimX hxLim_orth hφ_mono hφ_lim fun hmfcq ↦ ?_
    by_contra hnotkkt
    push Not at hnotkkt
    obtain ⟨N₀, ε, μ, κLoc, M_loc, hN₀, hxLimN₀, hε, hμ, hκLoc, hM_le, hbounds⟩ :=
      exists_local_trqp_bounds_near_mfcq_non_kkt hA hxLimX hmfcq hnotkkt hW hσ₀ hσ₁
    have hM_loc_pos : 0 < M_loc := hA.2.2.2.1.trans_le hM_le
    have hτ_lim : Filter.Tendsto τ Filter.atTop (nhds 0) :=
      tendsto_funnel_width_zero_of_inf_h_steps (h := fun k ↦ ncoInfeasibility c (x k))
        hβ₀ hβ₁ hκ₀ hκ₁ (fun k ↦ (hinv k).2.1.le) (fun k ↦ (hinv k).2.2.2) hS
    have hτ_φ : Filter.Tendsto (fun r ↦ τ (φ r)) Filter.atTop (nhds 0) :=
      hτ_lim.comp hφ_mono.tendsto_atTop
    have hh_φ : Filter.Tendsto (fun r ↦ ncoInfeasibility c (x (φ r))) Filter.atTop (nhds 0) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hev_N₀ : ∀ᶠ r in Filter.atTop, x (φ r) ∈ N₀ := hφ_lim (hN₀.mem_nhds hxLimN₀)
    have hev_δ : ∀ᶠ r in Filter.atTop, 3 * δ * ncoInfeasibility c (x (φ r)) ≤ μ * ε := by
      have hpos : 0 < μ * ε / (3 * δ) := by positivity
      exact (hh_φ.eventually (gt_mem_nhds hpos)).mono fun r h ↦ by
        nlinarith [mul_lt_mul_of_pos_left h (by positivity : 0 < 3 * δ),
          div_mul_cancel₀ (μ * ε) (by positivity : (3 * δ : ℝ) ≠ 0)]
    have hev_ΔCirc : ∀ᶠ r in Filter.atTop, μ * ncoInfeasibility c (x (φ r)) ≤ ΔCirc :=
      (hh_φ.eventually (gt_mem_nhds (div_pos hΔCirc hμ))).mono fun r h ↦ by
        have := mul_le_mul_of_nonneg_left h.le hμ.le
        rwa [mul_div_cancel₀ _ hμ.ne'] at this
    have hev_μU : ∀ᶠ r in Filter.atTop,
        2 * μ * ncoInfeasibility c (x (φ r)) ≤ trUpperCap m n β (τ (φ r)) M_loc κLoc := by
      by_cases hmn : m = 0 ∨ n = 0
      · have hpos : 0 < κLoc / (2 * μ) := by positivity
        exact (hh_φ.eventually (gt_mem_nhds hpos)).mono fun r h ↦ by
          simp only [trUpperCap_apply, hmn, ↓reduceIte]
          have := mul_le_mul_of_nonneg_left h.le (by positivity : 0 ≤ 2 * μ)
          rwa [mul_div_cancel₀ _ (by positivity : 2 * μ ≠ 0)] at this
      · push Not at hmn
        have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hmn.1)
        have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hmn.2)
        let c₀ : ℝ := (2 * β / ((m : ℝ) * (n : ℝ) * M_loc)) / (4 * μ ^ 2)
        have hc₀ : 0 < c₀ := by positivity
        have hev_c₀ : ∀ᶠ r in Filter.atTop, τ (φ r) ≤ c₀ :=
          (hτ_φ.eventually (gt_mem_nhds hc₀)).mono fun _ h ↦ h.le
        have hev_κ : ∀ᶠ r in Filter.atTop, τ (φ r) ≤ κLoc / (2 * μ) :=
          (hτ_φ.eventually (gt_mem_nhds (by positivity : 0 < κLoc / (2 * μ)))).mono fun _ h ↦
            h.le
        exact (hev_c₀.and hev_κ).mono fun r ⟨hc₀_r, hκ_r⟩ ↦ by
          have hτr_nn : 0 ≤ τ (φ r) := (hinv (φ r)).2.1.le
          have h1 : 2 * μ * τ (φ r) ≤
              Real.sqrt (2 * β * τ (φ r) / ((m : ℝ) * (n : ℝ) * M_loc)) := by
            refine Real.le_sqrt_of_sq_le ?_
            have hmul : (4 * μ ^ 2) * τ (φ r) ≤ 2 * β / ((m : ℝ) * (n : ℝ) * M_loc) := by
              have := mul_le_mul_of_nonneg_left hc₀_r (by positivity : 0 ≤ 4 * μ ^ 2)
              dsimp only [c₀] at this
              rwa [mul_div_cancel₀ _ (by positivity : 4 * μ ^ 2 ≠ 0)] at this
            calc (2 * μ * τ (φ r)) ^ 2 = ((4 * μ ^ 2) * τ (φ r)) * τ (φ r) := by ring
              _ ≤ (2 * β / ((m : ℝ) * (n : ℝ) * M_loc)) * τ (φ r) :=
                  mul_le_mul_of_nonneg_right hmul hτr_nn
              _ = 2 * β * τ (φ r) / ((m : ℝ) * (n : ℝ) * M_loc) := by ring
          have h2 : 2 * μ * τ (φ r) ≤ κLoc := by
            have := mul_le_mul_of_nonneg_left hκ_r (by positivity : 0 ≤ 2 * μ)
            rwa [mul_div_cancel₀ _ (by positivity : 2 * μ ≠ 0)] at this
          have h3 : 2 * μ * ncoInfeasibility c (x (φ r)) ≤ 2 * μ * τ (φ r) :=
            mul_le_mul_of_nonneg_left (hinv (φ r)).2.2.1 (by positivity)
          have hnot : ¬ (m = 0 ∨ n = 0) := not_or.2 ⟨hmn.1, hmn.2⟩
          simp only [trUpperCap_apply, hnot, ↓reduceIte]
          exact h3.trans (le_min h1 h2)
    obtain ⟨r, hrN₀, hrδ, hrΔ, hrμU⟩ :=
      (hev_N₀.and (hev_δ.and (hev_ΔCirc.and hev_μU))).exists
    let k : ℕ := φ r
    let U : ℝ := trUpperCap m n β (τ k) M_loc κLoc
    have hU_pos : 0 < U := trUpperCap_pos hβ₀ (hinv k).2.1 hM_loc_pos hκLoc
    have hμ_le : μ * ncoInfeasibility c (x k) ≤ min (U / 2) ΔCirc :=
      le_min (by linarith) hrΔ
    obtain ⟨⟨lStar, _, _, ⟨_, _⟩, _⟩, hl_prop⟩ := local_mfcq_non_kkt_forced_f_step hbounds
      ⟨hrN₀, (hinv k).1.1⟩ (hinv k).1.2 hε hM_loc_pos.le hβ₁.le hσ₀ (hinv k).2.1 hΔCirc
      (hstep k).1 hγ₁ hγ₁₂ hγ₂ (hstep k).2.1 hU_pos (trUpperCap_le_kappa m n β (τ k) M_loc κLoc)
      (mn_mul_trUpperCap_sq_mul_le m n hβ₀.le (hinv k).2.1.le hM_loc_pos hκLoc.le) hμ_le hrδ
    have hk_S := hφ_S r
    have hτ_lt : τ (k + 1) < τ k := by
      let θ : ℝ := 1 - (1 - β) * (1 - κ)
      have hθ : θ < 1 := (funnel_contraction_factor_mem_Ioo hβ₀ hβ₁ hκ₀ hκ₁).2
      have hle : τ (k + 1) ≤ θ * τ k := by
        rw [hk_S.2]
        exact funnelUpdateWidth_le_contraction hκ₁.le hk_S.1
      nlinarith [(hinv k).2.1]
    rcases (hstep k).2.2.2 with ⟨l, d, hprev, hopt, _, _, hτ_or⟩ | ⟨⟨l, hprev, hemp⟩, _⟩
    · have hsw := (hl_prop l hprev).2 d hopt |>.2.1
      rcases hτ_or with ⟨_, hτ_eq⟩ | ⟨hns, _⟩
      · rw [hτ_eq] at hτ_lt; exact lt_irrefl _ hτ_lt
      · exact absurd hsw hns
    · obtain ⟨d₀, hd₀, _⟩ := (hl_prop l hprev).1
      have hmem : d₀ ∈ trqpFeasibleSet c (x k) (Δ k l) :=
        (mem_trqpFeasibleSet_iff c (x k) (Δ k l) d₀).2 hd₀
      rw [hemp] at hmem
      exact hmem
  · have hS_fin : S.Finite := Set.not_infinite.mp hS
    obtain ⟨N, hN⟩ := hS_fin.bddAbove
    let kBar : ℕ := N + 1
    have hnotS_tail : ∀ k ≥ kBar, k ∉ S := fun k hk hkS ↦ by have := hN hkS; omega
    have hf_ant : ∀ k ≥ kBar, f (x (k + 1)) ≤ f (x k) := fun k hk ↦ by
      obtain ⟨_, d, _, _, hacc, hx_eq, hsw, _⟩ := hnotS_fstep k (hnotS_tail k hk)
      rw [funnelOptimalityAccepted_iff] at hacc
      rcases hacc.2 with ⟨_, harm⟩ | ⟨hnosw, _⟩
      · rw [funnelActualObjRed_apply, ← hx_eq] at harm
        have hsw' := (funnelSwitching_iff _ _ _).1 hsw
        have hpred_nn : 0 ≤ funnelPredObjRed f (W₁ (x k)) (x k) d :=
          (mul_nonneg hδ.le (sq_nonneg _)).trans hsw'
        linarith [mul_nonneg hσ₀.le hpred_nn]
      · exact absurd ((funnelSwitching_iff _ _ _).1 hsw) (not_le.2 hnosw)
    have hτ_const : ∀ k ≥ kBar, τ k = τ kBar := fun k hk ↦ by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m' with
      | zero => simp
      | succ m' ih =>
        have hm' : kBar ≤ kBar + m' := by omega
        obtain ⟨_, _, _, _, _, _, _, hτ_eq⟩ := hnotS_fstep (kBar + m') (hnotS_tail _ hm')
        rw [show kBar + (m' + 1) = (kBar + m') + 1 from (Nat.add_assoc kBar m' 1).symm,
          hτ_eq, ih hm']
    obtain ⟨B, hB⟩ := hA.bddBelow_obj
    have hdiff_lim : Filter.Tendsto (fun k ↦ f (x k) - f (x (k + 1))) Filter.atTop (nhds 0) :=
      tendsto_sub_succ_zero_of_antitone_tail_bdd
        (fun k ↦ hB ⟨x k, (hinv k).1.1, rfl⟩) hf_ant
    obtain ⟨xLim, hxLimX, φ, hφ_mono, hφ_lim⟩ :=
      hA.2.1.tendsto_subseq (x := x) fun k ↦ (hinv k).1.1
    have hxLim_orth : xLim ∈ nonnegOrthant n :=
      (isClosed_nonnegOrthant n).mem_of_tendsto hφ_lim
        (Eventually.of_forall fun r ↦ (hinv (φ r)).1.2)
    refine hfeasible_kkt_of_lim hxLimX hxLim_orth hφ_mono hφ_lim fun hmfcq ↦ ?_
    by_contra hnotkkt
    push Not at hnotkkt
    obtain ⟨N₀, ε, μ, κLoc, M_loc, hN₀, hxLimN₀, hε, hμ, hκLoc, hM_le, hbounds⟩ :=
      exists_local_trqp_bounds_near_mfcq_non_kkt hA hxLimX hmfcq hnotkkt hW hσ₀ hσ₁
    have hM_loc_pos : 0 < M_loc := hA.2.2.2.1.trans_le hM_le
    let U : ℝ := trUpperCap m n β (τ kBar) M_loc κLoc
    have hU_pos : 0 < U := trUpperCap_pos hβ₀ (hinv kBar).2.1 hM_loc_pos hκLoc
    let Δ' : ℝ := min (U / 2) ΔCirc
    have hΔ'_pos : 0 < Δ' := lt_min (half_pos hU_pos) hΔCirc
    have hh_φ : Filter.Tendsto (fun r ↦ ncoInfeasibility c (x (φ r))) Filter.atTop (nhds 0) :=
      hlim.comp hφ_mono.tendsto_atTop
    have hev_tail : ∀ᶠ r in Filter.atTop, kBar ≤ φ r :=
      hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop kBar)
    have hev_N₀ : ∀ᶠ r in Filter.atTop, x (φ r) ∈ N₀ := hφ_lim (hN₀.mem_nhds hxLimN₀)
    have hev_Δ' : ∀ᶠ r in Filter.atTop, μ * ncoInfeasibility c (x (φ r)) ≤ Δ' :=
      (hh_φ.eventually (gt_mem_nhds (div_pos hΔ'_pos hμ))).mono fun r h ↦ by
        have := mul_le_mul_of_nonneg_left h.le hμ.le
        rwa [mul_div_cancel₀ _ hμ.ne'] at this
    have hev_δ : ∀ᶠ r in Filter.atTop, 3 * δ * ncoInfeasibility c (x (φ r)) ≤ μ * ε := by
      have hpos : 0 < μ * ε / (3 * δ) := by positivity
      exact (hh_φ.eventually (gt_mem_nhds hpos)).mono fun r h ↦ by
        nlinarith [mul_lt_mul_of_pos_left h (by positivity : 0 < 3 * δ),
          div_mul_cancel₀ (μ * ε) (by positivity : (3 * δ : ℝ) ≠ 0)]
    have hev_drop : ∀ᶠ r in Filter.atTop,
        (1 / 3 : ℝ) * σ * ε * Δ' ≤ f (x (φ r)) - f (x (φ r + 1)) := by
      filter_upwards [hev_tail, hev_N₀, hev_Δ', hev_δ] with r hr_tail hrN₀ hrΔ' hrδ
      let k := φ r
      obtain ⟨l, d, hprev, hopt, hacc, hx_eq, _, _⟩ := hnotS_fstep k (hnotS_tail k hr_tail)
      have hτk : τ k = τ kBar := hτ_const k hr_tail
      have hbounds_k := local_mfcq_non_kkt_forced_f_step hbounds ⟨hrN₀, (hinv k).1.1⟩ (hinv k).1.2
        hε hM_loc_pos.le hβ₁.le hσ₀ (hinv kBar).2.1 hΔCirc (hstep k).1 hγ₁ hγ₁₂ hγ₂
        (hstep k).2.1 hU_pos (trUpperCap_le_kappa m n β (τ kBar) M_loc κLoc)
        (mn_mul_trUpperCap_sq_mul_le m n hβ₀.le (hinv kBar).2.1.le hM_loc_pos hκLoc.le) hrΔ' hrδ
      have hprev' : ∀ j < l, ∃ d' : EuclideanSpace ℝ (Fin n),
          IsTRQPPrimalOpt f c (W₁ (x k)) (x k) (Δ k j) d' ∧
          ¬ funnelOptimalityAccepted β δ σ (τ kBar) (ncoInfeasibility c (x k))
              (ncoInfeasibility c (x k + d')) (funnelPredObjRed f (W₁ (x k)) (x k) d')
              (funnelActualObjRed f (x k) d') := by
        simpa only [hτk] using hprev
      have hacc' : funnelOptimalityAccepted β δ σ (τ kBar) (ncoInfeasibility c (x k))
          (ncoInfeasibility c (x k + d)) (funnelPredObjRed f (W₁ (x k)) (x k) d)
          (funnelActualObjRed f (x k) d) := by
        simpa only [hτk] using hacc
      have harm := ((hbounds_k.2 l hprev').2 d hopt).2.2 hacc'
      rwa [funnelActualObjRed_apply, ← hx_eq] at harm
    have hdrop_lim : Filter.Tendsto (fun r ↦ f (x (φ r)) - f (x (φ r + 1))) Filter.atTop
        (nhds 0) := hdiff_lim.comp hφ_mono.tendsto_atTop
    have hle0 : (1 / 3 : ℝ) * σ * ε * Δ' ≤ 0 :=
      ge_of_tendsto hdrop_lim hev_drop
    linarith [show (0 : ℝ) < (1 / 3 : ℝ) * σ * ε * Δ' by positivity]

/-- **Global convergence of Trust-Region Funnel-SQP**: under `HasNCOAssumptions f c X M`, uniform
`‖W₁ y‖ ≤ M_W`, `β, κ, σ ∈ (0, 1)`, `0 < δ`, `0 < τBar`, `1 ≤ κBar`, minimum initial outer
trust-region radius `0 < ΔCirc`, and inner contraction `1 / 2 ≤ γ₁ ≤ γ₂ < 1`, any trust-region
funnel-SQP execution `(x, τ, Δ)` (either entering an unsuccessful restoration sequence `y`,
hitting `d = 0` optimality, or running indefinitely via `IsTROuterStep`) satisfies one of three
global outcomes:
1. Restoration fails and admits an accumulation point `yLim ∈ X ∩ nonnegOrthant n` that is
   infeasible (`0 < h(yLim)`) or feasible while failing MFCQ (`0 < h(yLim)` unconditionally
   whenever MFCQ holds on feasible points of `X`).
2. A KKT point `x k ∈ X` of `(NCO)` is found finitely.
3. The funnel width `τ` decreases monotonically, `h(x k) → 0`, and there is a feasible
   accumulation point `xLim ∈ X ∩ nonnegOrthant n` that either is KKT or fails MFCQ
   (and satisfies normalized `IsNCOFritzJohn`). -/
theorem tr_funnel_sqp_global_convergence {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {W₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {τ : ℕ → ℝ} {Δ : ℕ → ℕ → ℝ}
    {M M_W β δ σ κ τBar κBar ΔCirc γ₁ γ₂ : ℝ}
    (hA : HasNCOAssumptions f c X M) (hW : ∀ y ∈ X, ‖W₁ y‖ ≤ M_W)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hδ : 0 < δ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hτBar : 0 < τBar) (hκBar : 1 ≤ κBar)
    (hΔCirc : 0 < ΔCirc) (hγ₁ : 1 / 2 ≤ γ₁) (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1)
    (hRun :
      (∃ (k l : ℕ) (y : ℕ → EuclideanSpace ℝ (Fin n)),
        x k ∈ X ∩ nonnegOrthant n ∧ 0 < τ k ∧ trqpFeasibleSet c (x k) (Δ k l) = ∅ ∧
        (∀ r : ℕ, y r ∈ X ∩ nonnegOrthant n) ∧
        (∀ r : ℕ, ∀ Δ' : ℝ, ΔCirc ≤ Δ' →
          ¬ (ncoInfeasibility c (y r) ≤ β * τ k ∧
              ∃ d : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c (y r) Δ' d))) ∨
      (∃ k l : ℕ, x k ∈ X ∩ nonnegOrthant n ∧ 0 < Δ k l ∧
        IsTRQPPrimalOpt f c (W₁ (x k)) (x k) (Δ k l) 0) ∨
      (x 0 ∈ X ∩ nonnegOrthant n ∧
        τ 0 = funnelInitWidth τBar κBar (ncoInfeasibility c (x 0)) ∧
        ∀ k : ℕ, IsTROuterStep f c X W₁ β δ σ κ ΔCirc γ₁ γ₂
          (x k) (x (k + 1)) (τ k) (τ (k + 1)) (Δ k))) :
    (∃ y : ℕ → EuclideanSpace ℝ (Fin n), ∃ yLim ∈ X ∩ nonnegOrthant n,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Filter.Tendsto (fun r ↦ y (ψ r)) Filter.atTop (nhds yLim) ∧
      (0 < ncoInfeasibility c yLim ∨
        (IsNCOFeasible c yLim ∧ ¬ IsNCOMFCQ c yLim ∧
          ∃ lam mu, IsNCOFritzJohn f c yLim 0 lam mu)) ∧
      ((∀ z ∈ X, IsNCOFeasible c z → IsNCOMFCQ c z) → 0 < ncoInfeasibility c yLim)) ∨
    (∃ k : ℕ, x k ∈ X ∩ nonnegOrthant n ∧ ∃ lam mu, IsNCOKKT f c (x k) lam mu) ∨
    ((∀ k : ℕ, τ (k + 1) ≤ τ k) ∧
      Filter.Tendsto (fun k ↦ ncoInfeasibility c (x k)) Filter.atTop (nhds 0) ∧
      ∃ xLim ∈ X ∩ nonnegOrthant n, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun r ↦ x (φ r)) Filter.atTop (nhds xLim) ∧
        IsNCOFeasible c xLim ∧
        (IsNCOMFCQ c xLim → ∃ lam mu, IsNCOKKT f c xLim lam mu) ∧
        ((∃ lam mu, IsNCOKKT f c xLim lam mu) ∨ ¬ IsNCOMFCQ c xLim) ∧
        (∃ ρ lam mu, IsNCOFritzJohn f c xLim ρ lam mu)) := by
  rcases hRun with ⟨k, _, y, _, hτk, _, hy_mem, hfail⟩ |
      ⟨k, l, hxk, hΔkl, hopt0⟩ | ⟨hx0, hτ0, hstep⟩
  · obtain ⟨yLim, hyLim_mem, ψ, hψ_mono, hψ_lim, hcase, hmfcq⟩ :=
      tr_funnel_sqp_restoration_failure_limit hA hβ₀ hτk hy_mem hfail
    exact Or.inl ⟨y, yLim, hyLim_mem, ψ, hψ_mono, hψ_lim, hcase, hmfcq⟩
  · exact Or.inr (Or.inl ⟨k, hxk, isNCOKKT_of_zero_solves_trqp_general hΔkl hopt0⟩)
  · exact Or.inr (Or.inr (tr_funnel_sqp_infinite_run_convergence hA hW hβ₀ hβ₁ hκ₀ hκ₁ hδ
      hσ₀ hσ₁ hτBar hκBar hΔCirc hγ₁ hγ₁₂ hγ₂ hx0 hτ0 hstep))

end GlobalConvergence

end Papers.arxiv_2409_09208
