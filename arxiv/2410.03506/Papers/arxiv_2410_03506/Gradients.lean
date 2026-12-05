module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2410_03506.GradientParts

/-!
# Full Objective Partial Derivatives, Counterexample Witness, and Euclidean Gradient

This module proves the complete coordinatewise `HasDerivAt` identities for `apgObjective`
(repairing Equations (28) and (34) of `arXiv:2410.03506v1` and verifying Equations (29) and (35)),
constructs the explicit counterexample witness for the omitted cross-interference terms, and
establishes genuine multivariable `HasFDerivAt` and `HasGradientAt` differentiability of
`apgObjEuclidean` on `APGPoint N U M` with gradient `gradApgObjective` under standard Lean axioms.

## Source correspondence

- `Globecom.tex`, lines 598–695 (`arXiv:2410.03506v1`): Equations (28)–(38) and the unnumbered
  display at lines 683–689.
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators InnerProductSpace

variable {N U M : Type*} {K : M → Type*}

/-! ### Coordinatewise Partial Derivatives of `apgObjective` -/

private lemma hasDerivAt_fintype_sum {α : Type*} [Fintype α]
    (f : α → ℝ → ℝ) (f' : α → ℝ) (t₀ : ℝ) (hf : ∀ a : α, HasDerivAt (f a) (f' a) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ a : α, f a t) (∑ a : α, f' a) t₀ :=
  HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hf a

private lemma hasDerivAt_sum_sq_max_sub {α : Type*} [Fintype α]
    (c : ℝ) (f : α → ℝ → ℝ) (f' : α → ℝ) (t₀ : ℝ) (hf : ∀ a : α, HasDerivAt (f a) (f' a) t₀) :
    HasDerivAt (fun t : ℝ ↦ ∑ a : α, (max 0 (c - f a t)) ^ 2)
      (-(∑ a : α, 2 * max 0 (c - f a t₀) * f' a)) t₀ := by
  refine (hasDerivAt_fintype_sum _ _ t₀ fun a ↦
    (hasDerivAt_sq_max_zero (c - f a t₀)).comp t₀
      (((hasDerivAt_const t₀ c).sub (hf a)).congr_deriv (zero_sub (f' a)))).congr_deriv ?_
  simp [mul_neg, Finset.sum_neg_distrib]

/-- Complete partial derivative of the penalized APG objective $g(\boldsymbol{\vartheta})$ with
respect to $\theta_{n,u}$ (repairing Equation (28)). -/
theorem hasDerivAt_apgObjective_theta [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq U]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ z : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (u : U)
    (hVu : ∀ i : U, 0 < unicastInterfDenom p_dl L β θ θ_mc i)
    (hVm : ∀ i : M, ∀ k : K i, 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    HasDerivAt
      (fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
        (update2D θ n u t) θ_mc z z_mc)
      (partialApgObjectiveTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
        θ θ_mc z n u) (θ n u) := by
  simp_rw [apgObjective_def, weightedSumSETheta_def]
  have h_se_u := hasDerivAt_fintype_sum _ _ (θ n u) fun i ↦
    hasDerivAt_unicastSETheta T τ p_dl L β γ θ θ_mc n u i (hVu i)
  have h_se_m := hasDerivAt_fintype_sum _ _ (θ n u) fun i ↦
    hasDerivAt_fintype_sum _ _ (θ n u) fun k ↦
      hasDerivAt_multicastSETheta_by_theta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k (hVm i k)
  have h_c1_u := hasDerivAt_penaltyC1Unicast_theta T τ p_dl L SE_QoS β γ θ θ_mc n u hVu
  have h_c1_m : HasDerivAt
      (fun t : ℝ ↦ penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ (update2D θ n u t) θ_mc)
      (-(∑ i : M, ∑ k : K i,
          2 * max 0 (SE_mc_QoS - multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc i k) *
            partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k)) (θ n u) := by
    simp_rw [penaltyC1Multicast_def]
    have h_s := hasDerivAt_fintype_sum _ _ (θ n u) fun i ↦
      hasDerivAt_sum_sq_max_sub SE_mc_QoS
        (fun k t ↦ multicastSETheta T τ p_dl L lam_mc ξ ζ (update2D θ n u t) θ_mc i k)
        (fun k ↦ partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k) (θ n u)
        (fun k ↦
          hasDerivAt_multicastSETheta_by_theta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k (hVm i k))
    rw [update2D_self] at h_s; exact h_s.congr_deriv (by simp [Finset.sum_neg_distrib])
  have h_c2 := hasDerivAt_const (θ n u) (μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc))
  have h_c3 := ((hasDerivAt_penaltyC3Unicast_theta θ z n u).add_const
    (penaltyC3Multicast θ_mc z_mc)).const_mul μ₃
  have h_ws := ((h_se_u.const_mul w₁).add (h_se_m.const_mul w₂)).neg
  have h_pen := (((h_c1_u.add h_c1_m).const_mul μ₁).add h_c2).add h_c3
  refine (h_ws.add (h_pen.const_mul X)).congr_deriv ?_
  rw [partialApgObjectiveTheta_def, partialApgObjectiveThetaPaper_def,
    partialCombinedPenaltyUnicastTheta_def]
  ring

/-- Complete partial derivative of the penalized APG objective $g(\boldsymbol{\vartheta})$ with
respect to $\bar{\theta}_{n,m}$ (repairing Equation (34)). -/
theorem hasDerivAt_apgObjective_theta_mc [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ z : N → U → ℝ) (θ_mc z_mc : N → M → ℝ) (n : N) (m : M) (hp_dl : 0 ≤ p_dl)
    (hVu : ∀ i : U, 0 < unicastInterfDenom p_dl L β θ θ_mc i)
    (hVm : ∀ i : M, ∀ k : K i, 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    HasDerivAt
      (fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
        θ (update2D θ_mc n m t) z z_mc)
      (partialApgObjectiveThetaMc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₃ β γ lam_mc ξ ζ
        θ θ_mc z_mc n m) (θ_mc n m) := by
  simp_rw [apgObjective_def, weightedSumSETheta_def]
  have h_se_u := hasDerivAt_fintype_sum _ _ (θ_mc n m) fun i ↦
    hasDerivAt_unicastSETheta_by_theta_mc T τ p_dl L β γ θ θ_mc n m i (hVu i)
  have h_se_m := hasDerivAt_fintype_sum _ _ (θ_mc n m) fun i ↦
    hasDerivAt_fintype_sum _ _ (θ_mc n m) fun k ↦
      hasDerivAt_multicastSETheta T τ p_dl L lam_mc ξ ζ θ θ_mc n m i k hp_dl (hVm i k)
  have h_c1_u : HasDerivAt
      (fun t : ℝ ↦ penaltyC1Unicast T τ p_dl L SE_QoS β γ θ (update2D θ_mc n m t))
      (-(∑ i : U, 2 * max 0 (SE_QoS - unicastSETheta T τ p_dl L β γ θ θ_mc i) *
          partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i)) (θ_mc n m) := by
    simp_rw [penaltyC1Unicast_def]
    have h_s := hasDerivAt_sum_sq_max_sub SE_QoS
      (fun i t ↦ unicastSETheta T τ p_dl L β γ θ (update2D θ_mc n m t) i)
      (fun i ↦ partialUnicastSEByThetaMc T τ p_dl L β γ θ θ_mc n m i) (θ_mc n m)
      (fun i ↦ hasDerivAt_unicastSETheta_by_theta_mc T τ p_dl L β γ θ θ_mc n m i (hVu i))
    rw [update2D_self] at h_s; exact h_s
  have h_c1_m :=
    hasDerivAt_penaltyC1Multicast_theta T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc n m hp_dl hVm
  have h_c2 := hasDerivAt_const (θ_mc n m) (μ₂ * (penaltyC2Unicast z + penaltyC2Multicast z_mc))
  have h_c3 := ((hasDerivAt_penaltyC3Unicast_theta θ_mc z_mc n m).const_add
    (penaltyC3Unicast θ z)).const_mul μ₃
  simp_rw [penaltyC3Multicast_def]
  simp_rw [← penaltyC3Unicast_def]
  have h_ws := ((h_se_u.const_mul w₁).add (h_se_m.const_mul w₂)).neg
  have h_pen := (((h_c1_u.add h_c1_m).const_mul μ₁).add h_c2).add h_c3
  refine (h_ws.add (h_pen.const_mul X)).congr_deriv ?_
  rw [partialApgObjectiveThetaMc_def, partialApgObjectiveThetaMcPaper_def,
    partialCombinedPenaltyMulticastTheta_def]
  ring

/-- Equation (29) (`Globecom.tex`, line 605): partial derivative of $g(\boldsymbol{\vartheta})$
with respect to $z_{n,u}$. -/
theorem hasDerivAt_apgObjective_z [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq U]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (u : U) :
    HasDerivAt
      (fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
        θ θ_mc (update2D z n u t) z_mc)
      (X * partialCombinedPenaltyUnicastZ μ₂ μ₃ θ z n u) (z n u) := by
  simp_rw [apgObjective_def]
  have h_ws := hasDerivAt_const (z n u) (-weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc)
  have h_c1 := hasDerivAt_const (z n u) (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
    penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc))
  have h_c2 := ((hasDerivAt_penaltyC2Unicast_z z n u).add_const
    (penaltyC2Multicast z_mc)).const_mul μ₂
  have h_c3 := ((hasDerivAt_penaltyC3Unicast_z θ z n u).add_const
    (penaltyC3Multicast θ_mc z_mc)).const_mul μ₃
  refine (h_ws.add (((h_c1.add h_c2).add h_c3).const_mul X)).congr_deriv ?_
  rw [partialCombinedPenaltyUnicastZ_def]
  ring

/-- Equation (35) (`Globecom.tex`, line 652): partial derivative of $g(\boldsymbol{\vartheta})$
with respect to $\bar{z}_{n,m}$. -/
theorem hasDerivAt_apgObjective_z_mc [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq N] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β γ : N → U → ℝ)
    (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (z : N → U → ℝ) (z_mc : N → M → ℝ) (n : N) (m : M) :
    HasDerivAt
      (fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
        θ θ_mc z (update2D z_mc n m t))
      (X * partialCombinedPenaltyMulticastZ μ₂ μ₃ θ_mc z_mc n m) (z_mc n m) := by
  simp_rw [apgObjective_def, penaltyC2Multicast_def, penaltyC3Multicast_def]
  simp_rw [← penaltyC2Unicast_def, ← penaltyC3Unicast_def]
  have h_ws :=
    hasDerivAt_const (z_mc n m) (-weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc)
  have h_c1 := hasDerivAt_const (z_mc n m) (μ₁ * (penaltyC1Unicast T τ p_dl L SE_QoS β γ θ θ_mc +
    penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ θ θ_mc))
  have h_c2 := ((hasDerivAt_penaltyC2Unicast_z z_mc n m).const_add
    (penaltyC2Unicast z)).const_mul μ₂
  have h_c3 := ((hasDerivAt_penaltyC3Unicast_z θ_mc z_mc n m).const_add
    (penaltyC3Unicast θ z)).const_mul μ₃
  refine (h_ws.add (((h_c1.add h_c2).add h_c3).const_mul X)).congr_deriv ?_
  rw [partialCombinedPenaltyMulticastZ_def]
  ring

/-- Whenever $T > \tau$, $T > 0$, $p_{\mathrm{dl}} > 0$, $L > 0$, $\theta_{n,u} > 0$,
$\lambda_{n,i,k} > 0$, $U_{i,k}(\boldsymbol{\theta}) > 0$, and $V_{i,k}(\boldsymbol{\theta}) > 0$,
the cross-interference partial derivative
$\frac{\partial \mathrm{SE}_{i,k}(\boldsymbol{\theta})}{\partial \theta_{n,u}}$ is strictly
negative. -/
theorem partialMulticastSEByTheta_neg [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (n : N) (u : U) (i : M) (k : K i)
    (hT : 0 < T) (hTτ : τ < T) (hp_dl : 0 < p_dl) (hL : 0 < L)
    (hθ : 0 < θ n u) (hlam : 0 < lam_mc n i k)
    (hU : 0 < multicastSignalNum p_dl L ξ ζ θ_mc i k)
    (hV : 0 < multicastInterfDenom p_dl L lam_mc θ θ_mc i k) :
    partialMulticastSEByTheta T τ p_dl L lam_mc ξ ζ θ θ_mc n u i k < 0 := by
  rw [partialMulticastSEByTheta_def]
  set U_ik := multicastSignalNum p_dl L ξ ζ θ_mc i k
  set V_ik := multicastInterfDenom p_dl L lam_mc θ θ_mc i k
  set dV_ik := 2 * p_dl * L * θ n u * lam_mc n i k
  have hdV : 0 < dV_ik := by positivity
  have hcoeff : 0 < (T - τ) / (T * Real.log 2) :=
    div_pos (sub_pos.mpr hTτ) (mul_pos hT (Real.log_pos (by norm_num)))
  exact mul_neg_of_pos_of_neg hcoeff
    (sub_neg.mpr (div_lt_div_of_pos_left hdV hV (lt_add_of_pos_left V_ik hU)))

private lemma witness_standing_eval
    (β γ a θ z : Unit → Unit → ℝ) (lam_mc ξ : Unit → Unit → Unit → ℝ)
    (ζ a_mc θ_mc z_mc : Unit → Unit → ℝ)
    (hβ : β = fun _ _ ↦ 1) (hlam : lam_mc = fun _ _ _ ↦ 1)
    (hγ : γ = fun n u ↦ unicastEstVar 2 1 (β n u))
    (hξ : ξ = fun n m k ↦
      multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m) k)
    (hζ : ζ = fun n m ↦
      multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m))
    (ha : a = fun _ _ ↦ 1) (ham : a_mc = fun _ _ ↦ 1)
    (hθ : θ = fun _ _ ↦ 1 / 4) (hθm : θ_mc = fun _ _ ↦ 1 / 4)
    (hz : z = fun _ _ ↦ 1) (hzm : z_mc = fun _ _ ↦ 1) :
    InConvexFeasibleSet (L := 4) (K_max := 2) θ θ_mc z z_mc ∧
    IsFeasibleTheta (K := fun _ : Unit ↦ Unit)
      200 2 1 4 (1 / 4) (1 / 4) 2 β lam_mc γ ξ ζ a a_mc θ θ_mc ∧
    0 < unicastSignalNum 1 4 γ θ () ∧
    0 < unicastInterfDenom 1 4 β θ θ_mc () ∧
    0 < multicastSignalNum (K := fun _ : Unit ↦ Unit) 1 4 ξ ζ θ_mc () () ∧
    0 < multicastInterfDenom (K := fun _ : Unit ↦ Unit) 1 4 lam_mc θ θ_mc () () ∧
    max (0 : ℝ) (1 / 4 - unicastSETheta 200 2 1 4 β γ θ θ_mc ()) = 0 ∧
    max (0 : ℝ)
      (1 / 4 - multicastSETheta (K := fun _ : Unit ↦ Unit)
        200 2 1 4 lam_mc ξ ζ θ θ_mc () ()) = 0 := by
  subst hβ hlam hγ hξ hζ ha ham hθ hθm hz hzm
  have hγ : unicastEstVar 2 1 (1 : ℝ) = 2 / 3 := by simp [unicastEstVar_def]; norm_num
  have hξ :
      multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := ())
        2 1 (fun _ : Unit ↦ (1 : ℝ)) () = 2 / 3 := by
    simp [multicastUserEstVar_def]; norm_num
  have hζ :
      multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := ())
        2 1 (fun _ : Unit ↦ (1 : ℝ)) = 2 / 3 := by
    simp only [multicastGroupEstVar_def, Fintype.sum_unique, mul_one]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hU_u : unicastSignalNum (N := Unit) 1 4
      (fun _ _ ↦ unicastEstVar 2 1 (1 : ℝ)) (fun _ _ ↦ 1 / 4) () = 2 / 3 := by
    rw [unicastSignalNum_def]
    simp only [Fintype.sum_unique, hγ]
    rw [Real.sqrt_one, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV_u : unicastInterfDenom (N := Unit) (U := Unit) (M := Unit) 1 4
      (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) () = 3 / 2 := by
    rw [unicastInterfDenom_def]
    simp only [Fintype.sum_unique]
    norm_num
  have hU_m : multicastSignalNum (N := Unit) (K := fun _ : Unit ↦ Unit) 1 4
      (fun _ m k ↦ multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1) k)
      (fun _ m ↦ multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1))
      (fun _ _ ↦ 1 / 4) () () = 2 / 3 := by
    rw [multicastSignalNum_def]
    simp only [Fintype.sum_unique, hξ, hζ]
    rw [Real.sqrt_one, one_mul, mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hV_m : multicastInterfDenom (N := Unit) (U := Unit) (M := Unit) (K := fun _ : Unit ↦ Unit)
      1 4 (fun _ _ _ ↦ 1) (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) () () = 3 / 2 := by
    rw [multicastInterfDenom_def]
    simp only [Fintype.sum_unique]
    norm_num
  have h_log_lower :
      (1 / 4 : ℝ) ≤ (200 - 2) / 200 * (Real.log (1 + (2 / 3) / (3 / 2)) / Real.log 2) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq : Real.log 2 ≤ 2 * Real.log (13 / 9) := by
      rw [show (2 : ℝ) * Real.log (13 / 9) = Real.log ((13 / 9 : ℝ) ^ (2 : ℕ)) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hdiv : (1 / 2 : ℝ) ≤ Real.log (1 + (2 / 3) / (3 / 2)) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have heq : (1 + (2 / 3 : ℝ) / (3 / 2)) = 13 / 9 := by norm_num
      rw [heq]
      linarith
    nlinarith
  have h_se_u : (1 / 4 : ℝ) ≤ unicastSETheta (N := Unit) (U := Unit) (M := Unit)
      200 2 1 4 (fun _ _ ↦ 1)
      (fun _ _ ↦ unicastEstVar 2 1 (1 : ℝ)) (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) () := by
    rw [unicastSETheta_def, spectralEfficiency_def, unicastSINRTheta_def, hU_u, hV_u]
    exact h_log_lower
  have h_se_m :
      (1 / 4 : ℝ) ≤ multicastSETheta (N := Unit) (U := Unit) (M := Unit) (K := fun _ : Unit ↦ Unit)
        200 2 1 4 (fun _ _ _ ↦ 1)
        (fun _ m k ↦ multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1) k)
        (fun _ m ↦ multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1))
        (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) () () := by
    rw [multicastSETheta_def, spectralEfficiency_def, multicastSINRTheta_def, hU_m, hV_m]
    exact h_log_lower
  have h_convex : InConvexFeasibleSet (N := Unit) (U := Unit) (M := Unit) (L := 4) (K_max := 2)
      (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ <;> norm_num
  have h_feas : IsFeasibleTheta (N := Unit) (U := Unit) (M := Unit) (K := fun _ : Unit ↦ Unit)
      200 2 1 4 (1 / 4) (1 / 4) 2
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ ↦ unicastEstVar 2 1 (1 : ℝ))
      (fun _ m k ↦ multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1) k)
      (fun _ m ↦ multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (fun _ ↦ 1))
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 1 / 4) (fun _ _ ↦ 1 / 4) :=
    { binary := (isBinaryAssociation_iff _ _).mpr ⟨fun _ _ ↦ Or.inr rfl, fun _ _ ↦ Or.inr rfl⟩
      zero_unicast := fun _ _ ha ↦ by norm_num at ha
      zero_multicast := fun _ _ ha ↦ by norm_num at ha
      c1_unicast := fun _ ↦ h_se_u
      c1_multicast := fun _ _ ↦ h_se_m
      c2_unicast := fun _ _ ↦ by norm_num
      c2_multicast := fun _ _ ↦ by norm_num
      c3_power := fun _ ↦ by simp; norm_num
      c4_unicast := fun _ ↦ by simp
      c4_multicast := fun _ ↦ by simp
      c5_capacity := fun _ ↦ by simp; norm_num }
  refine ⟨h_convex, h_feas, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU_u]; norm_num
  · rw [hV_u]; norm_num
  · rw [hU_m]; norm_num
  · rw [hV_m]; norm_num
  · exact max_eq_left (by linarith)
  · exact max_eq_left (by linarith)

/-- Concrete counterexample witness on a 1-AP, 1-unicast-user, 1-multicast-group, 1-multicast-user
system satisfying all Section II–III standing hypotheses ($U + M \le \tau < T$, $L = 4 \ge 1$,
$1 \le K_{\max} \le U + M$, $w_1 + w_2 = 1$ with $w_1 = w_2 = 1/2$, §II-A MMSE variances
$\gamma, \xi, \zeta$, positive QoS thresholds, `InConvexFeasibleSet`, and `IsFeasibleTheta`),
demonstrating that `partialMulticastSEByTheta ≠ 0`, that `partialApgObjectiveTheta` strictly
differs from Equation (28) (`partialApgObjectiveThetaPaper`), and that
`partialApgObjectiveThetaPaper` is not a valid `HasDerivAt` of `apgObjective` wrt
$\theta_{n,u}$. -/
theorem partialMulticastSEByTheta_ne_zero_witness :
    let β : Unit → Unit → ℝ := fun _ _ ↦ 1
    let lam_mc : Unit → Unit → Unit → ℝ := fun _ _ _ ↦ 1
    let γ : Unit → Unit → ℝ := fun n u ↦ unicastEstVar 2 1 (β n u)
    let ξ : Unit → Unit → Unit → ℝ :=
      fun n m k ↦ multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m) k
    let ζ : Unit → Unit → ℝ :=
      fun n m ↦ multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m)
    let a : Unit → Unit → ℝ := fun _ _ ↦ 1
    let a_mc : Unit → Unit → ℝ := fun _ _ ↦ 1
    let θ : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    let θ_mc : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    let z : Unit → Unit → ℝ := fun _ _ ↦ 1
    let z_mc : Unit → Unit → ℝ := fun _ _ ↦ 1
    InConvexFeasibleSet (L := 4) (K_max := 2) θ θ_mc z z_mc ∧
    IsFeasibleTheta (K := fun _ : Unit ↦ Unit)
      200 2 1 4 (1 / 4) (1 / 4) 2 β lam_mc γ ξ ζ a a_mc θ θ_mc ∧
    partialMulticastSEByTheta (K := fun _ : Unit ↦ Unit)
      200 2 1 4 lam_mc ξ ζ θ θ_mc () () () () ≠ 0 ∧
    partialApgObjectiveTheta (K := fun _ : Unit ↦ Unit)
      (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z () () ≠
    partialApgObjectiveThetaPaper (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 β γ θ θ_mc z () () ∧
    ¬ HasDerivAt
        (fun t : ℝ ↦ apgObjective (K := fun _ : Unit ↦ Unit)
          (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
          β lam_mc γ ξ ζ (update2D θ () () t) θ_mc z z_mc)
        (partialApgObjectiveThetaPaper (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 β γ θ θ_mc z () ())
        (θ () ()) := by
  intro β lam_mc γ ξ ζ a a_mc θ θ_mc z z_mc
  rcases witness_standing_eval β γ a θ z lam_mc ξ ζ a_mc θ_mc z_mc
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨h_convex, h_feas, _hUu, hVu, hUm, hVm, _hmax_u, hmax_m⟩
  have h_neg : partialMulticastSEByTheta (K := fun _ : Unit ↦ Unit)
      200 2 1 4 lam_mc ξ ζ θ θ_mc () () () () < 0 :=
    partialMulticastSEByTheta_neg 200 2 1 4 lam_mc ξ ζ θ θ_mc () () () ()
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [θ]) (by simp [lam_mc]) hUm hVm
  have h_ne :
      partialApgObjectiveTheta (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z () () ≠
      partialApgObjectiveThetaPaper (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 β γ θ θ_mc z () () := by
    rw [partialApgObjectiveTheta_def]
    rw [Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique, hmax_m]
    linarith
  have h_deriv : HasDerivAt
      (fun t : ℝ ↦ apgObjective (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
        β lam_mc γ ξ ζ (update2D θ () () t) θ_mc z z_mc)
      (partialApgObjectiveTheta (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z () ())
      (θ () ()) :=
    hasDerivAt_apgObjective_theta (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
      β γ lam_mc ξ ζ θ z θ_mc z_mc () () (fun _ ↦ hVu) (fun _ _ ↦ hVm)
  exact ⟨h_convex, h_feas, ne_of_lt h_neg, h_ne, fun h_paper ↦ h_ne (h_deriv.unique h_paper)⟩

/-- Concrete counterexample witness on a 1-AP, 1-unicast-user, 1-multicast-group, 1-multicast-user
system satisfying all Section II–III standing hypotheses ($U + M \le \tau < T$, $L = 4 \ge 1$,
$1 \le K_{\max} \le U + M$, $w_1 + w_2 = 1$ with $w_1 = w_2 = 1/2$, §II-A MMSE variances
$\gamma, \xi, \zeta$, positive QoS thresholds, `InConvexFeasibleSet`, and `IsFeasibleTheta`),
demonstrating that `partialUnicastSEByThetaMc ≠ 0`, that `partialApgObjectiveThetaMc` strictly
differs from Equation (34) (`partialApgObjectiveThetaMcPaper`), and that
`partialApgObjectiveThetaMcPaper` is not a valid `HasDerivAt` of `apgObjective` wrt
$\bar{\theta}_{n,m}$. -/
theorem partialUnicastSEByThetaMc_ne_zero_witness :
    let β : Unit → Unit → ℝ := fun _ _ ↦ 1
    let lam_mc : Unit → Unit → Unit → ℝ := fun _ _ _ ↦ 1
    let γ : Unit → Unit → ℝ := fun n u ↦ unicastEstVar 2 1 (β n u)
    let ξ : Unit → Unit → Unit → ℝ :=
      fun n m k ↦ multicastUserEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m) k
    let ζ : Unit → Unit → ℝ :=
      fun n m ↦ multicastGroupEstVar (K := fun _ : Unit ↦ Unit) (m := m) 2 1 (lam_mc n m)
    let a : Unit → Unit → ℝ := fun _ _ ↦ 1
    let a_mc : Unit → Unit → ℝ := fun _ _ ↦ 1
    let θ : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    let θ_mc : Unit → Unit → ℝ := fun _ _ ↦ 1 / 4
    let z : Unit → Unit → ℝ := fun _ _ ↦ 1
    let z_mc : Unit → Unit → ℝ := fun _ _ ↦ 1
    InConvexFeasibleSet (L := 4) (K_max := 2) θ θ_mc z z_mc ∧
    IsFeasibleTheta (K := fun _ : Unit ↦ Unit)
      200 2 1 4 (1 / 4) (1 / 4) 2 β lam_mc γ ξ ζ a a_mc θ θ_mc ∧
    partialUnicastSEByThetaMc 200 2 1 4 β γ θ θ_mc () () () ≠ 0 ∧
    partialApgObjectiveThetaMc (K := fun _ : Unit ↦ Unit)
      (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z_mc () () ≠
    partialApgObjectiveThetaMcPaper (K := fun _ : Unit ↦ Unit)
      (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 lam_mc ξ ζ θ θ_mc z_mc () () ∧
    ¬ HasDerivAt
        (fun t : ℝ ↦ apgObjective (K := fun _ : Unit ↦ Unit)
          (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
          β lam_mc γ ξ ζ θ (update2D θ_mc () () t) z z_mc)
        (partialApgObjectiveThetaMcPaper (K := fun _ : Unit ↦ Unit)
          (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 lam_mc ξ ζ θ θ_mc z_mc () ())
        (θ_mc () ()) := by
  intro β lam_mc γ ξ ζ a a_mc θ θ_mc z z_mc
  rcases witness_standing_eval β γ a θ z lam_mc ξ ζ a_mc θ_mc z_mc
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨h_convex, h_feas, hUu, hVu, _hUm, hVm, hmax_u, _hmax_m⟩
  have h_neg : partialUnicastSEByThetaMc 200 2 1 4 β γ θ θ_mc () () () < 0 := by
    rw [partialUnicastSEByThetaMc_def]
    have hdV : (0 : ℝ) < 2 * 1 * 4 * θ_mc () () * β () () := by norm_num [θ_mc, β]
    have hcoeff : (0 : ℝ) < (200 - 2) / (200 * Real.log 2) :=
      div_pos (by norm_num) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    exact mul_neg_of_pos_of_neg hcoeff
      (sub_neg.mpr (div_lt_div_of_pos_left hdV hVu (lt_add_of_pos_left _ hUu)))
  have h_ne :
      partialApgObjectiveThetaMc (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z_mc () () ≠
      partialApgObjectiveThetaMcPaper (K := fun _ : Unit ↦ Unit)
        (1 / 2) 200 2 1 4 (1 / 4) 1 1 1 lam_mc ξ ζ θ θ_mc z_mc () () := by
    rw [partialApgObjectiveThetaMc_def]
    rw [Fintype.sum_unique, Fintype.sum_unique, hmax_u]
    linarith
  have h_deriv : HasDerivAt
      (fun t : ℝ ↦ apgObjective (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
        β lam_mc γ ξ ζ θ (update2D θ_mc () () t) z z_mc)
      (partialApgObjectiveThetaMc (K := fun _ : Unit ↦ Unit)
        (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 β γ lam_mc ξ ζ θ θ_mc z_mc () ())
      (θ_mc () ()) :=
    hasDerivAt_apgObjective_theta_mc (1 / 2) (1 / 2) 200 2 1 4 (1 / 4) (1 / 4) 1 1 1 1
      β γ lam_mc ξ ζ θ z θ_mc z_mc () () (by norm_num) (fun _ ↦ hVu) (fun _ _ ↦ hVm)
  exact ⟨h_convex, h_feas, ne_of_lt h_neg, h_ne, fun h_paper ↦ h_ne (h_deriv.unique h_paper)⟩

/-! ### Full Multivariable Fréchet Derivative and Euclidean Gradient on `APGPoint` -/

/-- Under non-negative downlink power, antenna count, and large-scale fading gains, every
unicast interference denominator satisfies $V_i(\boldsymbol{\theta}) \ge 1$. -/
lemma unicastInterfDenom_ge_one [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (β : N → U → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (i : U)
    (hp_dl : 0 ≤ p_dl) (hL : 0 ≤ L) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u) :
    1 ≤ unicastInterfDenom p_dl L β θ θ_mc i := by
  rw [unicastInterfDenom_def]
  have h1 : 0 ≤ p_dl * L * ∑ u' : U, ∑ n : N, (θ n u') ^ 2 * β n i :=
    mul_nonneg (mul_nonneg hp_dl hL)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (sq_nonneg _) (hβ n i))
  have h2 : 0 ≤ p_dl * L * ∑ m : M, ∑ n : N, (θ_mc n m) ^ 2 * β n i :=
    mul_nonneg (mul_nonneg hp_dl hL)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (sq_nonneg _) (hβ n i))
  linarith

/-- Under non-negative downlink power, antenna count, and large-scale fading gains, every
multicast interference denominator satisfies $V_{i,k}(\boldsymbol{\theta}) \ge 1$. -/
lemma multicastInterfDenom_ge_one [Fintype N] [Fintype U] [Fintype M]
    (p_dl L : ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (θ : N → U → ℝ) (θ_mc : N → M → ℝ) (i : M) (k : K i)
    (hp_dl : 0 ≤ p_dl) (hL : 0 ≤ L) (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    1 ≤ multicastInterfDenom p_dl L lam_mc θ θ_mc i k := by
  rw [multicastInterfDenom_def]
  have h1 : 0 ≤ p_dl * L * ∑ m' : M, ∑ n : N, (θ_mc n m') ^ 2 * lam_mc n i k :=
    mul_nonneg (mul_nonneg hp_dl hL)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (sq_nonneg _) (hlam n i k))
  have h2 : 0 ≤ p_dl * L * ∑ u : U, ∑ n : N, (θ n u) ^ 2 * lam_mc n i k :=
    mul_nonneg (mul_nonneg hp_dl hL)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (sq_nonneg _) (hlam n i k))
  linarith

private lemma differentiable_sq_max_zero : Differentiable ℝ (fun t : ℝ ↦ (max 0 t) ^ 2) :=
  fun t ↦ (hasDerivAt_sq_max_zero t).differentiableAt

private lemma differentiableAt_thetaPart (x : APGPoint N U M) (n : N) (u : U) :
    DifferentiableAt ℝ (fun y : APGPoint N U M ↦ thetaPart y n u) x := by
  simp_rw [thetaPart_def]
  exact (EuclideanSpace.proj (ι := APGIndex N U M) (𝕜 := ℝ) (Sum.inl (n, u))).differentiableAt

private lemma differentiableAt_thetaMcPart (x : APGPoint N U M) (n : N) (m : M) :
    DifferentiableAt ℝ (fun y : APGPoint N U M ↦ thetaMcPart y n m) x := by
  simp_rw [thetaMcPart_def]
  exact (EuclideanSpace.proj (ι := APGIndex N U M) (𝕜 := ℝ)
    (Sum.inr (Sum.inl (n, m)))).differentiableAt

private lemma differentiableAt_zPart (x : APGPoint N U M) (n : N) (u : U) :
    DifferentiableAt ℝ (fun y : APGPoint N U M ↦ zPart y n u) x := by
  simp_rw [zPart_def]
  exact (EuclideanSpace.proj (ι := APGIndex N U M) (𝕜 := ℝ)
    (Sum.inr (Sum.inr (Sum.inl (n, u))))).differentiableAt

private lemma differentiableAt_zMcPart (x : APGPoint N U M) (n : N) (m : M) :
    DifferentiableAt ℝ (fun y : APGPoint N U M ↦ zMcPart y n m) x := by
  simp_rw [zMcPart_def]
  exact (EuclideanSpace.proj (ι := APGIndex N U M) (𝕜 := ℝ)
    (Sum.inr (Sum.inr (Sum.inr (n, m))))).differentiableAt

private lemma differentiableAt_unicastSETheta_euclid [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (β γ : N → U → ℝ) (x : APGPoint N U M) (i : U)
    (hV : 0 < unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i) :
    DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ unicastSETheta T τ p_dl L β γ (thetaPart y) (thetaMcPart y) i)
      x := by
  simp_rw [unicastSETheta_def, spectralEfficiency_def, unicastSINRTheta_def]
  have hU_diff : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ unicastSignalNum p_dl L γ (thetaPart y) i) x := by
    simp_rw [unicastSignalNum_def]
    exact (((DifferentiableAt.fun_sum fun n _ ↦
      (differentiableAt_thetaPart x n i).mul_const _).const_mul _).pow 2)
  have hV_diff : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ unicastInterfDenom p_dl L β (thetaPart y) (thetaMcPart y) i) x := by
    simp_rw [unicastInterfDenom_def]
    have h1 : DifferentiableAt ℝ
        (fun y : APGPoint N U M ↦ ∑ u' : U, ∑ n : N, (thetaPart y n u') ^ 2 * β n i) x :=
      DifferentiableAt.fun_sum fun u' _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((differentiableAt_thetaPart x n u').pow 2).mul_const _
    have h2 : DifferentiableAt ℝ
        (fun y : APGPoint N U M ↦ ∑ m : M, ∑ n : N, (thetaMcPart y n m) ^ 2 * β n i) x :=
      DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((differentiableAt_thetaMcPart x n m).pow 2).mul_const _
    exact ((h1.const_mul _).add (h2.const_mul _)).add_const _
  have hU_nonneg : 0 ≤ unicastSignalNum p_dl L γ (thetaPart x) i :=
    unicastSignalNum_nonneg p_dl L γ (thetaPart x) i
  have h_pos : 0 < 1 + unicastSignalNum p_dl L γ (thetaPart x) i /
      unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i := by
    have : 0 ≤ unicastSignalNum p_dl L γ (thetaPart x) i /
        unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i :=
      div_nonneg hU_nonneg (le_of_lt hV)
    linarith
  have h_div : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ unicastSignalNum p_dl L γ (thetaPart y) i /
        unicastInterfDenom p_dl L β (thetaPart y) (thetaMcPart y) i) x := by
    simp_rw [div_eq_mul_inv]
    exact hU_diff.fun_mul (hV_diff.fun_inv (ne_of_gt hV))
  have h_log : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ Real.log (1 + unicastSignalNum p_dl L γ (thetaPart y) i /
        unicastInterfDenom p_dl L β (thetaPart y) (thetaMcPart y) i)) x :=
    (h_div.const_add 1).log (ne_of_gt h_pos)
  have h_log2 : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ Real.log (1 + unicastSignalNum p_dl L γ (thetaPart y) i /
        unicastInterfDenom p_dl L β (thetaPart y) (thetaMcPart y) i) / Real.log 2) x :=
    (h_log.mul_const (Real.log 2)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
  exact h_log2.const_mul ((T - τ) / T)

private lemma differentiableAt_multicastSETheta_euclid [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L : ℝ) (lam_mc ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (x : APGPoint N U M) (i : M) (k : K i)
    (hV : 0 < multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k) :
    DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦
        multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaPart y) (thetaMcPart y) i k) x := by
  simp_rw [multicastSETheta_def, spectralEfficiency_def, multicastSINRTheta_def]
  have hU_diff : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ multicastSignalNum p_dl L ξ ζ (thetaMcPart y) i k) x := by
    simp_rw [multicastSignalNum_def]
    exact (((DifferentiableAt.fun_sum fun n _ ↦
      (differentiableAt_thetaMcPart x n i).mul_const _).const_mul _).pow 2)
  have hV_diff : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦
        multicastInterfDenom p_dl L lam_mc (thetaPart y) (thetaMcPart y) i k) x := by
    simp_rw [multicastInterfDenom_def]
    have h1 : DifferentiableAt ℝ
        (fun y : APGPoint N U M ↦ ∑ m' : M, ∑ n : N, (thetaMcPart y n m') ^ 2 * lam_mc n i k) x :=
      DifferentiableAt.fun_sum fun m' _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((differentiableAt_thetaMcPart x n m').pow 2).mul_const _
    have h2 : DifferentiableAt ℝ
        (fun y : APGPoint N U M ↦ ∑ u : U, ∑ n : N, (thetaPart y n u) ^ 2 * lam_mc n i k) x :=
      DifferentiableAt.fun_sum fun u _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((differentiableAt_thetaPart x n u).pow 2).mul_const _
    exact ((h1.const_mul _).add (h2.const_mul _)).add_const _
  have hU_nonneg : 0 ≤ multicastSignalNum p_dl L ξ ζ (thetaMcPart x) i k :=
    multicastSignalNum_nonneg p_dl L ξ ζ (thetaMcPart x) i k
  have h_pos : 0 < 1 + multicastSignalNum p_dl L ξ ζ (thetaMcPart x) i k /
      multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k := by
    have : 0 ≤ multicastSignalNum p_dl L ξ ζ (thetaMcPart x) i k /
        multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k :=
      div_nonneg hU_nonneg (le_of_lt hV)
    linarith
  have h_div : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ multicastSignalNum p_dl L ξ ζ (thetaMcPart y) i k /
        multicastInterfDenom p_dl L lam_mc (thetaPart y) (thetaMcPart y) i k) x := by
    simp_rw [div_eq_mul_inv]
    exact hU_diff.fun_mul (hV_diff.fun_inv (ne_of_gt hV))
  have h_log : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ Real.log (1 + multicastSignalNum p_dl L ξ ζ (thetaMcPart y) i k /
        multicastInterfDenom p_dl L lam_mc (thetaPart y) (thetaMcPart y) i k)) x :=
    (h_div.const_add 1).log (ne_of_gt h_pos)
  have h_log2 : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ Real.log (1 + multicastSignalNum p_dl L ξ ζ (thetaMcPart y) i k /
        multicastInterfDenom p_dl L lam_mc (thetaPart y) (thetaMcPart y) i k) / Real.log 2) x :=
    (h_log.mul_const (Real.log 2)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)
  exact h_log2.const_mul ((T - τ) / T)

/-- Total Fréchet differentiability of the penalized APG objective `apgObjEuclidean` at any point
`x : APGPoint N U M` where all unicast and multicast interference denominators are strictly
positive. -/
theorem differentiableAt_apgObjEuclidean [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (x : APGPoint N U M)
    (hVu : ∀ i : U, 0 < unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i)
    (hVm : ∀ i : M, ∀ k : K i,
      0 < multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k) :
    DifferentiableAt ℝ
      (apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ) x := by
  change DifferentiableAt ℝ (fun y : APGPoint N U M ↦
    apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ y) x
  simp_rw [apgObjEuclidean_def, apgObjective_def]
  have h_ws : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦
        weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ (thetaPart y) (thetaMcPart y)) x := by
    simp_rw [weightedSumSETheta_def]
    exact ((DifferentiableAt.fun_sum fun i _ ↦
      differentiableAt_unicastSETheta_euclid T τ p_dl L β γ x i (hVu i)).const_mul w₁).add
      ((DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun k _ ↦
        differentiableAt_multicastSETheta_euclid T τ p_dl L lam_mc ξ ζ x i k
          (hVm i k)).const_mul w₂)
  have h_c1u : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦
        penaltyC1Unicast T τ p_dl L SE_QoS β γ (thetaPart y) (thetaMcPart y)) x := by
    simp_rw [penaltyC1Unicast_def]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (differentiable_sq_max_zero _).comp x
        ((differentiableAt_const _).sub
          (differentiableAt_unicastSETheta_euclid T τ p_dl L β γ x i (hVu i)))
  have h_c1m : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦
        penaltyC1Multicast T τ p_dl L SE_mc_QoS lam_mc ξ ζ (thetaPart y) (thetaMcPart y)) x := by
    simp_rw [penaltyC1Multicast_def]
    exact DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      (differentiable_sq_max_zero _).comp x
        ((differentiableAt_const _).sub
          (differentiableAt_multicastSETheta_euclid T τ p_dl L lam_mc ξ ζ x i k (hVm i k)))
  have h_c2u : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ penaltyC2Unicast (zPart y)) x := by
    simp_rw [penaltyC2Unicast_def]
    exact DifferentiableAt.fun_sum fun u _ ↦ DifferentiableAt.fun_sum fun n _ ↦
      ((differentiableAt_zPart x n u).pow 2).sub ((differentiableAt_zPart x n u).pow 4)
  have h_c2m : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ penaltyC2Multicast (zMcPart y)) x := by
    simp_rw [penaltyC2Multicast_def]
    exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
      ((differentiableAt_zMcPart x n m).pow 2).sub ((differentiableAt_zMcPart x n m).pow 4)
  have h_c3u : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ penaltyC3Unicast (thetaPart y) (zPart y)) x := by
    simp_rw [penaltyC3Unicast_def]
    refine DifferentiableAt.fun_sum fun u _ ↦ ?_
    refine ((differentiable_sq_max_zero _).comp x ((differentiableAt_const _).sub
      (DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_zPart x n u).pow 2))).add
      (DifferentiableAt.fun_sum fun n _ ↦ (differentiable_sq_max_zero _).comp x
        (((differentiableAt_thetaPart x n u).pow 2).sub ((differentiableAt_zPart x n u).pow 2)))
  have h_c3m : DifferentiableAt ℝ
      (fun y : APGPoint N U M ↦ penaltyC3Multicast (thetaMcPart y) (zMcPart y)) x := by
    simp_rw [penaltyC3Multicast_def]
    refine DifferentiableAt.fun_sum fun m _ ↦ ?_
    refine ((differentiable_sq_max_zero _).comp x ((differentiableAt_const _).sub
      (DifferentiableAt.fun_sum fun n _ ↦ (differentiableAt_zMcPart x n m).pow 2))).add
      (DifferentiableAt.fun_sum fun n _ ↦ (differentiable_sq_max_zero _).comp x
        (((differentiableAt_thetaMcPart x n m).pow 2).sub
          ((differentiableAt_zMcPart x n m).pow 2)))
  exact h_ws.neg.add ((((h_c1u.add h_c1m).const_mul μ₁).add
    ((h_c2u.add h_c2m).const_mul μ₂)).add ((h_c3u.add h_c3m).const_mul μ₃) |>.const_mul X)

private lemma coord_add_smul_single [DecidableEq N] [DecidableEq U] [DecidableEq M]
    (x : APGPoint N U M) (i j : APGIndex N U M) (t : ℝ) :
    (x + (t - x i) • EuclideanSpace.single i (1 : ℝ)) j = if j = i then t else x j := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Multivariable Fréchet derivative of `apgObjEuclidean` at `x : APGPoint N U M`, given by
pairing against `gradApgObjective ... x` via `InnerProductSpace.toDual`. -/
theorem hasFDerivAt_apgObjEuclidean [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (x : APGPoint N U M)
    (hp_dl : 0 ≤ p_dl)
    (hVu : ∀ i : U, 0 < unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i)
    (hVm : ∀ i : M, ∀ k : K i,
      0 < multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k) :
    HasFDerivAt
      (apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
      (InnerProductSpace.toDual ℝ (APGPoint N U M)
        (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x))
      x := by
  classical
  set f := apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
  set g := gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x
  have hf_diff : DifferentiableAt ℝ f x :=
    differentiableAt_apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ x hVu hVm
  have h_basis : ∀ i : APGIndex N U M,
      fderiv ℝ f x (EuclideanSpace.single i 1) =
        InnerProductSpace.toDual ℝ (APGPoint N U M) g (EuclideanSpace.single i 1) := by
    intro i
    let γ_curve : ℝ → APGPoint N U M := fun t ↦ x + (t - x i) • EuclideanSpace.single i (1 : ℝ)
    have hγ_at : γ_curve (x i) = x := by simp [γ_curve]
    have hγ_deriv : HasDerivAt γ_curve (EuclideanSpace.single i (1 : ℝ)) (x i) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - x i) • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) (x i) :=
        ((hasDerivAt_id (x i)).sub_const (x i)).smul_const (EuclideanSpace.single i (1 : ℝ))
      rw [one_smul] at h1
      exact h1.const_add x
    have h_chain : HasDerivAt (fun t : ℝ ↦ f (γ_curve t))
        (fderiv ℝ f x (EuclideanSpace.single i 1)) (x i) := by
      have h_fderiv : HasFDerivAt f (fderiv ℝ f x) (γ_curve (x i)) := by
        rw [hγ_at]; exact hf_diff.hasFDerivAt
      exact h_fderiv.comp_hasDerivAt (x i) hγ_deriv
    have h_dual : InnerProductSpace.toDual ℝ (APGPoint N U M) g (EuclideanSpace.single i 1) =
        g i := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
      simp
    rw [h_dual]
    rcases i with ⟨n, u⟩ | ⟨n, m⟩ | ⟨n, u⟩ | ⟨n, m⟩
    · have h_th : ∀ t : ℝ, thetaPart (γ_curve t) = update2D (thetaPart x) n u t := by
        intro t; ext n' u'; rw [thetaPart_def, coord_add_smul_single, update2D_apply]
        by_cases hnu : n' = n ∧ u' = u
        · simp [hnu.1, hnu.2]
        · have hne : (Sum.inl (n', u') : APGIndex N U M) ≠ Sum.inl (n, u) := by
            intro heq; apply hnu; cases heq; exact ⟨rfl, rfl⟩
          simp [hnu, hne, thetaPart_def]
      have h_tm : ∀ t : ℝ, thetaMcPart (γ_curve t) = thetaMcPart x := by
        intro t; ext n' m'; rw [thetaMcPart_def, coord_add_smul_single]
        simp [thetaMcPart_def]
      have h_z : ∀ t : ℝ, zPart (γ_curve t) = zPart x := by
        intro t; ext n' u'; rw [zPart_def, coord_add_smul_single]; simp [zPart_def]
      have h_zm : ∀ t : ℝ, zMcPart (γ_curve t) = zMcPart x := by
        intro t; ext n' m'; rw [zMcPart_def, coord_add_smul_single]; simp [zMcPart_def]
      have h_fun : (fun t : ℝ ↦ f (γ_curve t)) =
          fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
            (update2D (thetaPart x) n u t) (thetaMcPart x) (zPart x) (zMcPart x) := by
        ext t; simp only [f, apgObjEuclidean_def, h_th, h_tm, h_z, h_zm]
      have h_part := hasDerivAt_apgObjective_theta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
        β γ lam_mc ξ ζ (thetaPart x) (zPart x) (thetaMcPart x) (zMcPart x) n u hVu hVm
      rw [← thetaPart_def] at h_chain
      rw [h_fun] at h_chain
      rw [h_chain.unique h_part, ← thetaPart_def]
      simp [g, gradApgObjective_def]
    · have h_th : ∀ t : ℝ, thetaPart (γ_curve t) = thetaPart x := by
        intro t; ext n' u'; rw [thetaPart_def, coord_add_smul_single]; simp [thetaPart_def]
      have h_tm : ∀ t : ℝ, thetaMcPart (γ_curve t) = update2D (thetaMcPart x) n m t := by
        intro t; ext n' m'; rw [thetaMcPart_def, coord_add_smul_single, update2D_apply]
        by_cases hnm : n' = n ∧ m' = m
        · simp [hnm.1, hnm.2]
        · have hne : (Sum.inr (Sum.inl (n', m')) : APGIndex N U M) ≠
              Sum.inr (Sum.inl (n, m)) := by
            intro heq; apply hnm; cases heq; exact ⟨rfl, rfl⟩
          simp [hnm, hne, thetaMcPart_def]
      have h_z : ∀ t : ℝ, zPart (γ_curve t) = zPart x := by
        intro t; ext n' u'; rw [zPart_def, coord_add_smul_single]; simp [zPart_def]
      have h_zm : ∀ t : ℝ, zMcPart (γ_curve t) = zMcPart x := by
        intro t; ext n' m'; rw [zMcPart_def, coord_add_smul_single]; simp [zMcPart_def]
      have h_fun : (fun t : ℝ ↦ f (γ_curve t)) =
          fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
            (thetaPart x) (update2D (thetaMcPart x) n m t) (zPart x) (zMcPart x) := by
        ext t; simp only [f, apgObjEuclidean_def, h_th, h_tm, h_z, h_zm]
      have h_part := hasDerivAt_apgObjective_theta_mc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂
        μ₃ β γ lam_mc ξ ζ (thetaPart x) (zPart x) (thetaMcPart x) (zMcPart x) n m hp_dl hVu hVm
      rw [← thetaMcPart_def] at h_chain
      rw [h_fun] at h_chain
      rw [h_chain.unique h_part, ← thetaMcPart_def]
      simp [g, gradApgObjective_def]
    · have h_th : ∀ t : ℝ, thetaPart (γ_curve t) = thetaPart x := by
        intro t; ext n' u'; rw [thetaPart_def, coord_add_smul_single]; simp [thetaPart_def]
      have h_tm : ∀ t : ℝ, thetaMcPart (γ_curve t) = thetaMcPart x := by
        intro t; ext n' m'; rw [thetaMcPart_def, coord_add_smul_single]; simp [thetaMcPart_def]
      have h_z : ∀ t : ℝ, zPart (γ_curve t) = update2D (zPart x) n u t := by
        intro t; ext n' u'; rw [zPart_def, coord_add_smul_single, update2D_apply]
        by_cases hnu : n' = n ∧ u' = u
        · simp [hnu.1, hnu.2]
        · have hne : (Sum.inr (Sum.inr (Sum.inl (n', u'))) : APGIndex N U M) ≠
              Sum.inr (Sum.inr (Sum.inl (n, u))) := by
            intro heq; apply hnu; cases heq; exact ⟨rfl, rfl⟩
          simp [hnu, hne, zPart_def]
      have h_zm : ∀ t : ℝ, zMcPart (γ_curve t) = zMcPart x := by
        intro t; ext n' m'; rw [zMcPart_def, coord_add_smul_single]; simp [zMcPart_def]
      have h_fun : (fun t : ℝ ↦ f (γ_curve t)) =
          fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
            (thetaPart x) (thetaMcPart x) (update2D (zPart x) n u t) (zMcPart x) := by
        ext t; simp only [f, apgObjEuclidean_def, h_th, h_tm, h_z, h_zm]
      have h_part := hasDerivAt_apgObjective_z w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
        β γ lam_mc ξ ζ (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x) n u
      rw [← zPart_def] at h_chain
      rw [h_fun] at h_chain
      rw [h_chain.unique h_part, ← zPart_def]
      simp [g, gradApgObjective_def]
    · have h_th : ∀ t : ℝ, thetaPart (γ_curve t) = thetaPart x := by
        intro t; ext n' u'; rw [thetaPart_def, coord_add_smul_single]; simp [thetaPart_def]
      have h_tm : ∀ t : ℝ, thetaMcPart (γ_curve t) = thetaMcPart x := by
        intro t; ext n' m'; rw [thetaMcPart_def, coord_add_smul_single]; simp [thetaMcPart_def]
      have h_z : ∀ t : ℝ, zPart (γ_curve t) = zPart x := by
        intro t; ext n' u'; rw [zPart_def, coord_add_smul_single]; simp [zPart_def]
      have h_zm : ∀ t : ℝ, zMcPart (γ_curve t) = update2D (zMcPart x) n m t := by
        intro t; ext n' m'; rw [zMcPart_def, coord_add_smul_single, update2D_apply]
        by_cases hnm : n' = n ∧ m' = m
        · simp [hnm.1, hnm.2]
        · have hne : (Sum.inr (Sum.inr (Sum.inr (n', m'))) : APGIndex N U M) ≠
              Sum.inr (Sum.inr (Sum.inr (n, m))) := by
            intro heq; apply hnm; cases heq; exact ⟨rfl, rfl⟩
          simp [hnm, hne, zMcPart_def]
      have h_fun : (fun t : ℝ ↦ f (γ_curve t)) =
          fun t : ℝ ↦ apgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ
            (thetaPart x) (thetaMcPart x) (zPart x) (update2D (zMcPart x) n m t) := by
        ext t; simp only [f, apgObjEuclidean_def, h_th, h_tm, h_z, h_zm]
      have h_part := hasDerivAt_apgObjective_z_mc w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
        β γ lam_mc ξ ζ (thetaPart x) (thetaMcPart x) (zPart x) (zMcPart x) n m
      rw [← zMcPart_def] at h_chain
      rw [h_fun] at h_chain
      rw [h_chain.unique h_part, ← zMcPart_def]
      simp [g, gradApgObjective_def]
  have h_eq : fderiv ℝ f x = InnerProductSpace.toDual ℝ (APGPoint N U M) g := by
    ext y
    rw [← (EuclideanSpace.basisFun (APGIndex N U M) ℝ).sum_repr y]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_basis i]
  rw [← h_eq]
  exact hf_diff.hasFDerivAt

/-- Multivariable Euclidean gradient of `apgObjEuclidean` at `x : APGPoint N U M` under positive
interference denominators and non-negative downlink power. -/
theorem hasGradientAt_apgObjEuclidean [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (x : APGPoint N U M)
    (hp_dl : 0 ≤ p_dl)
    (hVu : ∀ i : U, 0 < unicastInterfDenom p_dl L β (thetaPart x) (thetaMcPart x) i)
    (hVm : ∀ i : M, ∀ k : K i,
      0 < multicastInterfDenom p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k) :
    HasGradientAt
      (apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
      (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x)
      x :=
  hasGradientAt_iff_hasFDerivAt.mpr
    (hasFDerivAt_apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
      β lam_mc γ ξ ζ x hp_dl hVu hVm)

/-- Multivariable Euclidean gradient of `apgObjEuclidean` at any point `x : APGPoint N U M`
under non-negative downlink power, antenna count, and channel gain parameters. -/
theorem hasGradientAt_apgObjEuclidean_of_nonneg [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (x : APGPoint N U M)
    (hp_dl : 0 ≤ p_dl) (hL : 0 ≤ L) (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u)
    (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    HasGradientAt
      (apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
      (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x)
      x :=
  hasGradientAt_apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ x hp_dl
    (fun i ↦ lt_of_lt_of_le zero_lt_one
      (unicastInterfDenom_ge_one p_dl L β (thetaPart x) (thetaMcPart x) i hp_dl hL hβ))
    (fun i k ↦ lt_of_lt_of_le zero_lt_one
      (multicastInterfDenom_ge_one p_dl L lam_mc (thetaPart x) (thetaMcPart x) i k hp_dl hL hlam))

/-- Specialization of `hasGradientAt_apgObjEuclidean` to feasible points
`x ∈ feasibleSetC L K_max` under non-negative physical parameters. -/
theorem hasGradientAt_apgObjEuclidean_of_feasible [Fintype N] [Fintype U] [Fintype M]
    [∀ m, Fintype (K m)] [DecidableEq U] [DecidableEq M]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max X μ₁ μ₂ μ₃ : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (x : APGPoint N U M)
    (hx : x ∈ feasibleSetC L K_max) (hp_dl : 0 ≤ p_dl) (hL : 0 ≤ L)
    (hβ : ∀ n : N, ∀ u : U, 0 ≤ β n u)
    (hlam : ∀ n : N, ∀ m : M, ∀ k : K m, 0 ≤ lam_mc n m k) :
    HasGradientAt
      (apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ)
      (gradApgObjective w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃ β lam_mc γ ξ ζ x)
      x := by
  have hf := (mem_feasibleSetC_iff L K_max x).mp hx
  refine hasGradientAt_apgObjEuclidean w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS X μ₁ μ₂ μ₃
    β lam_mc γ ξ ζ x hp_dl ?_ ?_
  · intro i
    rw [unicastInterfDenom_def]
    have h1 : 0 ≤ p_dl * L * ∑ u' : U, ∑ n : N, (thetaPart x n u') ^ 2 * β n i :=
      mul_nonneg (mul_nonneg hp_dl hL)
        (Finset.sum_nonneg fun u' _ ↦ Finset.sum_nonneg fun n _ ↦
          mul_nonneg (pow_nonneg (hf.theta_nonneg n u') 2) (hβ n i))
    have h2 : 0 ≤ p_dl * L * ∑ m : M, ∑ n : N, (thetaMcPart x n m) ^ 2 * β n i :=
      mul_nonneg (mul_nonneg hp_dl hL)
        (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
          mul_nonneg (pow_nonneg (hf.theta_mc_nonneg n m) 2) (hβ n i))
    linarith
  · intro i k
    rw [multicastInterfDenom_def]
    have h1 : 0 ≤ p_dl * L * ∑ m' : M, ∑ n : N, (thetaMcPart x n m') ^ 2 * lam_mc n i k :=
      mul_nonneg (mul_nonneg hp_dl hL)
        (Finset.sum_nonneg fun m' _ ↦ Finset.sum_nonneg fun n _ ↦
          mul_nonneg (pow_nonneg (hf.theta_mc_nonneg n m') 2) (hlam n i k))
    have h2 : 0 ≤ p_dl * L * ∑ u : U, ∑ n : N, (thetaPart x n u) ^ 2 * lam_mc n i k :=
      mul_nonneg (mul_nonneg hp_dl hL)
        (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun n _ ↦
          mul_nonneg (pow_nonneg (hf.theta_nonneg n u) 2) (hlam n i k))
    linarith

end Papers.arxiv_2410_03506

end
