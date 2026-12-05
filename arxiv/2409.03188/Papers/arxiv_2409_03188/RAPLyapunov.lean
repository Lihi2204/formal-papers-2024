module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03188.MASDynamics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Resource Allocation MAS Quadratic and Generalized-Smoothness Lyapunov Dissipation

Formalization of the Resource Allocation Problem (RAP) MAS (4.10) quadratic and
generalized-smoothness Lyapunov dissipation theory from Section 4.2 (`pre9.4.tex:633-748`,
`940-985`) of `arXiv:2409.03188`:

- Quadratic bounds on `rapLyapunovEnergy` and graph-Laplacian / smoothness inner-product estimates.
- `rapLambda1` and `rapLyapunovEnergy_hasDerivAt_le` (Theorem 4.7), retaining the
  explicit `δ₂` auxiliary disagreement residual `ϱ ((ρ + 2γ) / 2) ∑ ‖δ₂‖²`.
- `rapGenLambda2` and `rapLyapunovEnergy_genSmooth_hasDerivAt_le` (Theorem 4.11),
  retaining the explicit `δ₂` residual and generalized-smoothness affine offset.
- Global `[0, ∞)` and predefined-time `[0, t_p)` blowing-up TBG IVP theorems
  `rap_ivp_lyapunovEnergy_hasDerivAt_le`, `rap_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le`,
  `rapOnIco_ivp_lyapunovEnergy_hasDerivAt_le`, and
  `rapOnIco_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le`, plus non-degenerate witnesses.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_03188

section RAPLyapunovDissipation

variable {V : Type*} [Fintype V] {n : ℕ}

private lemma rapLyapunovEnergy_bounds {rho beta gamma : ℝ}
    (_ : 0 < rho) (_ : 0 < beta) (_ : 0 < gamma) (xhat yhat zhat uhat : V → AgentVec n) :
    (min rho beta / 2) * ((∑ i, ‖xhat i‖ ^ 2) + (∑ i, ‖yhat i‖ ^ 2) +
        (∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2)) ≤
      rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat ∧
    rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat ≤
      ((rho + beta + 3 * gamma) / 2) * ((∑ i, ‖xhat i‖ ^ 2) + (∑ i, ‖yhat i‖ ^ 2) +
        (∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2)) := by
  set Sx := ∑ i, ‖xhat i‖ ^ 2; set Sy := ∑ i, ‖yhat i‖ ^ 2
  set Sdw := ∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2
  have : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ Sdw := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ ∑ i, ‖xhat i - yhat i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSxy_le : ∑ i, ‖xhat i - yhat i‖ ^ 2 ≤ 2 * Sx + 2 * Sy := by
    simpa [sub_eq_add_neg, Sx, Sy] using sum_norm_add_sq_le xhat (-yhat)
  refine ⟨?_, ?_⟩
  · rw [rapLyapunovEnergy_apply]; nlinarith [min_le_left rho beta, min_le_right rho beta]
  · rw [rapLyapunovEnergy_apply]; nlinarith

private lemma inner_graphLapApply_young [DecidableEq V] {W : WeightedGraphLaplacian V}
    {lamN2 c : ℝ} (hc : 0 < c)
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (u v : V → AgentVec n) : ∑ i, inner ℝ (u i) (graphLapApply W v i) ≤
      (c / 2) * ∑ i, ‖u i‖ ^ 2 + (lamN2 / (2 * c)) * ∑ i, ‖v i‖ ^ 2 := by
  calc ∑ i, inner ℝ (u i) (graphLapApply W v i)
      ≤ ∑ i, ((c / 2) * ‖u i‖ ^ 2 + (1 / (2 * c)) * ‖graphLapApply W v i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ le_trans (real_inner_le_norm _ _) (young_norm_mul hc _ _)
    _ = (c / 2) * ∑ i, ‖u i‖ ^ 2 + (1 / (2 * c)) * ∑ i, ‖graphLapApply W v i‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (c / 2) * ∑ i, ‖u i‖ ^ 2 + (1 / (2 * c)) * (lamN2 * ∑ i, ‖v i‖ ^ 2) := by
        gcongr; exact hhigh v
    _ = (c / 2) * ∑ i, ‖u i‖ ^ 2 + (lamN2 / (2 * c)) * ∑ i, ‖v i‖ ^ 2 := by ring

private lemma inner_graphLapApply_young_symm [DecidableEq V] {W : WeightedGraphLaplacian V}
    {lamN2 c : ℝ} (hc : 0 < c)
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (u v : V → AgentVec n) : ∑ i, inner ℝ (u i) (graphLapApply W v i) ≤
      (lamN2 / (2 * c)) * ∑ i, ‖u i‖ ^ 2 + (c / 2) * ∑ i, ‖v i‖ ^ 2 := by
  rw [inner_graphLapApply_symm, add_comm, Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _]
  exact inner_graphLapApply_young hc hhigh v u

private lemma neg_inner_graphLapApply_young_symm [DecidableEq V] {W : WeightedGraphLaplacian V}
    {lamN2 c : ℝ} (hc : 0 < c)
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (u v : V → AgentVec n) : -∑ i, inner ℝ (u i) (graphLapApply W v i) ≤
      (lamN2 / (2 * c)) * ∑ i, ‖u i‖ ^ 2 + (c / 2) * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : -∑ i, inner ℝ (u i) (graphLapApply W v i) =
      ∑ i, inner ℝ ((-u) i) (graphLapApply W v i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (inner_neg_left _ _).symm
  have hn : ∑ i, ‖(-u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [h1, ← hn]; exact inner_graphLapApply_young_symm hc hhigh (-u) v

private lemma msmooth_inner_le {f : V → AgentVec n → ℝ} {M : ℝ}
    (hf : ∀ i : V, IsMSmooth M (f i)) (y x xStar : V → AgentVec n) :
    ∑ i, inner ℝ (y i) (gradient (f i) (x i) - gradient (f i) (xStar i)) ≤
      (1 / 2) * ∑ i, ‖y i‖ ^ 2 + (M ^ 2 / 2) * ∑ i, ‖x i - xStar i‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := real_inner_le_norm (y i) (gradient (f i) (x i) - gradient (f i) (xStar i))
  have hsm := (hf i).lip (x i) (xStar i)
  nlinarith [sq_nonneg (‖y i‖ - M * ‖x i - xStar i‖), norm_nonneg (y i)]

private lemma lap_upper_cases [DecidableEq V] {W : WeightedGraphLaplacian V} {lamN2 : ℝ}
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2) :
    0 ≤ lamN2 ∨ (lamN2 < 0 ∧
      ∀ v : V → AgentVec n, ∑ i, ‖v i‖ ^ 2 = 0 ∧ ∑ i, ‖consensusDisagree v i‖ ^ 2 = 0) := by
  by_cases h0 : 0 ≤ lamN2; · exact Or.inl h0
  refine Or.inr ⟨lt_of_not_ge h0, fun v ↦ ?_⟩
  have hv0 : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have : 0 ≤ ∑ i, ‖graphLapApply W v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; nlinarith [hhigh v]
  have : 0 ≤ ∑ i, ‖consensusDisagree v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨hv0, by linarith [sum_norm_sq_consensusDisagree_le v]⟩

private lemma rapLyapunovEnergy_hasDerivAt_bound [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {varrho lam2 lamN2 rho beta gamma : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    {x y z u : ℝ → V → AgentVec n} {xStar yStar zStar uStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i)
        (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
      HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
        (varrho / A t) • graphLapApply W (z t) i)) t ∧
      HasDerivAt (fun s ↦ z s i) (A t • (graphLapApply W (y t) i -
        graphLapApply W (z t) i - graphLapApply W (u t) i)) t ∧
      HasDerivAt (fun s ↦ u s i)
        (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t)
    (heq : ∀ t ∈ S, IsRAPMASEquilibrium W f q (A t) varrho xStar yStar zStar uStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
        (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
      V' t ≤ -(rho + gamma) * varrho *
          ∑ i, inner ℝ ((x t - xStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) +
        gamma * varrho *
          ∑ i, inner ℝ ((y t - yStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) -
        A t * (rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2) *
          (∑ i, ‖(x t - xStar) i‖ ^ 2) -
        A t * (rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2) *
          (∑ i, ‖consensusDisagree (y t - yStar) i‖ ^ 2) -
        A t * (beta * lam2 - 3 / 2 * lamN2) *
          (∑ i, ‖consensusDisagree (z t - zStar) i + consensusDisagree (u t - uStar) i‖ ^ 2) -
        A t * (gamma - 1 / 2) * (∑ i, ‖(y t - yStar) i‖ ^ 2) +
        varrho * ((gamma * lamN2 / 2) * (∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2) +
          ((rho + gamma) * lamN2 / 2) * (∑ i, ‖consensusDisagree (y t - yStar) i‖ ^ 2) +
          ((rho + 2 * gamma) / 2) * (∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2)) := by
  let xhat : ℝ → V → AgentVec n := fun t ↦ x t - xStar
  let yhat : ℝ → V → AgentVec n := fun t ↦ y t - yStar
  let zhat : ℝ → V → AgentVec n := fun t ↦ z t - zStar
  let uhat : ℝ → V → AgentVec n := fun t ↦ u t - uStar
  let gdiff : ℝ → V → AgentVec n := fun t i ↦ gradient (f i) (x t i) - gradient (f i) (xStar i)
  let xdot : ℝ → V → AgentVec n := fun t i ↦ -varrho • gdiff t i + A t • (yhat t i - xhat t i)
  let ydot : ℝ → V → AgentVec n := fun t i ↦
    -A t • graphLapApply W (yhat t) i - A t • xhat t i + varrho • graphLapApply W (zhat t) i
  let zdot : ℝ → V → AgentVec n := fun t i ↦
    A t • (graphLapApply W (yhat t) i - graphLapApply W (zhat t) i - graphLapApply W (uhat t) i)
  let udot : ℝ → V → AgentVec n := fun t i ↦
    A t • (graphLapApply W (yhat t) i - graphLapApply W (xhat t) i)
  refine ⟨fun t ↦
    rho * ((∑ i, inner ℝ (xhat t i) (xdot t i)) + (∑ i, inner ℝ (yhat t i) (ydot t i))) +
      beta * (∑ i, inner ℝ (consensusDisagree (zhat t) i + consensusDisagree (uhat t) i)
        (consensusDisagree (zdot t) i + consensusDisagree (udot t) i)) +
      gamma * (∑ i, inner ℝ (xhat t i - yhat t i) (xdot t i - ydot t i)), fun t ht ↦ ?_⟩
  dsimp only
  have hAt_pos := hA_pos t ht
  have hAt_ne : A t ≠ 0 := hAt_pos.ne'
  have htr := htraj t ht
  have heq' := isRAPMASEquilibrium_iff.mp (heq t ht)
  have hx_d : ∀ i, HasDerivAt (fun s ↦ xhat s i) (xdot t i) t := fun i ↦
    hasDerivAt_sub_eq (htr i).1 rfl (heq' i).1 <| by
      dsimp only [xdot, gdiff, xhat, yhat, Pi.sub_apply]
      have hsc : -(A t * (varrho / A t)) = -varrho := by field_simp
      simp only [smul_add, smul_sub, smul_smul, mul_neg, hsc]; module
  have hy_d : ∀ i, HasDerivAt (fun s ↦ yhat s i) (ydot t i) t := fun i ↦
    hasDerivAt_sub_eq (htr i).2.1 rfl (heq' i).2.1 <| by
      dsimp only [ydot, xhat, yhat, zhat, Pi.sub_apply]
      have hsc : A t * (varrho / A t) = varrho := by field_simp
      simp only [graphLapApply_sub_apply, smul_add, smul_sub, smul_neg, smul_smul, hsc]; module
  have hz_d : ∀ i, HasDerivAt (fun s ↦ zhat s i) (zdot t i) t := fun i ↦
    hasDerivAt_sub_eq (htr i).2.2.1 rfl (heq' i).2.2.1 <| by
      dsimp only [zdot, yhat, zhat, uhat]; simp only [graphLapApply_sub_apply]; module
  have hu_d : ∀ i, HasDerivAt (fun s ↦ uhat s i) (udot t i) t := fun i ↦
    hasDerivAt_sub_eq (htr i).2.2.2 rfl (heq' i).2.2.2 <| by
      dsimp only [udot, xhat, yhat]; simp only [graphLapApply_sub_apply]; module
  refine ⟨?_, ?_⟩
  · have hd1 := ((hasDerivAt_sum_norm_sq hx_d).add (hasDerivAt_sum_norm_sq hy_d)).const_mul rho
    have hd2 := (hasDerivAt_sum_norm_sq fun i ↦
      (hasDerivAt_consensusDisagree hz_d i).add (hasDerivAt_consensusDisagree hu_d i)).const_mul
        beta
    have hd3 := (hasDerivAt_sum_norm_sq fun i ↦ (hx_d i).sub (hy_d i)).const_mul gamma
    convert (hd1.add hd2).add hd3 using 1; ext s
    simp only [rapLyapunovEnergy_apply, xhat, yhat, zhat, uhat, Pi.add_apply, Pi.sub_apply,
      mul_add]
    ring
  · set xi2 := consensusDisagree (xhat t); set eta2 := consensusDisagree (yhat t)
    set delta2 := consensusDisagree (zhat t); set omega2 := consensusDisagree (uhat t)
    set Sx := ∑ i, ‖xhat t i‖ ^ 2; set Sy := ∑ i, ‖yhat t i‖ ^ 2
    set Sx2 := ∑ i, ‖xi2 i‖ ^ 2; set Sy2 := ∑ i, ‖eta2 i‖ ^ 2
    set Sd2 := ∑ i, ‖delta2 i‖ ^ 2; set Sdw := ∑ i, ‖delta2 i + omega2 i‖ ^ 2
    set Leta := ∑ i, inner ℝ (eta2 i) (graphLapApply W eta2 i)
    set Ldw := ∑ i, inner ℝ (delta2 i + omega2 i) (graphLapApply W (delta2 + omega2) i)
    set dw_eta := ∑ i, inner ℝ (delta2 i + omega2 i) (graphLapApply W eta2 i)
    set dw_xi := ∑ i, inner ℝ (delta2 i + omega2 i) (graphLapApply W xi2 i)
    set xy := ∑ i, inner ℝ (xhat t i) (yhat t i)
    set xi_eta := ∑ i, inner ℝ (xi2 i) (graphLapApply W eta2 i)
    set eta_delta := ∑ i, inner ℝ (eta2 i) (graphLapApply W delta2 i)
    set xi_delta := ∑ i, inner ℝ (xi2 i) (graphLapApply W delta2 i)
    have hinner_x : ∑ i, inner ℝ (xhat t i) (xdot t i) =
        -varrho * ∑ i, inner ℝ (xhat t i) (gdiff t i) - A t * Sx + A t * xy := by
      simp only [xdot, inner_add_right, inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Sx, xy]; ring
    have hinner_y : ∑ i, inner ℝ (yhat t i) (ydot t i) =
        -A t * Leta - A t * xy + varrho * eta_delta := by
      simp only [ydot, inner_add_right, inner_sub_right, inner_smul_right, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hxy_comm : ∑ i, inner ℝ (yhat t i) (xhat t i) = xy :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
      rw [inner_graphLapApply_consensusDisagree W (yhat t) (yhat t),
        inner_graphLapApply_consensusDisagree W (yhat t) (zhat t), hxy_comm]
    have hdw_eq : ∀ i, consensusDisagree (zdot t) i + consensusDisagree (udot t) i =
        A t • (2 • graphLapApply W eta2 i - graphLapApply W (delta2 + omega2) i -
          graphLapApply W xi2 i) := fun i ↦ by
      have hsum_zu : ∀ j, zdot t j + udot t j = A t • (2 • graphLapApply W eta2 j -
          graphLapApply W (delta2 + omega2) j - graphLapApply W xi2 j) := fun j ↦ by
        simp only [zdot, udot, ← congrFun (graphLapApply_consensusDisagree W (xhat t)) j,
          ← congrFun (graphLapApply_consensusDisagree W (yhat t)) j,
          ← congrFun (graphLapApply_consensusDisagree W (zhat t)) j,
          ← congrFun (graphLapApply_consensusDisagree W (uhat t)) j,
          graphLapApply_add_apply, two_smul]; module
      have havg0 : (1 / (Fintype.card V : ℝ)) • (∑ j, zdot t j + ∑ j, udot t j) = 0 := by
        rw [← Finset.sum_add_distrib]; simp only [hsum_zu, ← Finset.smul_sum,
          Finset.sum_sub_distrib, sum_graphLapApply, sub_zero, smul_zero]
      simp only [consensusDisagree_apply, consensusAvg_apply]
      calc zdot t i - (1 / (Fintype.card V : ℝ)) • ∑ j, zdot t j +
              (udot t i - (1 / (Fintype.card V : ℝ)) • ∑ j, udot t j)
          = (zdot t i + udot t i) -
              (1 / (Fintype.card V : ℝ)) • (∑ j, zdot t j + ∑ j, udot t j) := by rw [smul_add]; abel
        _ = _ := by rw [havg0, sub_zero, hsum_zu]
    have hinner_dw : ∑ i, inner ℝ (delta2 i + omega2 i)
          (consensusDisagree (zdot t) i + consensusDisagree (udot t) i) =
        -A t * Ldw + 2 * A t * dw_eta - A t * dw_xi := by
      simp only [hdw_eq, two_nsmul, inner_add_right, inner_smul_right, inner_sub_right,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [Ldw, dw_eta, dw_xi]; ring
    have hxy_diff : ∀ i, xdot t i - ydot t i = -varrho • gdiff t i + A t • yhat t i +
        A t • graphLapApply W eta2 i - varrho • graphLapApply W delta2 i := fun i ↦ by
      simp only [xdot, ydot, ← congrFun (graphLapApply_consensusDisagree W (yhat t)) i,
        ← congrFun (graphLapApply_consensusDisagree W (zhat t)) i, smul_sub]
      dsimp only [eta2, delta2]; module
    have hinner_xy : ∑ i, inner ℝ (xhat t i - yhat t i) (xdot t i - ydot t i) =
        -varrho * ∑ i, inner ℝ (xhat t i) (gdiff t i) +
          varrho * ∑ i, inner ℝ (yhat t i) (gdiff t i) +
          A t * xy - A t * Sy + A t * xi_eta - A t * Leta - varrho * xi_delta +
            varrho * eta_delta := by
      simp only [hxy_diff, inner_add_right, inner_sub_right, inner_sub_left, inner_smul_right,
        real_inner_self_eq_norm_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, mul_sub, Sy, xy]
      rw [inner_graphLapApply_consensusDisagree W (xhat t) eta2,
        inner_graphLapApply_consensusDisagree W (yhat t) eta2,
        inner_graphLapApply_consensusDisagree W (xhat t) delta2,
        inner_graphLapApply_consensusDisagree W (yhat t) delta2,
        consensusDisagree_idem (yhat t), consensusDisagree_idem (zhat t)]
      dsimp only [xi_eta, Leta, xi_delta, eta_delta]; ring
    have hb_Leta : lam2 * Sy2 ≤ Leta := hlow eta2 (sum_consensusDisagree (yhat t))
    have hb_Ldw : lam2 * Sdw ≤ Ldw := hlow _ (by
      dsimp only [delta2, omega2]
      rw [Finset.sum_add_distrib, sum_consensusDisagree, sum_consensusDisagree, add_zero])
    have hb_dw_eta := inner_graphLapApply_young_symm hbeta hhigh (delta2 + omega2) eta2
    have hb_dw_xi := neg_inner_graphLapApply_young_symm hbeta hhigh (delta2 + omega2) xi2
    have hb_xi_eta : xi_eta ≤ (gamma * lamN2 / 2) * Sx2 + (1 / (2 * gamma)) * Sy2 := by
      dsimp only [Sx2, Sy2]
      convert inner_graphLapApply_young_symm (inv_pos.mpr hgamma) hhigh xi2 eta2 using 2
      all_goals field_simp [hgamma.ne']
    have hb_eta_delta : eta_delta ≤ (lamN2 / 2) * Sy2 + (1 / 2) * Sd2 := by
      convert inner_graphLapApply_young_symm zero_lt_one hhigh eta2 delta2 using 2; ring
    have hb_xi_delta : -xi_delta ≤ (lamN2 / 2) * Sx2 + (1 / 2) * Sd2 := by
      convert neg_inner_graphLapApply_young_symm zero_lt_one hhigh xi2 delta2 using 2; ring
    have hb_xy : xy ≤ (gamma / 2) * Sx + (1 / (2 * gamma)) * Sy := by
      calc xy ≤ ∑ i, ((gamma / 2) * ‖xhat t i‖ ^ 2 + (1 / (2 * gamma)) * ‖yhat t i‖ ^ 2) :=
            Finset.sum_le_sum fun _ _ ↦
              le_trans (real_inner_le_norm _ _) (young_norm_mul hgamma _ _)
        _ = (gamma / 2) * Sx + (1 / (2 * gamma)) * Sy := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sx, Sy]
    have hSx2_mul : (beta ^ 2 / 2 + gamma ^ 2 * lamN2 / 2) * Sx2 ≤
        (beta ^ 2 / 2 + gamma ^ 2 * lamN2 / 2) * Sx := by
      rcases lap_upper_cases hhigh with _ | ⟨_, hall⟩
      · exact mul_le_mul_of_nonneg_left (sum_norm_sq_consensusDisagree_le (xhat t)) (by positivity)
      · obtain ⟨h0, h2⟩ := hall (xhat t); simp only [Sx, Sx2, xi2] at *; rw [h0, h2]
    have h1 := mul_le_mul_of_nonneg_left hb_Leta (by linarith : 0 ≤ rho + gamma)
    have h2 := mul_le_mul_of_nonneg_left hb_Ldw hbeta.le
    have h3 : 2 * beta * dw_eta ≤ lamN2 * Sdw + beta ^ 2 * Sy2 := by
      have hm := mul_le_mul_of_nonneg_left hb_dw_eta (by linarith : 0 ≤ 2 * beta)
      have hid : 2 * beta * ((lamN2 / (2 * beta)) * Sdw + (beta / 2) * Sy2) =
          lamN2 * Sdw + beta ^ 2 * Sy2 := by field_simp [hbeta.ne']
      simpa [dw_eta, Sdw, Sy2, Pi.add_apply] using hm.trans_eq hid
    have h4 : -beta * dw_xi ≤ (lamN2 / 2) * Sdw + (beta ^ 2 / 2) * Sx2 := by
      have hm := mul_le_mul_of_nonneg_left hb_dw_xi hbeta.le
      have hid : beta * ((lamN2 / (2 * beta)) * Sdw + (beta / 2) * Sx2) =
          (lamN2 / 2) * Sdw + (beta ^ 2 / 2) * Sx2 := by field_simp [hbeta.ne']
      simpa [dw_xi, Sdw, Sx2, Pi.add_apply, mul_neg, neg_mul] using hm.trans_eq hid
    have h5 : gamma * xi_eta ≤ (gamma ^ 2 * lamN2 / 2) * Sx2 + (1 / 2) * Sy2 := by
      have hid : gamma * ((gamma * lamN2 / 2) * Sx2 + (1 / (2 * gamma)) * Sy2) =
          (gamma ^ 2 * lamN2 / 2) * Sx2 + (1 / 2) * Sy2 := by field_simp [hgamma.ne']
      exact (mul_le_mul_of_nonneg_left hb_xi_eta hgamma.le).trans_eq hid
    have h6 : gamma * xy ≤ (gamma ^ 2 / 2) * Sx + (1 / 2) * Sy := by
      have hid : gamma * ((gamma / 2) * Sx + (1 / (2 * gamma)) * Sy) =
          (gamma ^ 2 / 2) * Sx + (1 / 2) * Sy := by field_simp [hgamma.ne']
      exact (mul_le_mul_of_nonneg_left hb_xy hgamma.le).trans_eq hid
    have hAt_in : -rho * Sx - (rho + gamma) * Leta - beta * Ldw + 2 * beta * dw_eta -
        beta * dw_xi + gamma * xy - gamma * Sy + gamma * xi_eta ≤
        -(rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2) * Sx -
        (rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2) * Sy2 -
        (beta * lam2 - 3 / 2 * lamN2) * Sdw - (gamma - 1 / 2) * Sy := by
      linarith only [h1, h2, h3, h4, h5, h6, hSx2_mul]
    have hAt_part := mul_le_mul_of_nonneg_left hAt_in hAt_pos.le
    have hv1 := mul_le_mul_of_nonneg_left hb_eta_delta (by positivity : 0 ≤ (rho + gamma) * varrho)
    have hv2 := mul_le_mul_of_nonneg_left hb_xi_delta (by positivity : 0 ≤ gamma * varrho)
    rw [hinner_x, hinner_y, hinner_dw, hinner_xy]; linarith only [hAt_part, hv1, hv2]

private lemma rap_dissip_of_lap_upper [DecidableEq V] {W : WeightedGraphLaplacian V}
    {A0 varrho rho beta gamma lam2 lamN2 Lmax cX1 c01 cX2 c02 : ℝ}
    (hA0 : 0 < A0) (hvarrho : 0 < varrho) (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma)
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2) (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    (hL1 : (rho + gamma) * cX1 + gamma * cX2 + gamma * lamN2 / 2 ≤ Lmax)
    (hL2 : ((rho + gamma) * lamN2 + gamma) / 2 ≤ Lmax) (hLmax : 0 ≤ Lmax)
    {g1 g2 : ℝ} {xhat yhat zhat uhat : V → AgentVec n}
    (hbg1 : -g1 ≤ cX1 * (∑ i, ‖xhat i‖ ^ 2) + c01)
    (hbg2 : g2 ≤ (1 / 2) * (∑ i, ‖yhat i‖ ^ 2) + cX2 * (∑ i, ‖xhat i‖ ^ 2) + c02) :
    -(rho + gamma) * varrho * g1 + gamma * varrho * g2 -
        A0 * (rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2) * (∑ i, ‖xhat i‖ ^ 2) -
        A0 * (rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2) *
          (∑ i, ‖consensusDisagree yhat i‖ ^ 2) -
        A0 * (beta * lam2 - 3 / 2 * lamN2) *
          (∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2) -
        A0 * (gamma - 1 / 2) * (∑ i, ‖yhat i‖ ^ 2) +
        varrho * ((gamma * lamN2 / 2) * (∑ i, ‖consensusDisagree xhat i‖ ^ 2) +
          ((rho + gamma) * lamN2 / 2) * (∑ i, ‖consensusDisagree yhat i‖ ^ 2) +
          ((rho + 2 * gamma) / 2) * (∑ i, ‖consensusDisagree zhat i‖ ^ 2)) ≤
      -(A0 / (rho + beta + 3 * gamma)) * rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat +
        (2 * varrho * Lmax / min rho beta) * rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat +
        varrho * ((rho + 2 * gamma) / 2) * (∑ i, ‖consensusDisagree zhat i‖ ^ 2) +
        ((rho + gamma) * c01 + gamma * c02) * varrho := by
  have hVb := rapLyapunovEnergy_bounds hrho hbeta hgamma xhat yhat zhat uhat
  rcases lap_upper_cases hhigh with hlamN2 | ⟨_, hall⟩
  · set Sx := ∑ i, ‖xhat i‖ ^ 2; set Sy := ∑ i, ‖yhat i‖ ^ 2
    set Sx2 := ∑ i, ‖consensusDisagree xhat i‖ ^ 2
    set Sy2 := ∑ i, ‖consensusDisagree yhat i‖ ^ 2
    set Sdw := ∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2
    set Vval := rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat
    have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSy2_0 : 0 ≤ Sy2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSdw : 0 ≤ Sdw := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hSx2 : Sx2 ≤ Sx := sum_norm_sq_consensusDisagree_le xhat
    have hSy2 : Sy2 ≤ Sy := sum_norm_sq_consensusDisagree_le yhat
    have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
    have hden_pos : 0 < rho + beta + 3 * gamma := by linarith
    have hA0_b : -(A0 / (rho + beta + 3 * gamma)) * Vval ≥ -(1 / 2) * A0 * (Sx + Sy + Sdw) := by
      have : Vval / (rho + beta + 3 * gamma) ≤ (1 / 2) * (Sx + Sy + Sdw) := by
        rw [div_le_iff₀ hden_pos]; linarith [hVb.2]
      have : (A0 / (rho + beta + 3 * gamma)) * Vval = A0 * (Vval / (rho + beta + 3 * gamma)) := by
        ring
      nlinarith
    have hV_b : varrho * Lmax * (Sx + Sy) ≤ (2 * varrho * Lmax / min rho beta) * Vval := by
      have : (min rho beta / 2) * (Sx + Sy) ≤ Vval := by nlinarith [hVb.1]
      have h2 : varrho * Lmax * (Sx + Sy) ≤ (varrho * Lmax) * (2 * Vval / min rho beta) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); rw [le_div_iff₀ hmin_pos]; linarith
      have h3 : (varrho * Lmax) * (2 * Vval / min rho beta) =
          (2 * varrho * Lmax / min rho beta) * Vval := by ring
      linarith only [h2, h3]
    have h1 := mul_le_mul_of_nonneg_right hg3 (mul_nonneg hA0.le hSx)
    have h2 := mul_nonneg (mul_nonneg hA0.le hg4) hSy2_0
    have h3 := mul_le_mul_of_nonneg_right hg2 (mul_nonneg hA0.le hSdw)
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ gamma - 1 / 2)
      (mul_nonneg hA0.le hSy)
    have hv1 : -(rho + gamma) * varrho * g1 ≤ ((rho + gamma) * varrho) * (cX1 * Sx + c01) := by
      calc -(rho + gamma) * varrho * g1 = ((rho + gamma) * varrho) * (-g1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbg1 (by positivity)
    have hv2 := mul_le_mul_of_nonneg_left hbg2 (by positivity : 0 ≤ gamma * varrho)
    have hv3 : varrho * ((gamma * lamN2 / 2) * Sx2 + ((rho + gamma) * lamN2 / 2) * Sy2) ≤
        varrho * ((gamma * lamN2 / 2) * Sx + ((rho + gamma) * lamN2 / 2) * Sy) := by gcongr
    have hv4 : varrho * ((rho + gamma) * cX1 + gamma * cX2 + gamma * lamN2 / 2) * Sx ≤
        varrho * Lmax * Sx := by gcongr
    have hv5 : varrho * (((rho + gamma) * lamN2 + gamma) / 2) * Sy ≤
        varrho * Lmax * Sy := by gcongr
    linarith only [hA0_b, hV_b, h1, h2, h3, h4, hv1, hv2, hv3, hv4, hv5]
  · obtain ⟨hx0, hxi0⟩ := hall xhat; obtain ⟨hy0, heta0⟩ := hall yhat
    obtain ⟨hz0, hdel0⟩ := hall zhat; obtain ⟨hu0, _⟩ := hall uhat
    have hz_vec : ∀ w : V → AgentVec n, ∑ i, ‖w i‖ ^ 2 = 0 → w = 0 := fun w hw ↦ by
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖w i‖).mp hw
      funext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i)))
    have hx_eq0 := hz_vec xhat hx0; have hy_eq0 := hz_vec yhat hy0
    have hz_eq0 := hz_vec zhat hz0; have hu_eq0 := hz_vec uhat hu0
    have hE0 : rapLyapunovEnergy rho beta gamma xhat yhat zhat uhat = 0 := by
      simp [rapLyapunovEnergy_apply, hx_eq0, hy_eq0, hz_eq0, hu_eq0,
        consensusDisagree_apply, consensusAvg_apply]
    have hdw0 : ∑ i, ‖consensusDisagree zhat i + consensusDisagree uhat i‖ ^ 2 = 0 := by
      simp [hz_eq0, hu_eq0, consensusDisagree_apply, consensusAvg_apply]
    simp only [hx0, hy0, hxi0, heta0, hdel0, hdw0, hE0, mul_zero, sub_zero, add_zero]
    have h1 : -(rho + gamma) * varrho * g1 ≤ (rho + gamma) * varrho * c01 := by
      calc -(rho + gamma) * varrho * g1 = ((rho + gamma) * varrho) * (-g1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [hx0] using hbg1) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left (by simpa [hx0, hy0] using hbg2)
      (by positivity : 0 ≤ gamma * varrho)
    linarith only [h1, h2]

/-- Rate constant `Λ₁` (`pre9.4.tex:745`) in Theorem 4.7. -/
noncomputable def rapLambda1 (rho gamma M lamN2 : ℝ) : ℝ :=
  max (((rho + gamma) * (1 + M ^ 2) + gamma * (lamN2 + M ^ 2)) / 2)
    (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2))

theorem rapLambda1_def :
    rapLambda1 = fun rho gamma M lamN2 ↦
      max (((rho + gamma) * (1 + M ^ 2) + gamma * (lamN2 + M ^ 2)) / 2)
        (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2)) := by
  unfold rapLambda1; rfl

@[simp]
theorem rapLambda1_apply (rho gamma M lamN2 : ℝ) :
    rapLambda1 rho gamma M lamN2 =
      max (((rho + gamma) * (1 + M ^ 2) + gamma * (lamN2 + M ^ 2)) / 2)
        (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2)) := by
  rw [rapLambda1_def]

private lemma rapLyapunovEnergy_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {varrho M lam2 lamN2 rho beta gamma : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho) (hf : ∀ i : V, IsMSmooth M (f i))
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    {x y z u : ℝ → V → AgentVec n} {xStar yStar zStar uStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i)
        (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
      HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
        (varrho / A t) • graphLapApply W (z t) i)) t ∧
      HasDerivAt (fun s ↦ z s i) (A t • (graphLapApply W (y t) i -
        graphLapApply W (z t) i - graphLapApply W (u t) i)) t ∧
      HasDerivAt (fun s ↦ u s i)
        (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t)
    (heq : ∀ t ∈ S, IsRAPMASEquilibrium W f q (A t) varrho xStar yStar zStar uStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
        (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
      V' t ≤ -(A t / (rho + beta + 3 * gamma)) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        (2 * varrho * rapLambda1 rho gamma M lamN2 / min rho beta) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  obtain ⟨V', hV'⟩ := rapLyapunovEnergy_hasDerivAt_bound S hA_pos hvarrho hlow hhigh
    hrho hbeta hgamma htraj heq
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  have hL1 : (rho + gamma) * ((1 + M ^ 2) / 2) + gamma * (M ^ 2 / 2) + gamma * lamN2 / 2 ≤
      rapLambda1 rho gamma M lamN2 := by
    have := le_max_left (((rho + gamma) * (1 + M ^ 2) + gamma * (lamN2 + M ^ 2)) / 2)
      (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2))
    rw [rapLambda1_apply]; linarith
  have hbg1 : -∑ i, inner ℝ ((x t - xStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) ≤
      ((1 + M ^ 2) / 2) * (∑ i, ‖(x t - xStar) i‖ ^ 2) + 0 := by
    simpa [Pi.sub_apply] using msmooth_neg_inner_le hf (x t) xStar
  have hbg2 : ∑ i, inner ℝ ((y t - yStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) ≤
      (1 / 2) * (∑ i, ‖(y t - yStar) i‖ ^ 2) + (M ^ 2 / 2) * (∑ i, ‖(x t - xStar) i‖ ^ 2) + 0 := by
    simpa [Pi.sub_apply] using msmooth_inner_le hf (y t - yStar) (x t) xStar
  have hsc := rap_dissip_of_lap_upper (zhat := z t - zStar) (uhat := u t - uStar)
    (hA_pos t ht) hvarrho hrho hbeta hgamma hhigh hg1 hg2 hg3 hg4 hL1
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (by linarith : 0 ≤ (rho + 2 * gamma) / 2)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hbg1 hbg2
  simp only [mul_zero, add_zero, zero_mul] at hsc; linarith only [(hV' t ht).2, hsc]

/-- Exact quadratic Lyapunov dissipation inequality for MAS (4.10) under `M`-smoothness
(`pre9.4.tex:633-748`), retaining the explicit auxiliary disagreement residual
`ϱ ((ρ + 2γ) / 2) ∑ ‖δ₂‖²` arising from the uncontrolled `δ₂` mode. -/
theorem rapLyapunovEnergy_hasDerivAt_le [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {A0 varrho M lam2 lamN2 rho beta gamma : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    {x y z u : ℝ → V → AgentVec n} {xStar yStar zStar uStar : V → AgentVec n}
    (htraj : IsRAPMASTrajectory W f q A varrho x y z u)
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar) :
    ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
        (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
      V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        (2 * varrho * rapLambda1 rho gamma M lamN2 / min rho beta) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  obtain ⟨V', hV'⟩ := rapLyapunovEnergy_dissip_on (Set.Ici 0)
    (fun t ht ↦ by rw [hA t ht]; exact hA0) hvarrho hf hlow hhigh hrho hbeta hgamma
    hg1 hg2 hg3 hg4 (isRAPMASTrajectory_iff.mp htraj) (fun t ht ↦ by rw [hA t ht]; exact heq)
  exact ⟨V', fun t ht ↦ ⟨(hV' t ht).1, by have h0 := (hV' t ht).2; rwa [hA t ht] at h0⟩⟩

/-- Rate constant `Λ₂` (`pre9.4.tex:980`) in Theorem 4.11 under generalized smoothness. -/
noncomputable def rapGenLambda2 (rho gamma M lamN2 : ℝ) : ℝ :=
  max ((gamma * lamN2 + (M ^ 2 + 2) * (rho + gamma) + 2 * gamma * M ^ 2) / 2)
    (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2))

theorem rapGenLambda2_def :
    rapGenLambda2 = fun rho gamma M lamN2 ↦
      max ((gamma * lamN2 + (M ^ 2 + 2) * (rho + gamma) + 2 * gamma * M ^ 2) / 2)
        (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2)) := by
  unfold rapGenLambda2; rfl

@[simp]
theorem rapGenLambda2_apply (rho gamma M lamN2 : ℝ) :
    rapGenLambda2 rho gamma M lamN2 =
      max ((gamma * lamN2 + (M ^ 2 + 2) * (rho + gamma) + 2 * gamma * M ^ 2) / 2)
        (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2)) := by
  rw [rapGenLambda2_def]

private lemma rapLyapunovEnergy_genSmooth_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {varrho M Mtilde lam2 lamN2 rho beta gamma : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    {x y z u : ℝ → V → AgentVec n} {xStar yStar zStar uStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i)
        (A t • (-(varrho / A t) • gradient (f i) (x t i) + y t i - x t i)) t ∧
      HasDerivAt (fun s ↦ y s i) (A t • (-graphLapApply W (y t) i + q i - x t i +
        (varrho / A t) • graphLapApply W (z t) i)) t ∧
      HasDerivAt (fun s ↦ z s i) (A t • (graphLapApply W (y t) i -
        graphLapApply W (z t) i - graphLapApply W (u t) i)) t ∧
      HasDerivAt (fun s ↦ u s i)
        (A t • (graphLapApply W (y t) i - graphLapApply W (x t) i)) t)
    (heq : ∀ t ∈ S, IsRAPMASEquilibrium W f q (A t) varrho xStar yStar zStar uStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
        (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
      V' t ≤ -(A t / (rho + beta + 3 * gamma)) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
        (Fintype.card V : ℝ) * ((rho + 3 * gamma) / 2) *
          (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨V', hV'⟩ := rapLyapunovEnergy_hasDerivAt_bound S hA_pos hvarrho hlow hhigh
    hrho hbeta hgamma htraj heq
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  have hbg1 : -∑ i, inner ℝ ((x t - xStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) ≤
      ((M ^ 2 + 2) / 2) * (∑ i, ‖(x t - xStar) i‖ ^ 2) +
        (Fintype.card V : ℝ) * ((Mtilde ^ 2 * (M ^ 2 + 1)) / 2) := by
    simpa [Pi.sub_apply] using gensmooth_neg_inner_le hf (x t) xStar
  have hbg2 : ∑ i, inner ℝ ((y t - yStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) ≤
      (1 / 2) * (∑ i, ‖(y t - yStar) i‖ ^ 2) + M ^ 2 * (∑ i, ‖(x t - xStar) i‖ ^ 2) +
        (Fintype.card V : ℝ) * (Mtilde ^ 2 * (M ^ 2 + 1)) := by
    have h0 := gensmooth_weighted_neg_inner_le zero_lt_one hf (-(y t - yStar)) (x t) xStar
    have h1 : -∑ i, inner ℝ ((-(y t - yStar)) i)
          (gradient (f i) (x t i) - gradient (f i) (xStar i)) =
        ∑ i, inner ℝ ((y t - yStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.neg_apply, inner_neg_left, neg_neg]
    have h2 : ∑ i, ‖(-(y t - yStar)) i‖ ^ 2 = ∑ i, ‖(y t - yStar) i‖ ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [Pi.neg_apply, norm_sub_rev]
    rw [h1, h2] at h0; simpa [Pi.sub_apply] using h0
  have hL1 : (rho + gamma) * ((M ^ 2 + 2) / 2) + gamma * M ^ 2 + gamma * lamN2 / 2 ≤
      rapGenLambda2 rho gamma M lamN2 := by
    have := le_max_left ((gamma * lamN2 + (M ^ 2 + 2) * (rho + gamma) + 2 * gamma * M ^ 2) / 2)
      (max (((rho + gamma) * lamN2 + gamma) / 2) ((rho + 2 * gamma) / 2))
    rw [rapGenLambda2_apply]; linarith
  have hsc := rap_dissip_of_lap_upper (zhat := z t - zStar) (uhat := u t - uStar)
    (hA_pos t ht) hvarrho hrho hbeta hgamma hhigh hg1 hg2 hg3 hg4 hL1
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (by linarith : 0 ≤ (rho + 2 * gamma) / 2)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hbg1 hbg2
  have hconst : ((rho + gamma) * ((Fintype.card V : ℝ) * ((Mtilde ^ 2 * (M ^ 2 + 1)) / 2)) +
      gamma * ((Fintype.card V : ℝ) * (Mtilde ^ 2 * (M ^ 2 + 1)))) * varrho =
      (Fintype.card V : ℝ) * ((rho + 3 * gamma) / 2) * (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
    ring
  linarith only [(hV' t ht).2, hsc, hconst]

/-- Exact generalized-smoothness Lyapunov dissipation inequality for MAS (4.10)
(`pre9.4.tex:940-985`), retaining the explicit auxiliary disagreement residual
`ϱ ((ρ + 2γ) / 2) ∑ ‖δ₂‖²` arising from the uncontrolled `δ₂` mode. -/
theorem rapLyapunovEnergy_genSmooth_hasDerivAt_le [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {A0 varrho M Mtilde lam2 lamN2 rho beta gamma : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    {x y z u : ℝ → V → AgentVec n} {xStar yStar zStar uStar : V → AgentVec n}
    (htraj : IsRAPMASTrajectory W f q A varrho x y z u)
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar) :
    ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
        (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
      V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
          rapLyapunovEnergy rho beta gamma
            (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
        varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
        (Fintype.card V : ℝ) * ((rho + 3 * gamma) / 2) *
          (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨V', hV'⟩ := rapLyapunovEnergy_genSmooth_dissip_on (Set.Ici 0)
    (fun t ht ↦ by rw [hA t ht]; exact hA0) hvarrho hf hlow hhigh hrho hbeta hgamma
    hg1 hg2 hg3 hg4 (isRAPMASTrajectory_iff.mp htraj) (fun t ht ↦ by rw [hA t ht]; exact heq)
  exact ⟨V', fun t ht ↦ ⟨(hV' t ht).1, by have h0 := (hV' t ht).2; rwa [hA t ht] at h0⟩⟩

/-- Global initial-value-problem well-posedness and exact quadratic Lyapunov dissipation inequality
for MAS (4.10) under gradient Lipschitz smoothness, retaining the explicit `δ₂` disagreement
residual `ϱ ((ρ + 2γ) / 2) ∑ ‖δ₂‖²`. -/
theorem rap_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V] {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {A0 varrho M lam2 lamN2 rho beta gamma : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    (x0 y0 z0 u0 : V → AgentVec n) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      (∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q A varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapLambda1 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  obtain ⟨x, y, z, u, hinit, htraj, huniq⟩ := existsUnique_rapMASTrajectory W hf q (A := A)
    ((continuousOn_const (c := A0)).congr hA)
    (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') varrho x0 y0 z0 u0
  exact ⟨x, y, z, u, hinit, htraj, huniq,
    rapLyapunovEnergy_hasDerivAt_le hA0 hA hvarrho hf hlow hhigh
      hrho hbeta hgamma hg1 hg2 hg3 hg4 htraj heq⟩

/-- Initial-value-problem form of Theorem 4.11 (`\label{ehn1}`, `pre9.4.tex:940-985`): constructs
the unique global `[0, ∞)` trajectory `(x, y, z, u)` of MAS (4.10) from `(x0, y0, z0, u0)` with
locally Lipschitz gradients and establishes the `(M, Mtilde)`-generalized-smoothness Lyapunov
dissipation inequality, retaining the explicit `δ₂` disagreement residual. -/
theorem rap_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V]
    {W : WeightedGraphLaplacian V}
    {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {A0 varrho M Mtilde lam2 lamN2 rho beta gamma : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    (x0 y0 z0 u0 : V → AgentVec n) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      (∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectory W f q A varrho x' y' z' u' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
          (Fintype.card V : ℝ) * ((rho + 3 * gamma) / 2) *
            (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨x, y, z, u, hinit, htraj, huniq⟩ :=
    existsUnique_rapMASTrajectory_of_genSmooth W hf_loc hf q (A := A)
      ((continuousOn_const (c := A0)).congr hA)
      (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') varrho x0 y0 z0 u0
  exact ⟨x, y, z, u, hinit, htraj, huniq,
    rapLyapunovEnergy_genSmooth_hasDerivAt_le hA0 hA hvarrho hf hlow hhigh
      hrho hbeta hgamma hg1 hg2 hg3 hg4 htraj heq⟩

private lemma isRAPMASEquilibrium_of_grad_zero_lap_zero [DecidableEq V]
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {varrho : ℝ} {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q 1 varrho xStar yStar zStar uStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hzStar : ∀ i : V, graphLapApply W zStar i = 0) (A0 : ℝ) :
    IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar := by
  rw [isRAPMASEquilibrium_iff] at heq ⊢
  intro i
  have hi := heq i
  simp only [hgradStar i, hzStar i, smul_zero] at hi ⊢
  exact hi

private lemma rap_icoTBG_ivp_setup [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {tp alpha varrho L : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha) (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hf_lip : ∀ i : V, IsMSmooth L (f i)) (q : V → AgentVec n)
    (x0 y0 z0 u0 : V → AgentVec n) :
    (∀ t ∈ Set.Ico 0 tp, 0 < A t) ∧
      ∃ x y z u : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
        IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
        (∀ x' y' z' u' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
          IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
          ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) := by
  have hA_cont : ContinuousOn A (Set.Ico 0 tp) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (Set.mem_Ico.mp ht).2.ne').congr hA
  have hA_pos : ∀ t ∈ Set.Ico 0 tp, 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact div_pos halpha (sub_pos.mpr ht.2)
  have hA_ne : ∀ t ∈ Set.Ico 0 tp, A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  exact ⟨hA_pos, existsUnique_rapMASTrajectoryOnIco W htp hf_lip q hA_cont hA_ne varrho x0 y0 z0 u0⟩

private lemma rap_icoTBG_ivp_setup_of_genSmooth [DecidableEq V] (W : WeightedGraphLaplacian V)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {tp alpha varrho M Mtilde : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha) (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t))
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (q : V → AgentVec n)
    (x0 y0 z0 u0 : V → AgentVec n) :
    (∀ t ∈ Set.Ico 0 tp, 0 < A t) ∧
      ∃ x y z u : ℝ → V → AgentVec n,
        (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
        IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
        (∀ x' y' z' u' : ℝ → V → AgentVec n,
          (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
          IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
          ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) := by
  have hA_cont : ContinuousOn A (Set.Ico 0 tp) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (Set.mem_Ico.mp ht).2.ne').congr hA
  have hA_pos : ∀ t ∈ Set.Ico 0 tp, 0 < A t := fun t ht ↦ by
    rw [hA t ht]; exact div_pos halpha (sub_pos.mpr ht.2)
  have hA_ne : ∀ t ∈ Set.Ico 0 tp, A t ≠ 0 := fun t ht ↦ (hA_pos t ht).ne'
  exact ⟨hA_pos, existsUnique_rapMASTrajectoryOnIco_of_genSmooth W htp hf_loc hf q
    hA_cont hA_ne varrho x0 y0 z0 u0⟩

/-- Predefined-time `[0, t_p)` form of Theorem 4.7 (`\label{thth1}`, `pre9.4.tex:633-748`):
constructs the unique `[0, t_p)` trajectory `(x, y, z, u)` of MAS (4.10) from `(x0, y0, z0, u0)`
for the blowing-up TBG gain `A(t) = α / (t_p - t)` under `M`-smoothness around an equilibrium
with `∇ f_i(x*_i) = 0` and `L z* = 0`, and establishes the quadratic Lyapunov dissipation
inequality with the explicit `δ₂` disagreement residual. -/
theorem rapOnIco_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V]
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {tp alpha varrho M lam2 lamN2 rho beta gamma : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t)) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    (x0 y0 z0 u0 : V → AgentVec n) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q 1 varrho xStar yStar zStar uStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hzStar : ∀ i : V, graphLapApply W zStar i = 0) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
      (∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t ∈ Set.Ico 0 tp,
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A t / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapLambda1 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 := by
  obtain ⟨hA_pos, x, y, z, u, hinit, htraj, huniq⟩ :=
    rap_icoTBG_ivp_setup W htp halpha hA hf q x0 y0 z0 u0
  exact ⟨x, y, z, u, hinit, htraj, huniq,
    rapLyapunovEnergy_dissip_on (Set.Ico 0 tp) hA_pos hvarrho hf hlow hhigh hrho hbeta hgamma
      hg1 hg2 hg3 hg4 (isRAPMASTrajectoryOnIco_iff.mp htraj)
      fun t _ ↦ isRAPMASEquilibrium_of_grad_zero_lap_zero heq hgradStar hzStar (A t)⟩

/-- Predefined-time `[0, t_p)` form of Theorem 4.11 (`\label{ehn1}`, `pre9.4.tex:940-985`):
constructs the unique `[0, t_p)` trajectory `(x, y, z, u)` of MAS (4.10) from `(x0, y0, z0, u0)`
for the blowing-up TBG gain `A(t) = α / (t_p - t)` with locally Lipschitz gradients under
`(M, Mtilde)`-generalized smoothness around an equilibrium with `∇ f_i(x*_i) = 0` and
`L z* = 0`, retaining the explicit `δ₂` residual and affine generalized-smoothness offset. -/
theorem rapOnIco_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V]
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {q : V → AgentVec n}
    {A : ℝ → ℝ} {tp alpha varrho M Mtilde lam2 lamN2 rho beta gamma : ℝ}
    (htp : 0 < tp) (halpha : 0 < alpha)
    (hA : ∀ t ∈ Set.Ico 0 tp, A t = alpha / (tp - t)) (hvarrho : 0 < varrho)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i))
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hhigh : ∀ v : V → AgentVec n, ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2)
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hg1 : gamma / 2 - 1 / 2 ≥ 1 / 2)
    (hg2 : beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2)
    (hg3 : rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2)
    (hg4 : rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0)
    (x0 y0 z0 u0 : V → AgentVec n) {xStar yStar zStar uStar : V → AgentVec n}
    (heq : IsRAPMASEquilibrium W f q 1 varrho xStar yStar zStar uStar)
    (hgradStar : ∀ i : V, gradient (f i) (xStar i) = 0)
    (hzStar : ∀ i : V, graphLapApply W zStar i = 0) :
    ∃ x y z u : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ y 0 = y0 ∧ z 0 = z0 ∧ u 0 = u0) ∧
      IsRAPMASTrajectoryOnIco W f q A varrho tp x y z u ∧
      (∀ x' y' z' u' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ y' 0 = y0 ∧ z' 0 = z0 ∧ u' 0 = u0) →
        IsRAPMASTrajectoryOnIco W f q A varrho tp x' y' z' u' →
        ∀ t ∈ Set.Ico 0 tp, x' t = x t ∧ y' t = y t ∧ z' t = z t ∧ u' t = u t) ∧
      ∃ V' : ℝ → ℝ, ∀ t ∈ Set.Ico 0 tp,
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A t / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
          (Fintype.card V : ℝ) * ((rho + 3 * gamma) / 2) *
            (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨hA_pos, x, y, z, u, hinit, htraj, huniq⟩ :=
    rap_icoTBG_ivp_setup_of_genSmooth W htp halpha hA hf_loc hf q x0 y0 z0 u0
  exact ⟨x, y, z, u, hinit, htraj, huniq,
    rapLyapunovEnergy_genSmooth_dissip_on (Set.Ico 0 tp) hA_pos hvarrho hf hlow hhigh
      hrho hbeta hgamma hg1 hg2 hg3 hg4 (isRAPMASTrajectoryOnIco_iff.mp htraj)
      fun t _ ↦ isRAPMASEquilibrium_of_grad_zero_lap_zero heq hgradStar hzStar (A t)⟩

end RAPLyapunovDissipation

section RAPWitness

private def rapTwoAgentLaplacian : WeightedGraphLaplacian (Fin 2) where
  weight i j := if i = j then 0 else 1
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  weight_diag i := by simp

private lemma rapTwoAgentLaplacian_connected :
    ConnectedLaplacianData rapTwoAgentLaplacian.matrix := by
  have hmul : ∀ x : Fin 2 → ℝ,
      (rapTwoAgentLaplacian.matrix *ᵥ x) 0 = x 0 - x 1 ∧
      (rapTwoAgentLaplacian.matrix *ᵥ x) 1 = x 1 - x 0 := fun x ↦ by
    constructor <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rapTwoAgentLaplacian] <;> ring
  have hsymm : rapTwoAgentLaplacian.matrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rapTwoAgentLaplacian]
  refine ⟨by decide, hsymm, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩,
    fun x ↦ ?_, ⟨2, 4, by norm_num, by norm_num, fun x hsum ↦ ?_, fun x ↦ ?_⟩⟩
  · simp only [star_trivial, dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 - x 1)]
  · constructor
    · intro h i j
      have h0 : x 0 - x 1 = 0 := by simpa [(hmul x).1] using congrFun h 0
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · intro h; ext i; fin_cases i <;> simp [(hmul x).1, (hmul x).2, h 0 1]
  · simp only [Fin.sum_univ_two] at hsum
    simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]; nlinarith
  · simp only [dotProduct, Fin.sum_univ_two, (hmul x).1, (hmul x).2]
    nlinarith [sq_nonneg (x 0 + x 1)]

private lemma rapTwoAgentLaplacian_apply (v : Fin 2 → AgentVec 1) :
    graphLapApply rapTwoAgentLaplacian v 0 = v 0 - v 1 ∧
    graphLapApply rapTwoAgentLaplacian v 1 = v 1 - v 0 := by
  constructor <;> simp [graphLapApply_apply, Fin.sum_univ_two, rapTwoAgentLaplacian]

private lemma rapHalfNormSq_grad (z : AgentVec 1) :
    gradient (fun w : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) z = z := by
  have hg := ((TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).hasGradientAt
  simpa [sub_zero, smul_smul] using hg.gradient

private lemma rapHalfNormSq_isMSmooth :
    IsMSmooth 1 (fun z : AgentVec 1 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [isMSmooth_iff]
  refine ⟨zero_lt_one, fun z₁ z₂ ↦ ?_, fun z ↦ ?_⟩
  · rw [rapHalfNormSq_grad z₁, rapHalfNormSq_grad z₂, one_mul]
  · have hfd := (TauCeti.hasGradientAt_norm_sq_sub (0 : AgentVec 1) z).hasFDerivAt.const_mul
      (1 / 2 : ℝ)
    simpa [sub_zero] using hfd.differentiableAt

private noncomputable def rapTwoAgentInitState : Fin 2 → AgentVec 1 := fun i ↦
  if i = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)

private lemma rapTwoAgentInitState_ne_zero {x : ℝ → Fin 2 → AgentVec 1}
    (hx : x 0 = rapTwoAgentInitState) : x 0 ≠ 0 := by
  intro h0; have h00 := congrFun h0 0; rw [hx] at h00
  simpa [rapTwoAgentInitState] using congrArg (fun v : AgentVec 1 ↦ v.ofLp 0) h00

private lemma rapTwoAgentLaplacian_low (v : Fin 2 → AgentVec 1) (hv : ∑ i, v i = 0) :
    (2 : ℝ) * ∑ i, ‖v i‖ ^ 2 ≤
      ∑ i, inner ℝ (v i) (graphLapApply rapTwoAgentLaplacian v i) := by
  rw [Fin.sum_univ_two] at hv
  have hv1 : v 1 = -v 0 := calc
    v 1 = (v 0 + v 1) - v 0 := (add_sub_cancel_left _ _).symm
    _ = 0 - v 0 := by rw [hv]
    _ = -v 0 := zero_sub _
  have hL0 := (rapTwoAgentLaplacian_apply v).1
  have hL1 := (rapTwoAgentLaplacian_apply v).2
  simp only [Fin.sum_univ_two, hL0, hL1, hv1, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
  linarith

private lemma rapTwoAgentLaplacian_high (v : Fin 2 → AgentVec 1) :
    ∑ i, ‖graphLapApply rapTwoAgentLaplacian v i‖ ^ 2 ≤ (4 : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have hL0 := (rapTwoAgentLaplacian_apply v).1
  have hL1 := (rapTwoAgentLaplacian_apply v).2
  simp only [Fin.sum_univ_two, hL0, hL1, norm_sub_rev (v 1) (v 0)]
  have hadd := norm_add_sq_real (v 0) (v 1)
  have hsub := norm_sub_sq_real (v 0) (v 1)
  linarith [hadd, hsub, sq_nonneg ‖v 0 + v 1‖]

/-- Concrete non-degenerate joint-hypothesis witness for `rap_ivp_lyapunovEnergy_hasDerivAt_le`
and `rapLyapunovEnergy_genSmooth_hasDerivAt_le` on the connected two-agent path graph `P₂`
with `f_i(z) = (1 / 2) ‖z‖²`, `q = 0`, `A(t) = 10`, `ϱ = 1`, `M = 1`, `Mtilde = 1`, `λ₂ = 2`,
`λ_N² = 4`, `ρ = 20`, `β = 4`, `γ = 2`, equilibrium `0`, and nonzero initial state `x0 ≠ 0`. -/
theorem rap_ivp_lyapunovEnergy_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q : Fin 2 → AgentVec 1) (A : ℝ → ℝ)
      (A0 varrho M Mtilde lam2 lamN2 rho beta gamma : ℝ)
      (x0 xStar yStar zStar uStar : Fin 2 → AgentVec 1)
      (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      0 < A0 ∧ (∀ t : ℝ, 0 ≤ t → A t = A0) ∧ 0 < varrho ∧
      (∀ i : Fin 2, IsMSmooth M (f i)) ∧ (∀ i : Fin 2, IsGenSmooth M Mtilde (f i)) ∧
      (∀ v : Fin 2 → AgentVec 1, ∑ i, v i = 0 →
        lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i)) ∧
      (∀ v : Fin 2 → AgentVec 1,
        ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2) ∧
      0 < rho ∧ 0 < beta ∧ 0 < gamma ∧
      gamma / 2 - 1 / 2 ≥ 1 / 2 ∧
      beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2 ∧
      rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2 ∧
      rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0 ∧
      IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar ∧
      x 0 = x0 ∧ x 0 ≠ 0 ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      (∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapLambda1 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2) ∧
      (∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
          (Fintype.card (Fin 2) : ℝ) * ((rho + 3 * gamma) / 2) *
            (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))) := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hA0 : (0 : ℝ) < 10 := by norm_num
  have hA : ∀ t : ℝ, 0 ≤ t → (10 : ℝ) = 10 := fun _ _ ↦ rfl
  have hvarrho : (0 : ℝ) < 1 := by norm_num
  have hf : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun _ ↦ rapHalfNormSq_isMSmooth
  have hf_gen : ∀ i : Fin 2, IsGenSmooth 1 1 (f i) := fun i ↦ by
    rw [isGenSmooth_iff]
    refine ⟨zero_le_one, zero_le_one, by norm_num, fun z₁ z₂ ↦ ?_,
      (hf i).differentiable, (hf i).continuous_grad⟩
    linarith [(hf i).lip z₁ z₂]
  have hrho : (0 : ℝ) < 20 := by norm_num
  have hbeta : (0 : ℝ) < 4 := by norm_num
  have hgamma : (0 : ℝ) < 2 := by norm_num
  have hg1 : (2 : ℝ) / 2 - 1 / 2 ≥ 1 / 2 := by norm_num
  have hg2 : (4 : ℝ) * 2 - 3 / 2 * 4 ≥ 1 / 2 := by norm_num
  have hg3 : (20 : ℝ) - 4 ^ 2 / 2 - 2 ^ 2 * 4 / 2 - 2 ^ 2 / 2 ≥ 1 / 2 := by norm_num
  have hg4 : (20 : ℝ) * 2 + 2 * 2 - 1 / 2 - 4 ^ 2 ≥ 0 := by norm_num
  have heq : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 10 1 0 0 0 0 := by
    rw [isRAPMASEquilibrium_iff]
    intro i
    have hgrad0 : gradient (f i) 0 = 0 := rapHalfNormSq_grad 0
    simp [hgrad0]
  obtain ⟨x, y, z, u, hinit, htraj, _, hV'⟩ :=
    rap_ivp_lyapunovEnergy_hasDerivAt_le (W := rapTwoAgentLaplacian)
      (f := f) (q := 0) (A := fun _ ↦ 10)
      (A0 := 10) (varrho := 1) (M := 1) (lam2 := 2) (lamN2 := 4)
      (rho := 20) (beta := 4) (gamma := 2)
      hA0 hA hvarrho hf rapTwoAgentLaplacian_low rapTwoAgentLaplacian_high
      hrho hbeta hgamma hg1 hg2 hg3 hg4
      rapTwoAgentInitState 0 0 0 heq
  have hV'_gen :=
    rapLyapunovEnergy_genSmooth_hasDerivAt_le (W := rapTwoAgentLaplacian)
      (f := f) (q := 0) (A := fun _ ↦ 10)
      (A0 := 10) (varrho := 1) (M := 1) (Mtilde := 1) (lam2 := 2) (lamN2 := 4)
      (rho := 20) (beta := 4) (gamma := 2)
      hA0 hA hvarrho hf_gen rapTwoAgentLaplacian_low rapTwoAgentLaplacian_high
      hrho hbeta hgamma hg1 hg2 hg3 hg4 htraj heq
  exact ⟨rapTwoAgentLaplacian, f, 0, fun _ ↦ 10, 10, 1, 1, 1, 2, 4, 20, 4, 2,
    rapTwoAgentInitState, 0, 0, 0, 0, x, y, z, u,
    rapTwoAgentLaplacian_connected, hA0, hA, hvarrho, hf, hf_gen,
    rapTwoAgentLaplacian_low, rapTwoAgentLaplacian_high,
    hrho, hbeta, hgamma, hg1, hg2, hg3, hg4, heq, hinit.1,
    rapTwoAgentInitState_ne_zero hinit.1, htraj, hV', hV'_gen⟩

/-- Dedicated joint-hypothesis witness for `rap_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le`
with strictly positive generalized-smoothness offset `Mtilde = 1 > 0` (`L = 1`, `M = 1`,
`Mtilde = 1`) on the connected two-agent path graph `P₂`. -/
theorem rap_genSmooth_ivp_witness :
    ∃ (W : WeightedGraphLaplacian (Fin 2)) (f : Fin 2 → AgentVec 1 → ℝ)
      (q : Fin 2 → AgentVec 1) (A : ℝ → ℝ)
      (A0 varrho L M Mtilde lam2 lamN2 rho beta gamma : ℝ)
      (x0 xStar yStar zStar uStar : Fin 2 → AgentVec 1)
      (x y z u : ℝ → Fin 2 → AgentVec 1),
      ConnectedLaplacianData W.matrix ∧
      0 < A0 ∧ (∀ t : ℝ, 0 ≤ t → A t = A0) ∧ 0 < varrho ∧
      0 < L ∧ 0 ≤ M ∧ 0 < Mtilde ∧
      (∀ i : Fin 2, HasLocallyLipschitzGrad (f i)) ∧
      (∀ i : Fin 2, IsMSmooth L (f i)) ∧ (∀ i : Fin 2, IsGenSmooth M Mtilde (f i)) ∧
      (∀ v : Fin 2 → AgentVec 1, ∑ i, v i = 0 →
        lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i)) ∧
      (∀ v : Fin 2 → AgentVec 1,
        ∑ i, ‖graphLapApply W v i‖ ^ 2 ≤ lamN2 * ∑ i, ‖v i‖ ^ 2) ∧
      0 < rho ∧ 0 < beta ∧ 0 < gamma ∧
      gamma / 2 - 1 / 2 ≥ 1 / 2 ∧
      beta * lam2 - 3 / 2 * lamN2 ≥ 1 / 2 ∧
      rho - beta ^ 2 / 2 - gamma ^ 2 * lamN2 / 2 - gamma ^ 2 / 2 ≥ 1 / 2 ∧
      rho * lam2 + gamma * lam2 - 1 / 2 - beta ^ 2 ≥ 0 ∧
      IsRAPMASEquilibrium W f q A0 varrho xStar yStar zStar uStar ∧
      x 0 = x0 ∧ x 0 ≠ 0 ∧
      IsRAPMASTrajectory W f q A varrho x y z u ∧
      (∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ rapLyapunovEnergy rho beta gamma
          (x s - xStar) (y s - yStar) (z s - zStar) (u s - uStar)) (V' t) t ∧
        V' t ≤ -(A0 / (rho + beta + 3 * gamma)) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          (2 * varrho * rapGenLambda2 rho gamma M lamN2 / min rho beta) *
            rapLyapunovEnergy rho beta gamma
              (x t - xStar) (y t - yStar) (z t - zStar) (u t - uStar) +
          varrho * ((rho + 2 * gamma) / 2) * ∑ i, ‖consensusDisagree (z t - zStar) i‖ ^ 2 +
          (Fintype.card (Fin 2) : ℝ) * ((rho + 3 * gamma) / 2) *
            (varrho * (Mtilde ^ 2 * (M ^ 2 + 1)))) := by
  let f : Fin 2 → AgentVec 1 → ℝ := fun _ z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hA0 : (0 : ℝ) < 10 := by norm_num
  have hA : ∀ t : ℝ, 0 ≤ t → (10 : ℝ) = 10 := fun _ _ ↦ rfl
  have hvarrho : (0 : ℝ) < 1 := by norm_num
  have hf_lip : ∀ i : Fin 2, IsMSmooth 1 (f i) := fun _ ↦ rapHalfNormSq_isMSmooth
  have hf_loc : ∀ i : Fin 2, HasLocallyLipschitzGrad (f i) :=
    fun i ↦ (hf_lip i).hasLocallyLipschitzGrad
  have hf_gen : ∀ i : Fin 2, IsGenSmooth 1 1 (f i) := fun i ↦ by
    rw [isGenSmooth_iff]
    refine ⟨zero_le_one, zero_le_one, by norm_num, fun z₁ z₂ ↦ ?_,
      (hf_lip i).differentiable, (hf_lip i).continuous_grad⟩
    linarith [(hf_lip i).lip z₁ z₂]
  have hrho : (0 : ℝ) < 20 := by norm_num
  have hbeta : (0 : ℝ) < 4 := by norm_num
  have hgamma : (0 : ℝ) < 2 := by norm_num
  have hg1 : (2 : ℝ) / 2 - 1 / 2 ≥ 1 / 2 := by norm_num
  have hg2 : (4 : ℝ) * 2 - 3 / 2 * 4 ≥ 1 / 2 := by norm_num
  have hg3 : (20 : ℝ) - 4 ^ 2 / 2 - 2 ^ 2 * 4 / 2 - 2 ^ 2 / 2 ≥ 1 / 2 := by norm_num
  have hg4 : (20 : ℝ) * 2 + 2 * 2 - 1 / 2 - 4 ^ 2 ≥ 0 := by norm_num
  have heq : IsRAPMASEquilibrium rapTwoAgentLaplacian f 0 10 1 0 0 0 0 := by
    rw [isRAPMASEquilibrium_iff]
    intro i
    have hgrad0 : gradient (f i) 0 = 0 := rapHalfNormSq_grad 0
    simp [hgrad0]
  obtain ⟨x, y, z, u, hinit, htraj, _, hV'⟩ :=
    rap_genSmooth_ivp_lyapunovEnergy_hasDerivAt_le (W := rapTwoAgentLaplacian)
      (f := f) (q := 0) (A := fun _ ↦ 10)
      (A0 := 10) (varrho := 1) (M := 1) (Mtilde := 1) (lam2 := 2) (lamN2 := 4)
      (rho := 20) (beta := 4) (gamma := 2)
      hA0 hA hvarrho hf_loc hf_gen rapTwoAgentLaplacian_low rapTwoAgentLaplacian_high
      hrho hbeta hgamma hg1 hg2 hg3 hg4
      rapTwoAgentInitState 0 0 0 heq
  exact ⟨rapTwoAgentLaplacian, f, 0, fun _ ↦ 10, 10, 1, 1, 1, 1, 2, 4, 20, 4, 2,
    rapTwoAgentInitState, 0, 0, 0, 0, x, y, z, u,
    rapTwoAgentLaplacian_connected, hA0, hA, hvarrho,
    zero_lt_one, zero_le_one, zero_lt_one, hf_loc, hf_lip, hf_gen,
    rapTwoAgentLaplacian_low, rapTwoAgentLaplacian_high,
    hrho, hbeta, hgamma, hg1, hg2, hg3, hg4, heq, hinit.1,
    rapTwoAgentInitState_ne_zero hinit.1, htraj, hV'⟩

end RAPWitness

end Papers.arxiv_2409_03188
