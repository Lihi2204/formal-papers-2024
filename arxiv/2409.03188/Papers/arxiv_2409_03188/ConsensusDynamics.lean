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
public import Papers.arxiv_2409_03188.TBGStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consensus Multi-Agent System Lyapunov Dissipation and Convergence

Formalization of Theorems 4.9 (`\label{thxx}`, `pre9.4.tex:809-908`) and 4.12 (`\label{tha22}`,
`pre9.4.tex:994-1022`) of `arXiv:2409.03188`: the consensus Lyapunov functional,
dissipation bounds under `M`-smoothness and `(M, Mtilde)`-generalized smoothness on the zero-mean
invariant subspace `ξ₁ ≡ 0`, constant-gain IVP convergence, and shared Lyapunov energy APIs.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_03188

section ConsensusLyapunovTheorems

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Quadratic Lyapunov energy (`\label{L2}`, `pre9.4.tex:846`) for MAS (4.11). -/
noncomputable def consensusLyapunovEnergy (rho beta : ℝ) (xhat what : V → AgentVec n) : ℝ :=
  (rho / 2) * (∑ i : V, ‖xhat i‖ ^ 2) +
    ((rho + beta) / 2) * (∑ i : V, ‖consensusDisagree what i‖ ^ 2) +
    (beta / 2) * (∑ i : V, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2)

theorem consensusLyapunovEnergy_def :
    (@consensusLyapunovEnergy V _ n) = fun rho beta xhat what ↦
      (rho / 2) * (∑ i : V, ‖xhat i‖ ^ 2) +
        ((rho + beta) / 2) * (∑ i : V, ‖consensusDisagree what i‖ ^ 2) +
        (beta / 2) * (∑ i : V, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2) := by
  unfold consensusLyapunovEnergy; rfl

@[simp]
theorem consensusLyapunovEnergy_apply (rho beta : ℝ) (xhat what : V → AgentVec n) :
    consensusLyapunovEnergy rho beta xhat what =
      (rho / 2) * (∑ i : V, ‖xhat i‖ ^ 2) +
        ((rho + beta) / 2) * (∑ i : V, ‖consensusDisagree what i‖ ^ 2) +
        (beta / 2) * (∑ i : V, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2) := by
  rw [consensusLyapunovEnergy_def]

theorem consensusLyapunovEnergy_bounds {rho beta : ℝ}
    (_ : 0 < rho) (_ : 0 < beta) (xhat what : V → AgentVec n) :
    (min rho beta / 2) * ((∑ i, ‖xhat i‖ ^ 2) + (∑ i, ‖consensusDisagree what i‖ ^ 2)) ≤
      consensusLyapunovEnergy rho beta xhat what ∧
    consensusLyapunovEnergy rho beta xhat what ≤
      ((rho + 3 * beta) / 2) * ((∑ i, ‖xhat i‖ ^ 2) + (∑ i, ‖consensusDisagree what i‖ ^ 2)) := by
  set Sx := ∑ i, ‖xhat i‖ ^ 2; set Sy := ∑ i, ‖consensusDisagree what i‖ ^ 2
  have : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ Sy := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have : 0 ≤ ∑ i, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSxy_le :
      ∑ i, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2 ≤ 2 * Sx + 2 * Sy := by
    have := sum_norm_add_sq_le (consensusDisagree xhat) (consensusDisagree what)
    linarith [sum_norm_sq_consensusDisagree_le xhat]
  refine ⟨?_, ?_⟩ <;> rw [consensusLyapunovEnergy_apply]
  · nlinarith [min_le_left rho beta, min_le_right rho beta]
  · nlinarith

theorem consensusLyapunovEnergy_nonneg {rho beta : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (xhat what : V → AgentVec n) :
    0 ≤ consensusLyapunovEnergy rho beta xhat what := by
  have hlow := (consensusLyapunovEnergy_bounds hrho hbeta xhat what).1
  have : 0 < min rho beta := lt_min hrho hbeta
  have : 0 ≤ (∑ i, ‖xhat i‖ ^ 2) + (∑ i, ‖consensusDisagree what i‖ ^ 2) := by positivity
  nlinarith

theorem half_rho_sum_norm_sq_le_consensusLyapunovEnergy {rho beta : ℝ}
    (_ : 0 < rho) (_ : 0 < beta) (xhat what : V → AgentVec n) :
    (rho / 2) * ∑ i, ‖xhat i‖ ^ 2 ≤ consensusLyapunovEnergy rho beta xhat what := by
  rw [consensusLyapunovEnergy_apply]
  have : 0 ≤ ((rho + beta) / 2) * ∑ i, ‖consensusDisagree what i‖ ^ 2 := by positivity
  have : 0 ≤ (beta / 2) * ∑ i, ‖consensusDisagree xhat i + consensusDisagree what i‖ ^ 2 := by
    positivity
  linarith

theorem norm_sq_le_consensusLyapunovEnergy {rho beta : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (xhat what : V → AgentVec n) :
    ‖xhat‖ ^ 2 ≤ (2 / rho) * consensusLyapunovEnergy rho beta xhat what := by
  have hpi := pi_norm_sq_le_sum_norm_sq xhat
  have hVx := half_rho_sum_norm_sq_le_consensusLyapunovEnergy hrho hbeta xhat what
  rw [div_mul_eq_mul_div, le_div_iff₀ hrho]; nlinarith

theorem consensusDisagree_eq_sub_of_consensusFeasible_zeroMean {x xStar : V → AgentVec n}
    (hconsStar : IsConsensusFeasible xStar) (hzero : ∑ i, (x - xStar) i = 0) :
    consensusDisagree x = x - xStar := by
  rw [isConsensusFeasible_iff] at hconsStar
  have h1 : consensusDisagree x = consensusDisagree (x - xStar) := by
    rcases isEmpty_or_nonempty V with _ | ⟨⟨i0⟩⟩
    · funext i; exact (IsEmpty.false i).elim
    · funext i
      have hcard : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i0⟩).ne'
      have hsum_star : ∑ j, xStar j = (Fintype.card V : ℝ) • xStar i0 := by
        rw [Finset.sum_congr rfl fun j _ ↦ hconsStar j i0, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [consensusDisagree_apply, consensusAvg_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, hsum_star, smul_sub, smul_smul,
        one_div_mul_cancel hcard, one_smul]
      rw [hconsStar i i0]; abel
  rw [h1]; funext i
  simp only [consensusDisagree_apply, consensusAvg_apply, hzero, smul_zero, sub_zero]

theorem consensusLyapunovEnergy_hasDerivAt_bound_on [DecidableEq V]
    (S : Set ℝ) {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ}
    {A : ℝ → ℝ} {varrho lam2 rho beta : ℝ} (hA_pos : ∀ t ∈ S, 0 < A t)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (heq : ∀ t ∈ S, IsConsensusMASEquilibrium W f (A t) varrho xStar wStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -rho * A t * lam2 * (∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2) -
        beta * A t * lam2 * (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2) -
        rho * varrho *
          (∑ i, inner ℝ ((x t - xStar) i) (gradient (f i) (x t i) - gradient (f i) (xStar i))) -
        beta * varrho * (∑ i, inner ℝ
          (consensusDisagree (x t - xStar) i + consensusDisagree (w t - wStar) i)
          (gradient (f i) (x t i) - gradient (f i) (xStar i))) := by
  let xhat : ℝ → V → AgentVec n := fun t ↦ x t - xStar
  let what : ℝ → V → AgentVec n := fun t ↦ w t - wStar
  let gdiff : ℝ → V → AgentVec n := fun t i ↦ gradient (f i) (x t i) - gradient (f i) (xStar i)
  let xdot : ℝ → V → AgentVec n := fun t i ↦
    -varrho • gdiff t i - A t • graphLapApply W (xhat t) i - A t • graphLapApply W (what t) i
  let wdot : ℝ → V → AgentVec n := fun t i ↦ A t • graphLapApply W (xhat t) i
  refine ⟨fun t ↦ rho * (∑ i, inner ℝ (xhat t i) (xdot t i)) +
      (rho + beta) * (∑ i, inner ℝ (consensusDisagree (what t) i) (consensusDisagree (wdot t) i)) +
      beta * (∑ i, inner ℝ (consensusDisagree (xhat t) i + consensusDisagree (what t) i)
        (consensusDisagree (xdot t) i + consensusDisagree (wdot t) i)), fun t ht ↦ ?_⟩
  have hAt_pos := hA_pos t ht; have hAt_ne : A t ≠ 0 := hAt_pos.ne'
  have heqt := isConsensusMASEquilibrium_iff.mp (heq t ht)
  dsimp only
  have hx_d : ∀ i, HasDerivAt (fun s ↦ xhat s i) (xdot t i) t := fun i ↦
    hasDerivAt_sub_eq (htraj t ht i).1 rfl (heqt i).1 <| by
      dsimp only [xdot, gdiff, xhat, what]
      have hsc : -(A t * (varrho / A t)) = -varrho := by field_simp
      simp only [graphLapApply_sub_apply, smul_sub, smul_smul, mul_neg, hsc]; module
  have hw_d : ∀ i, HasDerivAt (fun s ↦ what s i) (wdot t i) t := fun i ↦
    hasDerivAt_sub_eq (htraj t ht i).2 rfl (heqt i).2 <| by
      dsimp only [wdot, xhat]; simp only [graphLapApply_sub_apply]
  refine ⟨?_, ?_⟩
  · convert ((hasDerivAt_sum_norm_sq hx_d).const_mul rho).add
      (((hasDerivAt_sum_norm_sq fun i ↦ hasDerivAt_consensusDisagree hw_d i).const_mul
        (rho + beta)).add
      ((hasDerivAt_sum_norm_sq fun i ↦ (hasDerivAt_consensusDisagree hx_d i).add
        (hasDerivAt_consensusDisagree hw_d i)).const_mul beta)) using 1
    · ext s; simp [xhat, what]; ring
    · simp only [Pi.add_apply]; ring
  · set xi2 := consensusDisagree (xhat t); set eta2 := consensusDisagree (what t)
    set Lxi := ∑ i, inner ℝ (xi2 i) (graphLapApply W xi2 i)
    set Leta := ∑ i, inner ℝ (eta2 i) (graphLapApply W eta2 i)
    set xi_eta := ∑ i, inner ℝ (xi2 i) (graphLapApply W eta2 i)
    have hLx_eq := (graphLapApply_consensusDisagree W (xhat t)).symm
    have hLw_eq := (graphLapApply_consensusDisagree W (what t)).symm
    have hwdot_dis : ∀ i, consensusDisagree (wdot t) i = A t • graphLapApply W xi2 i := fun i ↦ by
      have havg0 : consensusAvg (wdot t) i = 0 := by
        simp only [consensusAvg_apply, wdot, ← Finset.smul_sum, sum_graphLapApply, smul_zero]
      rw [consensusDisagree_apply, havg0, sub_zero]; dsimp only [wdot]; rw [hLx_eq]
    have hxdot_dis : ∀ i, consensusDisagree (xdot t) i = -varrho • consensusDisagree (gdiff t) i -
        A t • graphLapApply W xi2 i - A t • graphLapApply W eta2 i := fun i ↦ by
      simp only [xdot, consensusDisagree_apply, consensusAvg_apply, Finset.sum_sub_distrib,
        ← Finset.smul_sum, sum_graphLapApply, smul_zero, sub_zero, hLx_eq, hLw_eq, smul_sub]; module
    have hinner_x : ∑ i, inner ℝ (xhat t i) (xdot t i) =
        -varrho * ∑ i, inner ℝ (xhat t i) (gdiff t i) - A t * Lxi - A t * xi_eta := by
      simp only [xdot, inner_sub_right, inner_smul_right, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [inner_graphLapApply_consensusDisagree W (xhat t) (xhat t),
        inner_graphLapApply_consensusDisagree W (xhat t) (what t)]
    have hinner_w : ∑ i, inner ℝ (eta2 i) (consensusDisagree (wdot t) i) = A t * xi_eta := by
      simp only [hwdot_dis, inner_smul_right, ← Finset.mul_sum]; rw [inner_graphLapApply_symm W]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    have hinner_xw : ∑ i, inner ℝ (xi2 i + eta2 i)
          (consensusDisagree (xdot t) i + consensusDisagree (wdot t) i) =
        -varrho * ∑ i, inner ℝ (xi2 i + eta2 i) (gdiff t i) - A t * xi_eta - A t * Leta := by
      have havg_g : ∑ i, inner ℝ (xi2 i + eta2 i) (consensusAvg (gdiff t) i) = 0 := by
        simp only [consensusAvg_apply, inner_smul_right, ← Finset.mul_sum]
        have hsum0 : ∑ i, (xi2 i + eta2 i) = 0 := by
          dsimp only [xi2, eta2]
          rw [Finset.sum_add_distrib, sum_consensusDisagree, sum_consensusDisagree, add_zero]
        rw [← sum_inner, hsum0, inner_zero_left, mul_zero]
      have hg_eq : ∑ i, inner ℝ (xi2 i + eta2 i) (consensusDisagree (gdiff t) i) =
          ∑ i, inner ℝ (xi2 i + eta2 i) (gdiff t i) := by
        have : ∀ i, inner ℝ (xi2 i + eta2 i) (gdiff t i) =
            inner ℝ (xi2 i + eta2 i) (consensusAvg (gdiff t) i) +
            inner ℝ (xi2 i + eta2 i) (consensusDisagree (gdiff t) i) := fun i ↦ by
          rw [← inner_add_right, consensusAvg_add_consensusDisagree]
        simp_rw [this, Finset.sum_add_distrib]; linarith
      simp_rw [show ∀ i, consensusDisagree (xdot t) i + consensusDisagree (wdot t) i =
        -varrho • consensusDisagree (gdiff t) i - A t • graphLapApply W eta2 i from
        fun i ↦ by rw [hxdot_dis, hwdot_dis]; abel]
      simp only [inner_sub_right, inner_smul_right, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hg_eq]; simp only [inner_add_left, Finset.sum_add_distrib]; dsimp only [xi_eta,
        Leta]; ring
    have h1 := mul_le_mul_of_nonneg_left (hlow xi2 (sum_consensusDisagree (xhat t)))
      (mul_nonneg hrho.le hAt_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (hlow eta2 (sum_consensusDisagree (what t)))
      (mul_nonneg hbeta.le hAt_pos.le)
    rw [hinner_x, hinner_w, hinner_xw]; linarith only [h1, h2]

/-- Rate constant `Υ₁` (`pre9.4.tex:891`) in Theorem 4.9. -/
noncomputable def consensusUpsilon1 (rho beta M lam2 : ℝ) : ℝ :=
  max ((rho * (1 + M ^ 2) + beta * (M ^ 2 + 1 + M ^ 2 / lam2)) / 2) (beta * lam2 / 2)

theorem consensusUpsilon1_def :
    consensusUpsilon1 = fun rho beta M lam2 ↦
      max ((rho * (1 + M ^ 2) + beta * (M ^ 2 + 1 + M ^ 2 / lam2)) / 2) (beta * lam2 / 2) := by
  unfold consensusUpsilon1; rfl

@[simp]
theorem consensusUpsilon1_apply (rho beta M lam2 : ℝ) :
    consensusUpsilon1 rho beta M lam2 =
      max ((rho * (1 + M ^ 2) + beta * (M ^ 2 + 1 + M ^ 2 / lam2)) / 2) (beta * lam2 / 2) := by
  rw [consensusUpsilon1_def]

theorem consensusLyapunovEnergy_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} (_ : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho M lam2 rho beta : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (heq : ∀ t ∈ S, IsConsensusMASEquilibrium W f (A t) varrho xStar wStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -(1 / 2) * A t *
          ((∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2) +
            (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) +
        varrho * consensusUpsilon1 rho beta M lam2 *
          ((∑ i, ‖(x t - xStar) i‖ ^ 2) +
            (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) := by
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_hasDerivAt_bound_on S hA_pos hlow hrho hbeta
    htraj heq
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  set xhat := x t - xStar; set what := w t - wStar
  set gdiff : V → AgentVec n := fun i ↦ gradient (f i) (x t i) - gradient (f i) (xStar i)
  set Sx := ∑ i, ‖xhat i‖ ^ 2; set Sx2 := ∑ i, ‖consensusDisagree xhat i‖ ^ 2
  set Sy2 := ∑ i, ‖consensusDisagree what i‖ ^ 2
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSx2 : 0 ≤ Sx2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy2 : 0 ≤ Sy2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_g1 : -∑ i, inner ℝ (xhat i) (gdiff i) ≤ ((1 + M ^ 2) / 2) * Sx := by
    simpa [xhat, gdiff, Sx, Pi.sub_apply] using msmooth_neg_inner_le hf (x t) xStar
  have hb_g2 : -∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i) ≤
      ((M ^ 2 + 1 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ i, -inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)
        ≤ ∑ i, ((1 / 2) * ‖consensusDisagree xhat i‖ ^ 2 +
            ((M ^ 2 + M ^ 2 / lam2) / 2) * ‖xhat i‖ ^ 2 +
            (lam2 / 2) * ‖consensusDisagree what i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have hcs := le_trans ((neg_le_abs _).trans (abs_real_inner_le_norm
            (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)))
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
          have hsm : ‖gdiff i‖ ≤ M * ‖xhat i‖ := (hf i).lip (x t i) (xStar i)
          have h1 : ‖consensusDisagree xhat i‖ * (M * ‖xhat i‖) ≤
              (1 / 2) * ‖consensusDisagree xhat i‖ ^ 2 + (M ^ 2 / 2) * ‖xhat i‖ ^ 2 := by
            convert young_norm_mul zero_lt_one ‖consensusDisagree xhat i‖ (M * ‖xhat i‖) using 1
            ring
          have h2 : ‖consensusDisagree what i‖ * (M * ‖xhat i‖) ≤
              (lam2 / 2) * ‖consensusDisagree what i‖ ^ 2 +
                ((M ^ 2 / lam2) / 2) * ‖xhat i‖ ^ 2 := by
            convert young_norm_mul hlam2 ‖consensusDisagree what i‖ (M * ‖xhat i‖) using 1; ring
          have hmul := mul_le_mul_of_nonneg_left hsm
            (by positivity : 0 ≤ ‖consensusDisagree xhat i‖ + ‖consensusDisagree what i‖)
          have hexp : (‖consensusDisagree xhat i‖ + ‖consensusDisagree what i‖) * (M * ‖xhat i‖) =
              ‖consensusDisagree xhat i‖ * (M * ‖xhat i‖) +
                ‖consensusDisagree what i‖ * (M * ‖xhat i‖) := by ring
          linarith only [hcs, h1, h2, hmul, hexp]
      _ = (1 / 2) * Sx2 + ((M ^ 2 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sx, Sx2, Sy2]
      _ ≤ ((M ^ 2 + 1 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 := by
          linarith [sum_norm_sq_consensusDisagree_le xhat]
  have hAt_pos := hA_pos t ht
  have hLx := mul_le_mul_of_nonneg_right hgg1 (mul_nonneg hAt_pos.le hSx2)
  have hLy := mul_le_mul_of_nonneg_right hgg2 (mul_nonneg hAt_pos.le hSy2)
  have hg1 : -rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) ≤
      (rho * varrho) * (((1 + M ^ 2) / 2) * Sx) := by
    simpa [mul_neg, neg_mul] using mul_le_mul_of_nonneg_left hb_g1 (by positivity : 0 ≤
      rho * varrho)
  have hg2 : -beta * varrho *
        (∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)) ≤
      (beta * varrho) * (((M ^ 2 + 1 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2) := by
    simpa [mul_neg, neg_mul] using
      mul_le_mul_of_nonneg_left hb_g2 (by positivity : 0 ≤ beta * varrho)
  have hUx : (rho * varrho) * (((1 + M ^ 2) / 2) * Sx) +
      (beta * varrho) * (((M ^ 2 + 1 + M ^ 2 / lam2) / 2) * Sx) ≤
      varrho * consensusUpsilon1 rho beta M lam2 * Sx :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hvarrho.le) hSx)
  have hUy : (beta * varrho) * ((lam2 / 2) * Sy2) ≤
      varrho * consensusUpsilon1 rho beta M lam2 * Sy2 :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hvarrho.le) hSy2)
  have hdiff := (hV' t ht).2
  change V' t ≤ -(1 / 2) * A t * (Sx2 + Sy2) +
    varrho * consensusUpsilon1 rho beta M lam2 * (Sx + Sy2)
  linarith only [hdiff, hLx, hLy, hg1, hg2, hUx, hUy]

private lemma consensusLyapunovEnergy_quad_to_energy {rho beta A U Sx Sy2 Vval : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (hA : 0 < A) (hU : 0 ≤ U)
    (hVb : (min rho beta / 2) * (Sx + Sy2) ≤ Vval ∧ Vval ≤ ((rho + 3 * beta) / 2) * (Sx + Sy2)) :
    -(1 / 2) * A * (Sx + Sy2) + U * (Sx + Sy2) ≤
      -(A / (rho + 3 * beta)) * Vval + (2 * U / min rho beta) * Vval := by
  have hmin_pos : 0 < min rho beta := lt_min hrho hbeta
  have hden_pos : 0 < rho + 3 * beta := by linarith
  have hA_b : -(A / (rho + 3 * beta)) * Vval ≥ -(1 / 2) * A * (Sx + Sy2) := by
    have h1 : Vval / (rho + 3 * beta) ≤ (1 / 2) * (Sx + Sy2) := by
      rw [div_le_iff₀ hden_pos]; linarith [hVb.2]
    nlinarith [show (A / (rho + 3 * beta)) * Vval = A * (Vval / (rho + 3 * beta)) by ring]
  have hV_b : U * (Sx + Sy2) ≤ (2 * U / min rho beta) * Vval := by
    have h1 : Sx + Sy2 ≤ 2 * Vval / min rho beta := by
      rw [le_div_iff₀ hmin_pos]; linarith [hVb.1]
    have h2 := mul_le_mul_of_nonneg_left h1 hU
    linarith only [h2, show U * (2 * Vval / min rho beta) = (2 * U / min rho beta) * Vval by ring]
  linarith only [hA_b, hV_b]

theorem consensusLyapunovEnergy_zeroMean_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho M lam2 rho beta : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (hzeroMean : ∀ t ∈ S, ∑ i, (x t - xStar) i = 0)
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (heq : ∀ t ∈ S, IsConsensusMASEquilibrium W f (A t) varrho xStar wStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -(A t / (rho + 3 * beta)) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
        (2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) := by
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_dissip_on S hL hA_pos hvarrho hf hlam2 hlow
    hrho hbeta hgg1 hgg2 htraj heq
  have hU_nn : 0 ≤ consensusUpsilon1 rho beta M lam2 :=
    le_trans (by positivity : 0 ≤ beta * lam2 / 2) (le_max_right _ _)
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  set xhat := x t - xStar; set what := w t - wStar
  have hdis_eq : consensusDisagree xhat = xhat := funext fun i ↦ by
    rw [consensusDisagree_apply, consensusAvg_apply]; dsimp only [xhat]
    rw [hzeroMean t ht, smul_zero, sub_zero]
  have hraw := (hV' t ht).2
  rw [hdis_eq] at hraw
  have hquad := consensusLyapunovEnergy_quad_to_energy
    (U := varrho * consensusUpsilon1 rho beta M lam2) hrho hbeta (hA_pos t ht)
    (by positivity) (consensusLyapunovEnergy_bounds hrho hbeta xhat what)
  rw [← mul_assoc 2 varrho _] at hquad
  exact hraw.trans hquad

/-- Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:809-908`), consensus-disagreement Lyapunov
dissipation inequality for MAS (4.11), using `-⟪x̂, L x̂⟫ ≤ -λ₂ ‖ξ₂‖²`. -/
theorem consensusLyapunovEnergy_hasDerivAt_le [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ}
    {A : ℝ → ℝ} {A0 varrho M lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (htraj : IsConsensusMASTrajectory W f A varrho x w)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) : ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -(1 / 2) * A0 *
          ((∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2) +
            (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) +
        varrho * consensusUpsilon1 rho beta M lam2 *
          ((∑ i, ‖(x t - xStar) i‖ ^ 2) +
            (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) := by
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_dissip_on (Set.Ici 0) hL
    (fun t ht ↦ by rw [hA t ht]; exact hA0) hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2
    (isConsensusMASTrajectory_iff.mp htraj) (fun t ht ↦ by rw [hA t ht]; exact heq)
  exact ⟨V', fun t ht ↦ ⟨(hV' t ht).1, by have h0 := (hV' t ht).2; rwa [hA t ht] at h0⟩⟩

/-- Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:893-907`), predefined-time consensus and optimal
convergence on the zero-mean invariant subspace `ξ₁ ≡ 0` (`∑ i, (x t i - xStar i) = 0`). -/
theorem consensus_predefinedTime_of_zeroMean {rho beta : ℝ} (hrho : 0 < rho) (hbeta : 0 < beta)
    {mu : ℝ → ℝ → ℝ} {mu0Deriv : ℝ → ℝ} {tp alphaEff D eps : ℝ}
    (htp : 0 < tp) (halpha : 0 < alphaEff) (hD : 0 < D) (heps : 0 < eps)
    (hB : IsGenTBGBoundB mu mu0Deriv tp) {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (hconsStar : IsConsensusFeasible xStar) (hzeroMean : ∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0)
    (henv : ∀ t : ℝ, 0 ≤ t →
      consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) ≤
        genTBGEnvelope mu alphaEff D t 0 *
          consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0 - wStar))
    (htp_eps : genTBGEnvelope mu alphaEff D tp 0 *
        consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0 - wStar) ≤
      (rho / 2) * eps ^ 2) :
    Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps := by
  have hV0_nn := consensusLyapunovEnergy_nonneg hrho hbeta (x 0 - xStar) (w 0 - wStar)
  have hopt := achievesPredefinedTimeOpt_of_genTBG_bound htp halpha hD hrho heps hV0_nn hB
    x xStar (fun t ht ↦
      (norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - wStar)).trans
        (mul_le_mul_of_nonneg_left (henv t ht) (by positivity))) htp_eps
  refine ⟨?_, hopt⟩
  refine squeeze_zero_norm' ?_ (achievesPredefinedTimeOpt_iff.mp hopt).2.2.2
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _),
    consensusDisagree_eq_sub_of_consensusFeasible_zeroMean hconsStar (hzeroMean t ht)]

/-- Rate constant `Υ₂` (`pre9.4.tex:1021`) in Theorem 4.12 under generalized smoothness. -/
noncomputable def consensusGenUpsilon2 (rho beta M lam2 : ℝ) : ℝ :=
  max ((rho * (M ^ 2 + 2) + beta * (M ^ 2 + 2 + 2 * M ^ 2 / lam2)) / 2) (beta * lam2 / 2)

theorem consensusGenUpsilon2_def :
    consensusGenUpsilon2 = fun rho beta M lam2 ↦
      max ((rho * (M ^ 2 + 2) + beta * (M ^ 2 + 2 + 2 * M ^ 2 / lam2)) / 2) (beta * lam2 / 2) := by
  unfold consensusGenUpsilon2; rfl

@[simp]
theorem consensusGenUpsilon2_apply (rho beta M lam2 : ℝ) :
    consensusGenUpsilon2 rho beta M lam2 =
      max ((rho * (M ^ 2 + 2) + beta * (M ^ 2 + 2 + 2 * M ^ 2 / lam2)) / 2) (beta * lam2 / 2) := by
  rw [consensusGenUpsilon2_def]

theorem consensusLyapunovEnergy_genSmooth_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} (_ : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho M Mtilde lam2 rho beta : ℝ}
    (hA_pos : ∀ t ∈ S, 0 < A t) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (hzeroMean : ∀ t ∈ S, ∑ i, (x t - xStar) i = 0)
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (heq : ∀ t ∈ S, IsConsensusMASEquilibrium W f (A t) varrho xStar wStar) :
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -(A t / (rho + 3 * beta)) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
        (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
        (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
          (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_hasDerivAt_bound_on S hA_pos hlow hrho hbeta
    htraj heq
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  set xhat := x t - xStar; set what := w t - wStar
  set gdiff : V → AgentVec n := fun i ↦ gradient (f i) (x t i) - gradient (f i) (xStar i)
  set Sx := ∑ i, ‖xhat i‖ ^ 2; set Sy2 := ∑ i, ‖consensusDisagree what i‖ ^ 2
  set N : ℝ := (Fintype.card V : ℝ); set C : ℝ := Mtilde ^ 2 * (M ^ 2 + 1)
  have hxi2_eq : consensusDisagree xhat = xhat := funext fun i ↦ by
    rw [consensusDisagree_apply, consensusAvg_apply]
    change xhat i - (1 / N) • ∑ j, (x t - xStar) j = xhat i
    rw [hzeroMean t ht, smul_zero, sub_zero]
  have hb_g1 : -∑ i, inner ℝ (xhat i) (gdiff i) ≤ ((M ^ 2 + 2) / 2) * Sx + N * (C / 2) := by
    simpa [xhat, gdiff, Sx, N, C, Pi.sub_apply] using gensmooth_neg_inner_le hf (x t) xStar
  have hb_g2 : -∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i) ≤
      ((M ^ 2 + 2 + 2 * M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 +
        N * ((1 + 1 / lam2) * C) := by
    have h2 : -∑ i, inner ℝ (consensusDisagree what i) (gdiff i) ≤
        (lam2 / 2) * Sy2 + (M ^ 2 / lam2) * Sx + N * ((1 / lam2) * C) := by
      simpa [xhat, gdiff, Sx, Sy2, N, C, Pi.sub_apply] using
        gensmooth_weighted_neg_inner_le hlam2 hf (consensusDisagree what) (x t) xStar
    have hsplit : -∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i) =
        (-∑ i, inner ℝ (xhat i) (gdiff i)) +
          (-∑ i, inner ℝ (consensusDisagree what i) (gdiff i)) := by
      simp only [hxi2_eq, inner_add_left, Finset.sum_add_distrib]; ring
    have hmt_c : N * (C / 2) + N * ((1 / lam2) * C) ≤ N * ((1 + 1 / lam2) * C) := by
      have : 0 ≤ N * C := by positivity
      nlinarith
    linarith only [hb_g1, h2, hsplit, hmt_c,
      show ((M ^ 2 + 2) / 2) * Sx + (M ^ 2 / lam2) * Sx =
        ((M ^ 2 + 2 + 2 * M ^ 2 / lam2) / 2) * Sx by ring]
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy2 : 0 ≤ Sy2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAt_pos := hA_pos t ht
  have hL_x := mul_le_mul_of_nonneg_right hgg1 (mul_nonneg hAt_pos.le hSx)
  have hL_y := mul_le_mul_of_nonneg_right hgg2 (mul_nonneg hAt_pos.le hSy2)
  have hU_nn : 0 ≤ consensusGenUpsilon2 rho beta M lam2 :=
    le_trans (by positivity) (le_max_right _ _)
  have hUx : rho * varrho * (((M ^ 2 + 2) / 2) * Sx) +
      beta * varrho * (((M ^ 2 + 2 + 2 * M ^ 2 / lam2) / 2) * Sx) ≤
      varrho * consensusGenUpsilon2 rho beta M lam2 * Sx :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hvarrho.le) hSx)
  have hUy : beta * varrho * ((lam2 / 2) * Sy2) ≤
      varrho * consensusGenUpsilon2 rho beta M lam2 * Sy2 :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hvarrho.le) hSy2)
  have hdiff : V' t ≤ -rho * A t * lam2 * Sx - beta * A t * lam2 * Sy2 -
      rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) -
      beta * varrho * (∑ i, inner ℝ (xhat i + consensusDisagree what i) (gdiff i)) := by
    have h0 := (hV' t ht).2; rw [hxi2_eq] at h0; exact h0
  have hg1 : -rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) ≤
      rho * varrho * (((M ^ 2 + 2) / 2) * Sx + N * (C / 2)) := by
    simpa [mul_neg, neg_mul] using
      mul_le_mul_of_nonneg_left hb_g1 (by positivity : 0 ≤ rho * varrho)
  have hg2 : -beta * varrho *
        (∑ i, inner ℝ (xhat i + consensusDisagree what i) (gdiff i)) ≤
      beta * varrho * (((M ^ 2 + 2 + 2 * M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 +
        N * ((1 + 1 / lam2) * C)) := by
    rw [← hxi2_eq]
    simpa [mul_neg, neg_mul] using
      mul_le_mul_of_nonneg_left hb_g2 (by positivity : 0 ≤ beta * varrho)
  have hraw : V' t ≤ -(1 / 2) * A t * (Sx + Sy2) +
      (varrho * consensusGenUpsilon2 rho beta M lam2) * (Sx + Sy2) +
      N * ((rho + 2 * beta + 2 * beta / lam2) / 2) * (varrho * C) := by
    linarith only [hdiff, hg1, hg2, hL_x, hL_y, hUx, hUy,
      show rho * varrho * (N * (C / 2)) + beta * varrho * (N * ((1 + 1 / lam2) * C)) =
        N * ((rho + 2 * beta + 2 * beta / lam2) / 2) * (varrho * C) by ring]
  have hquad := consensusLyapunovEnergy_quad_to_energy
    (U := varrho * consensusGenUpsilon2 rho beta M lam2) hrho hbeta hAt_pos
    (by positivity) (consensusLyapunovEnergy_bounds hrho hbeta xhat what)
  rw [← mul_assoc 2 varrho _] at hquad
  linarith only [hraw, hquad]

/-- Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:994-1022`), generalized-smoothness Lyapunov
dissipation inequality for MAS (4.11) on the zero-mean subspace `ξ₁ ≡ 0`. -/
theorem consensusLyapunovEnergy_genSmooth_hasDerivAt_le [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M Mtilde lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (hzeroMean : ∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0)
    (htraj : IsConsensusMASTrajectory W f A varrho x w)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) : ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -(A0 / (rho + 3 * beta)) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
        (2 * varrho * consensusGenUpsilon2 rho beta M lam2 / min rho beta) *
          consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) +
        (Fintype.card V : ℝ) * ((rho + 2 * beta + 2 * beta / lam2) / 2) *
          (varrho * (Mtilde ^ 2 * (M ^ 2 + 1))) := by
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_genSmooth_dissip_on (Set.Ici 0) hL
    (fun t ht ↦ by rw [hA t ht]; exact hA0) hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2 hzeroMean
    (isConsensusMASTrajectory_iff.mp htraj) (fun t ht ↦ by rw [hA t ht]; exact heq)
  exact ⟨V', fun t ht ↦ ⟨(hV' t ht).1, by have h0 := (hV' t ht).2; rwa [hA t ht] at h0⟩⟩

/-- Theorem 4.12 (`\label{tha22}`, `pre9.4.tex:1021`), predefined-time neighborhood convergence
of MAS (4.11) under generalized smoothness via affine Grönwall comparison. -/
theorem consensus_genSmooth_achievesPredefinedTimeNeighborhoodConv {rho beta k b tp : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < beta) (hk : 0 < k) (hb : 0 ≤ b) (htp : 0 < tp)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (hdiff : ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)) (V' t) t ∧
      V' t ≤ -k * consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) + b) :
    let V0 := max (consensusLyapunovEnergy rho beta (x 0 - xStar) (w 0 - wStar)) 0
    AchievesPredefinedTimeNeighborhoodConv x xStar tp
      (Real.sqrt ((2 / rho) * (b / k + V0 * Real.exp (-k * tp)))) := by
  obtain ⟨V', hV'⟩ := hdiff
  exact achievesPredefinedTimeNeighborhoodConv_of_gronwall hrho hk hb htp
    (fun s hs ↦ (hV' s hs).1) (fun s hs ↦ (hV' s hs).2) x xStar
    fun t _ ↦ half_rho_sum_norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - wStar)

theorem existsUnique_consensusMASTrajectory_const [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M A0 varrho : ℝ}
    {A : ℝ → ℝ} (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0)
    (hf : ∀ i : V, IsMSmooth M (f i)) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t :=
  existsUnique_consensusMASTrajectory W hf
    (continuousOn_const.congr fun t ht ↦ hA t ht)
    (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') varrho x0 w0

theorem existsUnique_consensusMASTrajectory_const_of_genSmooth [DecidableEq V]
    (W : WeightedGraphLaplacian V) {f : V → AgentVec n → ℝ} {M Mtilde A0 varrho : ℝ}
    {A : ℝ → ℝ} (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hf : ∀ i : V, IsGenSmooth M Mtilde (f i)) (x0 w0 : V → AgentVec n) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      ∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t :=
  existsUnique_consensusMASTrajectory_of_genSmooth W hf_loc hf
    (continuousOn_const.congr fun t ht ↦ hA t ht)
    (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') varrho x0 w0

theorem consensusMASTrajectory_zeroMean_of_tangency_on [DecidableEq V]
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ}
    {x w : ℝ → V → AgentVec n} {x0 xStar : V → AgentVec n} {T : ℝ} (hT : 0 ≤ T)
    (htraj : ∀ t ∈ Set.Icc 0 T, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (hA_ne : ∀ t ∈ Set.Icc 0 T, A t ≠ 0)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hx0 : x 0 = x0) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0) :
    ∑ i : V, (x T - xStar) i = 0 := by
  rcases isEmpty_or_nonempty V with _ | hV
  · simp [Finset.univ_eq_empty]
  · set N : ℝ := (Fintype.card V : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hV)
    have hN_ne : N ≠ 0 := hN_pos.ne'
    let S : ℝ → AgentVec n := fun t ↦ ∑ i : V, (x t i - xStar i)
    let S' : ℝ → AgentVec n := fun t ↦ (-varrho) • ∑ i : V, gradient (f i) (x t i)
    have hS_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt S (S' t) t := fun t ht ↦ by
      have hsum : HasDerivAt S (∑ i : V, A t • (-(varrho / A t) • gradient (f i) (x t i) -
          graphLapApply W (x t) i - graphLapApply W (w t) i)) t := by
        convert HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
          (htraj t ht i).1.sub_const (xStar i) using 1
        funext r; simp [S]
      have hAt : A t ≠ 0 := hA_ne t ht
      have hsc : A t * -(varrho / A t) = -varrho := by field_simp
      have hval : (∑ i : V, A t • (-(varrho / A t) • gradient (f i) (x t i) -
          graphLapApply W (x t) i - graphLapApply W (w t) i)) = S' t := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.smul_sum, sum_graphLapApply, sum_graphLapApply, sub_zero, sub_zero, smul_smul,
            hsc]
      rwa [hval] at hsum
    have hx_cont : ContinuousOn x (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun i t ht ↦ (htraj t ht i).1.continuousAt.continuousWithinAt
    obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    let R : ℝ := 2 * max Rx 0 + ‖xStar‖
    have hR : 0 ≤ R := by positivity
    choose K_fn hK0 hKlip using fun i : V ↦ (hf_loc i).bound hR
    let K : ℝ := ∑ j : V, K_fn j
    have hS_bound : ∀ t ∈ Set.Icc 0 T, ‖S' t‖ ≤ (|varrho| * K) * ‖S t‖ := fun t ht ↦ by
      let z0 : V → AgentVec n := fun i ↦ x t i - (1 / N) • S t
      have hz0_sum : ∑ i : V, (z0 i - xStar i) = 0 := by
        simp_rw [show ∀ i : V, z0 i - xStar i = (x t i - xStar i) - (1 / N) • S t from
          fun i ↦ by dsimp only [z0]; abel]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        change S t - (N * (1 / N)) • S t = 0
        rw [mul_one_div_cancel hN_ne, one_smul, sub_self]
      have hxt_le : ‖x t‖ ≤ max Rx 0 := (hRx t ht).trans (le_max_left Rx 0)
      have hS_le : ‖S t‖ ≤ N * (max Rx 0 + ‖xStar‖) := by
        calc ‖S t‖
            ≤ ∑ j : V, ‖x t j - xStar j‖ := norm_sum_le _ _
          _ ≤ ∑ j : V, (‖x t j‖ + ‖xStar j‖) :=
              Finset.sum_le_sum fun j _ ↦ norm_sub_le _ _
          _ ≤ ∑ _ : V, (max Rx 0 + ‖xStar‖) :=
              Finset.sum_le_sum fun j _ ↦ add_le_add ((norm_le_pi_norm (x t) j).trans hxt_le)
                (norm_le_pi_norm xStar j)
          _ = N * (max Rx 0 + ‖xStar‖) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have havg_le : ‖(1 / N) • S t‖ ≤ max Rx 0 + ‖xStar‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (1 / N) * ‖S t‖
            ≤ (1 / N) * (N * (max Rx 0 + ‖xStar‖)) :=
              mul_le_mul_of_nonneg_left hS_le (by positivity)
          _ = ((1 / N) * N) * (max Rx 0 + ‖xStar‖) := by ring
          _ = max Rx 0 + ‖xStar‖ := by rw [one_div_mul_cancel hN_ne, one_mul]
      have hxi_R : ∀ i : V, ‖x t i‖ ≤ R := fun i ↦ by
        have h1 : ‖x t i‖ ≤ max Rx 0 := (norm_le_pi_norm (x t) i).trans hxt_le
        have h2 : 0 ≤ max Rx 0 := le_max_right Rx 0
        have h3 : 0 ≤ ‖xStar‖ := norm_nonneg xStar
        dsimp only [R]; linarith
      have hz0i_R : ∀ i : V, ‖z0 i‖ ≤ R := fun i ↦ by
        have h1 : ‖x t i‖ ≤ max Rx 0 := (norm_le_pi_norm (x t) i).trans hxt_le
        have h2 : ‖z0 i‖ ≤ ‖x t i‖ + ‖(1 / N) • S t‖ := norm_sub_le _ _
        dsimp only [R]; linarith
      have hgrad_eq : ∑ i : V, gradient (f i) (x t i) =
          ∑ i : V, (gradient (f i) (x t i) - gradient (f i) (z0 i)) := by
        rw [Finset.sum_sub_distrib, hgrad_sub z0 hz0_sum, sub_zero]
      have hsum_le :
          ‖∑ i : V, (gradient (f i) (x t i) - gradient (f i) (z0 i))‖ ≤ K * ‖S t‖ := by
        calc ‖∑ i : V, (gradient (f i) (x t i) - gradient (f i) (z0 i))‖
            ≤ ∑ i : V, ‖gradient (f i) (x t i) - gradient (f i) (z0 i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : V, K_fn i * ‖x t i - z0 i‖ :=
              Finset.sum_le_sum fun i _ ↦ hKlip i (x t i) (z0 i) (hxi_R i) (hz0i_R i)
          _ ≤ ∑ i : V, K * ‖x t i - z0 i‖ :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun j _ ↦ hK0 j) (Finset.mem_univ i)) (norm_nonneg _)
          _ = ∑ _ : V, K * ((1 / N) * ‖S t‖) := Finset.sum_congr rfl fun i _ ↦ by
              rw [show x t i - z0 i = (1 / N) • S t from sub_sub_cancel (x t i) ((1 / N) • S t),
                norm_smul, Real.norm_of_nonneg (by positivity)]
          _ = (N * (1 / N)) * (K * ‖S t‖) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
          _ = K * ‖S t‖ := by rw [mul_one_div_cancel hN_ne, one_mul]
      simp only [S', hgrad_eq, norm_smul, Real.norm_eq_abs, abs_neg, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg varrho)
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (f := S) (f' := S') (K := |varrho| * K) (a := 0) (b := T) (c := 0)
      (fun t ht ↦ (hS_deriv t ht).hasDerivWithinAt)
      hS_bound ⟨le_rfl, hT⟩ (by dsimp only [S]; rw [hx0]; exact hinit_mean) T ⟨hT, le_rfl⟩
    simpa [S, Pi.sub_apply] using hzero

/-- Zero-mean subspace invariance for MAS (4.11) under sharp subspace tangency
`∑ i, (z i - xStar i) = 0 → ∑ i, ∇ f_i(z_i) = 0` and locally Lipschitz gradients. -/
theorem consensusMASTrajectory_zeroMean_of_tangency [DecidableEq V]
    {W : WeightedGraphLaplacian V} {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {varrho : ℝ}
    {x w : ℝ → V → AgentVec n} {x0 xStar : V → AgentVec n}
    (htraj : IsConsensusMASTrajectory W f A varrho x w)
    (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0)
    (hf_loc : ∀ i : V, HasLocallyLipschitzGrad (f i))
    (hx0 : x 0 = x0) (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0) :
    ∀ t : ℝ, 0 ≤ t → ∑ i : V, (x t - xStar) i = 0 := fun _ hT ↦
  consensusMASTrajectory_zeroMean_of_tangency_on hT
    (fun t ht ↦ isConsensusMASTrajectory_iff.mp htraj t ht.1)
    (fun t ht ↦ hA_ne t ht.1) hf_loc hx0 hinit_mean hgrad_sub

/-- Initial-value-problem form of Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:809-908`): constructs
the unique global `[0, ∞)` trajectory `(x, w)` of MAS (4.11) from `(x0, w0)` and establishes its
Lyapunov dissipation bound. -/
theorem consensus_ivp_lyapunovEnergy_hasDerivAt_le [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ}
    {A : ℝ → ℝ} {A0 varrho M lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    (x0 w0 : V → AgentVec n) {xStar wStar : V → AgentVec n}
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar))
          (V' t) t ∧
        V' t ≤ -(1 / 2) * A0 *
            ((∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2) +
              (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) +
          varrho * consensusUpsilon1 rho beta M lam2 *
            ((∑ i, ‖(x t - xStar) i‖ ^ 2) +
              (∑ i, ‖consensusDisagree (w t - wStar) i‖ ^ 2)) := by
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory_const W hA0 hA hf x0 w0
  exact ⟨x, w, hinit, htraj, huniq, consensusLyapunovEnergy_hasDerivAt_le hL hA0 hA hvarrho hf
    hlam2 hlow hrho hbeta hgg1 hgg2 htraj heq⟩

/-- Initial-value-problem form of Theorem 4.9 (`\label{thxx}`, `pre9.4.tex:893-907`): constructs
the unique global `[0, ∞)` trajectory `(x, w)` of MAS (4.11) from `(x0, w0)`, verifies zero-mean
invariance `∑ i, (x t - xStar) i = 0` under subspace tangency, and unconditionally establishes
consensus convergence and predefined-time optimality via exponential Grönwall decay. -/
theorem consensus_ivp_predefinedTime [DecidableEq V] {W : WeightedGraphLaplacian V}
    (hL : ConnectedLaplacianData W.matrix) {f : V → AgentVec n → ℝ}
    {A : ℝ → ℝ} {A0 varrho M lam2 rho beta tp eps : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta) (hgg1 : rho * lam2 ≥ 1 / 2) (hgg2 : beta * lam2 ≥ 1 / 2)
    {xStar wStar : V → AgentVec n}
    (hgrad_sub : ∀ z : V → AgentVec n,
      ∑ i : V, (z i - xStar i) = 0 → ∑ i : V, gradient (f i) (z i) = 0)
    (x0 w0 : V → AgentVec n)
    (hinit_mean : ∑ i : V, (x0 i - xStar i) = 0)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar)
    (hk : 0 < A0 / (rho + 3 * beta) -
      2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta)
    (htp : 0 < tp) (heps : 0 < eps)
    (htp_eps : Real.exp (-(A0 / (rho + 3 * beta) -
          2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * tp) *
        consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar) ≤
      (rho / 2) * eps ^ 2) :
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ∑ i, (x t - xStar) i = 0) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) ∧
      AchievesPredefinedTimeOpt x xStar tp eps := by
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory_const W hA0 hA hf x0 w0
  have hzeroMean := consensusMASTrajectory_zeroMean_of_tangency htraj
    (fun t ht ↦ by rw [hA t ht]; exact hA0.ne') (fun i ↦ (hf i).hasLocallyLipschitzGrad)
    hinit.1 hinit_mean hgrad_sub
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_zeroMean_dissip_on (Set.Ici 0) hL
    (fun t ht ↦ by rw [hA t ht]; exact hA0) hvarrho hf hlam2 hlow hrho hbeta hgg1 hgg2
    hzeroMean (isConsensusMASTrajectory_iff.mp htraj) (fun t ht ↦ by rw [hA t ht]; exact heq)
  have hconsStar : IsConsensusFeasible xStar :=
    isConsensusFeasible_iff.mpr ((graphLapApply_eq_zero_iff hL xStar).mp
      (funext fun i ↦ (isConsensusMASEquilibrium_iff.mp heq i).2))
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)
  set k : ℝ := A0 / (rho + 3 * beta) -
    2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta
  have hV_deriv_le : ∀ t ∈ Set.Ici (0 : ℝ), V' t ≤ -k * Vfun t := fun t ht ↦ by
    have h0 := (hV' t ht).2; rw [hA t ht] at h0
    have h1 : -(A0 / (rho + 3 * beta)) * Vfun t +
        (2 * varrho * consensusUpsilon1 rho beta M lam2 / min rho beta) * Vfun t =
        -k * Vfun t := by dsimp only [k]; ring
    linarith only [h0, h1]
  have hV_exp : ∀ t : ℝ, 0 ≤ t → Vfun t ≤ Real.exp (-k * t) * Vfun 0 := fun t ht ↦ by
    have hg := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (fun s hs ↦ (hV' s hs).1) hV_deriv_le ht
    rwa [show -(k * (t - 0)) = -k * t by ring, mul_comm] at hg
  have hexp_env : ∀ t : ℝ, genTBGEnvelope expTBGKernel k 1 t 0 = Real.exp (-k * t) := fun t ↦ by
    simp only [genTBGEnvelope_apply, expTBGKernel_def, sub_zero, one_mul, ← Real.exp_mul]; ring_nf
  obtain ⟨hdis, hopt⟩ := consensus_predefinedTime_of_zeroMean hrho hbeta htp hk zero_lt_one heps
    (isGenTBGBoundB_expTBGKernel htp) (wStar := wStar) hconsStar hzeroMean
    (fun t ht ↦ by rw [hexp_env t]; exact hV_exp t ht)
    (by rw [hexp_env tp, hinit.1, hinit.2]; exact htp_eps)
  exact ⟨x, w, hinit, htraj, huniq, hzeroMean, hdis, hopt⟩

private lemma stronglyConvex_dissip_rate_pos {A0 varrho M l lam2 rho beta : ℝ}
    (hvarrho : 0 < varrho) (hlam2 : 0 < lam2) (hrho : 0 < rho) (hbeta : 0 < beta)
    (hrho_dom : 0 < rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
    (hA_eta : varrho / 2 < A0) :
    0 < 2 * min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) / (rho + 3 * beta) := by
  have hcx : 0 < varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2) :=
    mul_pos hvarrho hrho_dom
  have hcy : 0 < beta * (A0 - varrho / 2) * lam2 :=
    mul_pos (mul_pos hbeta (sub_pos.mpr hA_eta)) hlam2
  have hmin : 0 < min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) := lt_min hcx hcy
  have hden : 0 < rho + 3 * beta := by linarith
  exact div_pos (mul_pos two_pos hmin) hden

private lemma consensusLyapunovEnergy_stronglyConvex_dissip_on [DecidableEq V] (S : Set ℝ)
    {W : WeightedGraphLaplacian V} (_ : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M l lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t ∈ S, A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hsc : ∀ i : V, IsStrongConvexGrad l (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta)
    (hrho_dom : 0 < rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
    (hA_xi : beta * varrho / 2 ≤ rho * A0 * lam2) (hA_eta : varrho / 2 < A0)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (htraj : ∀ t ∈ S, ∀ i : V,
      HasDerivAt (fun s ↦ x s i) (A t • (-(varrho / A t) •
        gradient (f i) (x t i) - graphLapApply W (x t) i - graphLapApply W (w t) i)) t ∧
      HasDerivAt (fun s ↦ w s i) (A t • graphLapApply W (x t) i) t)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    let k := 2 * min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) / (rho + 3 * beta)
    ∃ V' : ℝ → ℝ, ∀ t ∈ S,
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar))
        (V' t) t ∧
      V' t ≤ -k * consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) := by
  intro k
  have hA_pos : ∀ t ∈ S, 0 < A t := fun t ht ↦ by rw [hA t ht]; exact hA0
  have heq_on : ∀ t ∈ S, IsConsensusMASEquilibrium W f (A t) varrho xStar wStar :=
    fun t ht ↦ by rw [hA t ht]; exact heq
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_hasDerivAt_bound_on S hA_pos hlow hrho hbeta
    htraj heq_on
  refine ⟨V', fun t ht ↦ ⟨(hV' t ht).1, ?_⟩⟩
  set xhat := x t - xStar
  set what := w t - wStar
  set gdiff : V → AgentVec n := fun i ↦ gradient (f i) (x t i) - gradient (f i) (xStar i)
  set Sx := ∑ i, ‖xhat i‖ ^ 2
  set Sx2 := ∑ i, ‖consensusDisagree xhat i‖ ^ 2
  set Sy2 := ∑ i, ‖consensusDisagree what i‖ ^ 2
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSx2 : 0 ≤ Sx2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSy2 : 0 ≤ Sy2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_g1 : -∑ i, inner ℝ (xhat i) (gdiff i) ≤ -l * Sx := by
    rw [← Finset.sum_neg_distrib, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsm := (hsc i).strongMonotone (xStar i) (x t i)
    rw [real_inner_comm] at hsm
    exact neg_le_neg hsm
  have hb_g2 : -∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i) ≤
      (1 / 2) * Sx2 + ((M ^ 2 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ i, -inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)
        ≤ ∑ i, ((1 / 2) * ‖consensusDisagree xhat i‖ ^ 2 +
            ((M ^ 2 + M ^ 2 / lam2) / 2) * ‖xhat i‖ ^ 2 +
            (lam2 / 2) * ‖consensusDisagree what i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          have hcs := le_trans ((neg_le_abs _).trans (abs_real_inner_le_norm
            (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)))
            (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
          have hsm : ‖gdiff i‖ ≤ M * ‖xhat i‖ := (hf i).lip (x t i) (xStar i)
          have h1 : ‖consensusDisagree xhat i‖ * (M * ‖xhat i‖) ≤
              (1 / 2) * ‖consensusDisagree xhat i‖ ^ 2 + (M ^ 2 / 2) * ‖xhat i‖ ^ 2 := by
            convert young_norm_mul zero_lt_one ‖consensusDisagree xhat i‖ (M * ‖xhat i‖) using 1
            ring
          have h2 : ‖consensusDisagree what i‖ * (M * ‖xhat i‖) ≤
              (lam2 / 2) * ‖consensusDisagree what i‖ ^ 2 +
                ((M ^ 2 / lam2) / 2) * ‖xhat i‖ ^ 2 := by
            convert young_norm_mul hlam2 ‖consensusDisagree what i‖ (M * ‖xhat i‖) using 1
            ring
          have hmul := mul_le_mul_of_nonneg_left hsm
            (by positivity : 0 ≤ ‖consensusDisagree xhat i‖ + ‖consensusDisagree what i‖)
          have hexp : (‖consensusDisagree xhat i‖ + ‖consensusDisagree what i‖) * (M * ‖xhat i‖) =
              ‖consensusDisagree xhat i‖ * (M * ‖xhat i‖) +
                ‖consensusDisagree what i‖ * (M * ‖xhat i‖) := by ring
          linarith only [hcs, h1, h2, hmul, hexp]
      _ = (1 / 2) * Sx2 + ((M ^ 2 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Sx, Sx2, Sy2]
  have hg1 : -rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) ≤
      -(rho * varrho * l) * Sx := by
    have hmul := mul_le_mul_of_nonneg_left hb_g1 (by positivity : 0 ≤ rho * varrho)
    linarith only [hmul,
      show -rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) =
        (rho * varrho) * (-∑ i, inner ℝ (xhat i) (gdiff i)) by ring,
      show (rho * varrho) * (-l * Sx) = -(rho * varrho * l) * Sx by ring]
  have hg2 : -beta * varrho *
        (∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)) ≤
      (beta * varrho / 2) * Sx2 +
        (beta * varrho * ((M ^ 2 + M ^ 2 / lam2) / 2)) * Sx +
        (beta * varrho * lam2 / 2) * Sy2 := by
    have hmul := mul_le_mul_of_nonneg_left hb_g2 (by positivity : 0 ≤ beta * varrho)
    linarith only [hmul,
      show -beta * varrho *
          (∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)) =
        (beta * varrho) *
          (-∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)) by ring,
      show (beta * varrho) *
          ((1 / 2) * Sx2 + ((M ^ 2 + M ^ 2 / lam2) / 2) * Sx + (lam2 / 2) * Sy2) =
        (beta * varrho / 2) * Sx2 +
          (beta * varrho * ((M ^ 2 + M ^ 2 / lam2) / 2)) * Sx +
          (beta * varrho * lam2 / 2) * Sy2 by ring]
  have hdiff : V' t ≤ -rho * A0 * lam2 * Sx2 - beta * A0 * lam2 * Sy2 -
      rho * varrho * (∑ i, inner ℝ (xhat i) (gdiff i)) -
      beta * varrho *
        (∑ i, inner ℝ (consensusDisagree xhat i + consensusDisagree what i) (gdiff i)) := by
    have h0 := (hV' t ht).2
    rwa [hA t ht] at h0
  set cx : ℝ := varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
  set cy : ℝ := beta * (A0 - varrho / 2) * lam2
  have hcomb : -rho * A0 * lam2 * Sx2 - beta * A0 * lam2 * Sy2 - (rho * varrho * l) * Sx +
      ((beta * varrho / 2) * Sx2 +
        (beta * varrho * ((M ^ 2 + M ^ 2 / lam2) / 2)) * Sx +
        (beta * varrho * lam2 / 2) * Sy2) =
      -(rho * A0 * lam2 - beta * varrho / 2) * Sx2 - cx * Sx - cy * Sy2 := by
    dsimp only [cx, cy]
    ring
  have hxi_nonneg : 0 ≤ (rho * A0 * lam2 - beta * varrho / 2) * Sx2 :=
    mul_nonneg (sub_nonneg.mpr hA_xi) hSx2
  have hcx_pos : 0 < cx := mul_pos hvarrho hrho_dom
  have hcy_pos : 0 < cy := mul_pos (mul_pos hbeta (sub_pos.mpr hA_eta)) hlam2
  set cmin : ℝ := min cx cy
  have hcmin_nn : 0 ≤ cmin := (lt_min hcx_pos hcy_pos).le
  have hmin_x : cmin * Sx ≤ cx * Sx := mul_le_mul_of_nonneg_right (min_le_left cx cy) hSx
  have hmin_y : cmin * Sy2 ≤ cy * Sy2 := mul_le_mul_of_nonneg_right (min_le_right cx cy) hSy2
  set Vval : ℝ := consensusLyapunovEnergy rho beta xhat what
  have hden_pos : 0 < rho + 3 * beta := by linarith
  have hV_le_sum : 2 * Vval / (rho + 3 * beta) ≤ Sx + Sy2 := by
    rw [div_le_iff₀ hden_pos]
    have hVb := (consensusLyapunovEnergy_bounds hrho hbeta xhat what).2
    linarith only [hVb,
      show ((rho + 3 * beta) / 2) * (Sx + Sy2) * 2 = (Sx + Sy2) * (rho + 3 * beta) by ring]
  have hV_mul : k * Vval ≤ cmin * (Sx + Sy2) := by
    have hmul := mul_le_mul_of_nonneg_left hV_le_sum hcmin_nn
    linarith only [hmul,
      show cmin * (2 * Vval / (rho + 3 * beta)) = k * Vval by dsimp only [k, cmin, cx, cy]; ring]
  linarith only [hdiff, hg1, hg2, hcomb, hxi_nonneg, hmin_x, hmin_y, hV_mul]

/-- Unconditional global Lyapunov dissipation inequality for MAS (4.11) under `M`-smoothness
and `l`-strong convexity without zero-mean subspace restrictions. -/
theorem consensusLyapunovEnergy_stronglyConvex_dissip [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M l lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hsc : ∀ i : V, IsStrongConvexGrad l (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta)
    (hrho_dom : 0 < rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
    (hA_xi : beta * varrho / 2 ≤ rho * A0 * lam2) (hA_eta : varrho / 2 < A0)
    {x w : ℝ → V → AgentVec n} {xStar wStar : V → AgentVec n}
    (htraj : IsConsensusMASTrajectory W f A varrho x w)
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    let k := 2 * min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) / (rho + 3 * beta)
    ∃ V' : ℝ → ℝ, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar))
        (V' t) t ∧
      V' t ≤ -k * consensusLyapunovEnergy rho beta (x t - xStar) (w t - wStar) :=
  consensusLyapunovEnergy_stronglyConvex_dissip_on (Set.Ici 0) hL hA0 hA hvarrho hf hsc
    hlam2 hlow hrho hbeta hrho_dom hA_xi hA_eta (isConsensusMASTrajectory_iff.mp htraj) heq

/-- Unconditional global exponential convergence of MAS (4.11) to equilibrium `xStar` and
consensus for arbitrary initial conditions `(x0, w0)` under `M`-smoothness and `l`-strong
convexity. -/
theorem consensus_stronglyConvex_ivp_exponential_convergence [DecidableEq V]
    {W : WeightedGraphLaplacian V} (hL : ConnectedLaplacianData W.matrix)
    {f : V → AgentVec n → ℝ} {A : ℝ → ℝ} {A0 varrho M l lam2 rho beta : ℝ}
    (hA0 : 0 < A0) (hA : ∀ t : ℝ, 0 ≤ t → A t = A0) (hvarrho : 0 < varrho)
    (hf : ∀ i : V, IsMSmooth M (f i)) (hsc : ∀ i : V, IsStrongConvexGrad l (f i))
    (hlam2 : 0 < lam2)
    (hlow : ∀ v : V → AgentVec n, ∑ i, v i = 0 →
      lam2 * ∑ i, ‖v i‖ ^ 2 ≤ ∑ i, inner ℝ (v i) (graphLapApply W v i))
    (hrho : 0 < rho) (hbeta : 0 < beta)
    (hrho_dom : 0 < rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2)
    (hA_xi : beta * varrho / 2 ≤ rho * A0 * lam2) (hA_eta : varrho / 2 < A0)
    (x0 w0 : V → AgentVec n) {xStar wStar : V → AgentVec n}
    (heq : IsConsensusMASEquilibrium W f A0 varrho xStar wStar) :
    let k := 2 * min (varrho * (rho * l - beta * (M ^ 2 + M ^ 2 / lam2) / 2))
      (beta * (A0 - varrho / 2) * lam2) / (rho + 3 * beta)
    ∃ x w : ℝ → V → AgentVec n,
      (x 0 = x0 ∧ w 0 = w0) ∧
      IsConsensusMASTrajectory W f A varrho x w ∧
      (∀ x' w' : ℝ → V → AgentVec n,
        (x' 0 = x0 ∧ w' 0 = w0) →
        IsConsensusMASTrajectory W f A varrho x' w' →
        ∀ t : ℝ, 0 ≤ t → x' t = x t ∧ w' t = w t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * Real.exp (-k * t) *
        consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar))) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) := by
  intro k
  obtain ⟨x, w, hinit, htraj, huniq⟩ :=
    existsUnique_consensusMASTrajectory_const W hA0 hA hf x0 w0
  obtain ⟨V', hV'⟩ := consensusLyapunovEnergy_stronglyConvex_dissip hL hA0 hA hvarrho hf hsc
    hlam2 hlow hrho hbeta hrho_dom hA_xi hA_eta htraj heq
  let Vfun : ℝ → ℝ := fun s ↦ consensusLyapunovEnergy rho beta (x s - xStar) (w s - wStar)
  let V0 : ℝ := consensusLyapunovEnergy rho beta (x0 - xStar) (w0 - wStar)
  have hVfun0 : Vfun 0 = V0 := by simp [Vfun, V0, hinit.1, hinit.2]
  have hV0_nn : 0 ≤ V0 := consensusLyapunovEnergy_nonneg hrho hbeta (x0 - xStar) (w0 - wStar)
  have hV_exp : ∀ t : ℝ, 0 ≤ t → Vfun t ≤ Real.exp (-k * t) * V0 := fun t ht ↦ by
    have hg := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul
      (g := Vfun) (fun s hs ↦ (hV' s hs).1) (fun s hs ↦ (hV' s hs).2) ht
    rwa [show -(k * (t - 0)) = -k * t by ring, hVfun0, mul_comm] at hg
  have hx_bound : ∀ t : ℝ, 0 ≤ t →
      ‖x t - xStar‖ ≤ Real.sqrt ((2 / rho) * Real.exp (-k * t) * V0) := fun t ht ↦ by
    have hnonneg : 0 ≤ (2 / rho) * Real.exp (-k * t) * V0 := by positivity
    rw [Real.le_sqrt (norm_nonneg _) hnonneg]
    have h1 := norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - wStar)
    have h2 : (2 / rho) * Vfun t ≤ (2 / rho) * (Real.exp (-k * t) * V0) :=
      mul_le_mul_of_nonneg_left (hV_exp t ht) (by positivity)
    linarith only [h1, h2,
      show (2 / rho) * (Real.exp (-k * t) * V0) = (2 / rho) * Real.exp (-k * t) * V0 by ring]
  have hk_pos : 0 < k :=
    stronglyConvex_dissip_rate_pos hvarrho hlam2 hrho hbeta hrho_dom hA_eta
  have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-k) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk_pos)
    exact Real.tendsto_exp_atBot.comp hlin
  have hsqrt_tend :
      Tendsto (fun t : ℝ ↦ Real.sqrt ((2 / rho) * Real.exp (-k * t) * V0)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (2 / rho) * Real.exp (-k * t) * V0) atTop (𝓝 0) := by
      simpa using ((hexp_tend.const_mul (2 / rho)).mul_const V0)
    exact ((Real.continuous_sqrt.tendsto 0).comp hmul).trans (by rw [Real.sqrt_zero])
  have hx_tend : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hsqrt_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hx_bound t ht
  have hconsStar : IsConsensusFeasible xStar :=
    isConsensusFeasible_iff.mpr ((graphLapApply_eq_zero_iff hL xStar).mp
      (funext fun i ↦ (isConsensusMASEquilibrium_iff.mp heq i).2))
  have hdis_eq : ∀ t : ℝ, consensusDisagree (x t) = consensusDisagree (x t - xStar) := fun t ↦ by
    rw [isConsensusFeasible_iff] at hconsStar
    rcases isEmpty_or_nonempty V with _ | ⟨⟨i0⟩⟩
    · funext i; exact (IsEmpty.false i).elim
    · funext i
      have hcard : (Fintype.card V : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i0⟩).ne'
      have hsum_star : ∑ j, xStar j = (Fintype.card V : ℝ) • xStar i0 := by
        rw [Finset.sum_congr rfl fun j _ ↦ hconsStar j i0, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [consensusDisagree_apply, consensusAvg_apply, Pi.sub_apply,
        Finset.sum_sub_distrib, hsum_star, smul_sub, smul_smul,
        one_div_mul_cancel hcard, one_smul]
      rw [hconsStar i i0]; abel
  have hdis_bound : ∀ t : ℝ, 0 ≤ t →
      ‖consensusDisagree (x t)‖ ≤ Real.sqrt ((2 / rho) * Real.exp (-k * t) * V0) := fun t ht ↦ by
    rw [hdis_eq t]
    have hnonneg : 0 ≤ (2 / rho) * Real.exp (-k * t) * V0 := by positivity
    rw [Real.le_sqrt (norm_nonneg _) hnonneg]
    have h1 : ‖consensusDisagree (x t - xStar)‖ ^ 2 ≤
        ∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2 :=
      pi_norm_sq_le_sum_norm_sq _
    have h2 : ∑ i, ‖consensusDisagree (x t - xStar) i‖ ^ 2 ≤
        ∑ i, ‖(x t - xStar) i‖ ^ 2 :=
      sum_norm_sq_consensusDisagree_le _
    have h3 : (rho / 2) * ∑ i, ‖(x t - xStar) i‖ ^ 2 ≤ Vfun t :=
      half_rho_sum_norm_sq_le_consensusLyapunovEnergy hrho hbeta (x t - xStar) (w t - wStar)
    have h4 : ∑ i, ‖(x t - xStar) i‖ ^ 2 ≤ (2 / rho) * Vfun t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrho]; nlinarith
    have h5 : (2 / rho) * Vfun t ≤ (2 / rho) * (Real.exp (-k * t) * V0) :=
      mul_le_mul_of_nonneg_left (hV_exp t ht) (by positivity)
    linarith only [h1, h2, h4, h5,
      show (2 / rho) * (Real.exp (-k * t) * V0) = (2 / rho) * Real.exp (-k * t) * V0 by ring]
  have hdis_tend : Tendsto (fun t ↦ ‖consensusDisagree (x t)‖) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsqrt_tend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hdis_bound t ht
  exact ⟨x, w, hinit, htraj, huniq, hx_bound, hx_tend, hdis_tend⟩

end ConsensusLyapunovTheorems

end Papers.arxiv_2409_03188
