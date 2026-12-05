module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.LpcComparison

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Combinatorics.SpectralGraph.BlockIncidence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# MPC Window Collapse, Euler–Lagrange Conditions, and Quadratic Smoothness Descent

This module formalizes the full-component Model Predictive Control `MPC(k)` window minimization
reduction from `IsLpcSeq` (`N ≤ r`), the strong convexity of cumulative trajectory cost `totalCost`,
the discrete Euler–Lagrange optimality conditions, and the quadratic smoothness upper bound on
`totalCost x - totalCost xOpt` for Section `\ref{sec:lpc_comparison}` of:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* `mpcWindowObj`, `mpcWindowObj_def`: finite-window full-graph `MPC(k)` optimization objective.
* `isMinOn_mpcWindowObj_of_isLpcSeq`: exact reduction from `IsLpcSeq` to `mpcWindowObj`
  minimization when `N ≤ r` and `G.Connected`.
* `TrajSpace`, `strongConvexOn_totalCost`: strong convexity of the cumulative trajectory objective.
* `gradH`, `mul_norm_sq_le_inner_gradH`: per-round hitting-plus-dissimilarity gradient and
  strong monotonicity.
* `euler_lagrange_totalCost_interior`, `euler_lagrange_totalCost_last`: discrete Euler–Lagrange
  first-order conditions at interior and terminal rounds of `totalCost`.
* `totalCost_sub_opt_le`: quadratic smoothness upper bound on `totalCost x - totalCost xOpt`.
* `sum_prevAction_shift_le`: shifted-sum inequality dropping the final round.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec:lpc_comparison}` (`main.tex:300, 308-310`, Corollary `\ref{corr:lpc_sub_opt}`):
  `mpcWindowObj`, `isMinOn_mpcWindowObj_of_isLpcSeq`, `euler_lagrange_totalCost_interior`,
  `euler_lagrange_totalCost_last`, `totalCost_sub_opt_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Full-Component MPC Window Objective and LPC Collapse -/

section MpcCollapse

/-- Dropping the last round bounds a shifted nonnegative sequence sum by the full `Fin T` sum. -/
theorem sum_prevAction_shift_le {T : ℕ} (g : Fin T → ℝ) (hg : ∀ t, 0 ≤ g t) :
    (∑ t : Fin T, if t.val = 0 then (0 : ℝ) else g ⟨t.val - 1, by omega⟩) ≤
      ∑ t : Fin T, g t := by
  cases T with
  | zero => simp
  | succ T' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, ↓reduceIte, zero_add]
    have heq : ∑ k : Fin T', (if (k.succ).val = 0 then (0 : ℝ) else
          g ⟨(k.succ).val - 1, by omega⟩) = ∑ k : Fin T', g k.castSucc := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact congrArg g (Fin.ext rfl)
    rw [heq]
    linarith [hg (Fin.last T')]

/-- Full-component `MPC(k)` window objective at round `t` starting from `prevX`. -/
def mpcWindowObj {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ τ : Fin (min k (T - t.val)),
    (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (y τ) +
      roundSwitchingCost (prevAction y prevX τ) (y τ))

/-- Definitional unfolding of `mpcWindowObj`. -/
theorem mpcWindowObj_def {T N d rDim : ℕ} {E : Type*} [Fintype E]
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (t : Fin T) (k : ℕ) (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    mpcWindowObj f A src tgt β t k prevX y =
      ∑ τ : Fin (min k (T - t.val)),
        (roundHittingPlusDissim (f ⟨t.val + τ.val, by omega⟩) A src tgt β (y τ) +
          roundSwitchingCost (prevAction y prevX τ) (y τ)) := by rfl

/-- Joint `L²` trajectory space `PiLp 2` of `T`-round joint actions in `AgentSpace N d`. -/
abbrev TrajSpace (T N d : ℕ) := PiLp 2 (fun _ : Fin T ↦ AgentSpace N d)

private lemma agentSpace_comb_apply {N d : ℕ} (a b : ℝ) (u v : AgentSpace N d) (i : Fin N) :
    (a • u + b • v) i = a • u i + b • v i := rfl

private lemma norm_sq_convex_comb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_smul_right]
  rw [norm_sub_sq_real]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma roundDissimCost_convexOn {N d rDim : ℕ} {E : Type*} [Fintype E]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (fun u : AgentSpace N d ↦ roundDissimCost A src tgt β u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hedge : ∀ e : E,
      ‖(A e).toEuclideanLin ((a • u + b • v) (src e)) -
          (A e).toEuclideanLin ((a • u + b • v) (tgt e))‖ ^ 2 ≤
        a * ‖(A e).toEuclideanLin (u (src e)) - (A e).toEuclideanLin (u (tgt e))‖ ^ 2 +
          b * ‖(A e).toEuclideanLin (v (src e)) - (A e).toEuclideanLin (v (tgt e))‖ ^ 2 := by
    intro e
    set p : EuclideanSpace ℝ (Fin rDim) :=
      (A e).toEuclideanLin (u (src e)) - (A e).toEuclideanLin (u (tgt e))
    set q : EuclideanSpace ℝ (Fin rDim) :=
      (A e).toEuclideanLin (v (src e)) - (A e).toEuclideanLin (v (tgt e))
    have hcomb : (A e).toEuclideanLin ((a • u + b • v) (src e)) -
        (A e).toEuclideanLin ((a • u + b • v) (tgt e)) = a • p + b • q := by
      simp only [agentSpace_comb_apply, map_add, map_smul, p, q]; module
    have hpq := norm_sq_convex_comb p q hab
    have hns : 0 ≤ a * b * ‖p - q‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    rw [hcomb, hpq]
    linarith
  rw [roundDissimCost_def, roundDissimCost_def, roundDissimCost_def]
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hedge e
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  calc
    (β / 2) * ∑ e : E, ‖(A e).toEuclideanLin ((a • u + b • v) (src e)) -
          (A e).toEuclideanLin ((a • u + b • v) (tgt e))‖ ^ 2
        ≤ (β / 2) * (a * ∑ e : E, ‖(A e).toEuclideanLin (u (src e)) -
              (A e).toEuclideanLin (u (tgt e))‖ ^ 2 +
            b * ∑ e : E, ‖(A e).toEuclideanLin (v (src e)) -
              (A e).toEuclideanLin (v (tgt e))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hβ zero_le_two)
    _ = a * ((β / 2) * ∑ e : E, ‖(A e).toEuclideanLin (u (src e)) -
              (A e).toEuclideanLin (u (tgt e))‖ ^ 2) +
          b * ((β / 2) * ∑ e : E, ‖(A e).toEuclideanLin (v (src e)) -
              (A e).toEuclideanLin (v (tgt e))‖ ^ 2) := by ring

private lemma strongConvexOn_roundHittingPlusDissim {N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ β : ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i)) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) :
    StrongConvexOn Set.univ μ
      (fun u : AgentSpace N d ↦ roundHittingPlusDissim f A src tgt β u) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, roundHittingPlusDissim_def]
  have hnorm : ‖u - v‖ ^ 2 = ∑ i : Fin N, ‖u i - v i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hhit : ∑ i : Fin N, f i ((a • u + b • v) i) ≤
      a * ∑ i : Fin N, f i (u i) + b * ∑ i : Fin N, f i (v i) -
        (μ / 2) * a * b * ‖u - v‖ ^ 2 := by
    have hi : ∀ i : Fin N, f i (a • u i + b • v i) ≤
        a * f i (u i) + b * f i (v i) - (μ / 2) * a * b * ‖u i - v i‖ ^ 2 := fun i ↦ by
      have h := (hf i).2 (mem_univ (u i)) (mem_univ (v i)) ha hb hab
      simp only [smul_eq_mul] at h
      rw [show (μ / 2) * a * b * ‖u i - v i‖ ^ 2 = a * b * (μ / 2 * ‖u i - v i‖ ^ 2) by ring]
      exact h
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hnorm]
    exact hsum
  have hdis := (roundDissimCost_convexOn A src tgt hβ).2 (mem_univ u) (mem_univ v) ha hb hab
  simp only [smul_eq_mul] at hdis
  linarith

private lemma convexOn_roundSwitchingCost_traj {T N d : ℕ}
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun X : TrajSpace T N d ↦
      ∑ t : Fin T, roundSwitchingCost (prevAction (fun s i ↦ X s i) x0 t) (X t)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [roundSwitchingCost_def, roundSwitchingCost_def, roundSwitchingCost_def]
  have hterm : ∀ i : Fin N,
      ‖(a • X + b • Y) t i - prevAction (fun s j ↦ (a • X + b • Y) s j) x0 t i‖ ^ 2 ≤
        a * ‖X t i - prevAction (fun s j ↦ X s j) x0 t i‖ ^ 2 +
          b * ‖Y t i - prevAction (fun s j ↦ Y s j) x0 t i‖ ^ 2 := fun i ↦ by
    set p := X t i - prevAction (fun s j ↦ X s j) x0 t i
    set q := Y t i - prevAction (fun s j ↦ Y s j) x0 t i
    have hprev : prevAction (fun s j ↦ (a • X + b • Y) s j) x0 t i =
        a • prevAction (fun s j ↦ X s j) x0 t i + b • prevAction (fun s j ↦ Y s j) x0 t i := by
      by_cases ht0 : t.val = 0
      · simp [prevAction_def, ht0, ← add_smul, hab]
      · simp [prevAction_def, ht0]
    have hcomb : (a • X + b • Y) t i - prevAction (fun s j ↦ (a • X + b • Y) s j) x0 t i =
        a • p + b • q := by
      rw [hprev]; change a • X t i + b • Y t i - _ = _; module
    have hpq := norm_sq_convex_comb p q hab
    rw [hcomb, hpq]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖p - q‖)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hhalf := mul_le_mul_of_nonneg_left (hterm i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrhs : a * ((1 / 2 : ℝ) * ‖X t i - prevAction (fun s j ↦ X s j) x0 t i‖ ^ 2) +
      b * ((1 / 2 : ℝ) * ‖Y t i - prevAction (fun s j ↦ Y s j) x0 t i‖ ^ 2) =
      (1 / 2 : ℝ) * (a * ‖X t i - prevAction (fun s j ↦ X s j) x0 t i‖ ^ 2 +
        b * ‖Y t i - prevAction (fun s j ↦ Y s j) x0 t i‖ ^ 2) := by ring
  exact hhalf.trans_eq hrhs.symm

/-- Joint `μ`-strong convexity of `totalCost` as a function on `TrajSpace T N d`. -/
theorem strongConvexOn_totalCost {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ β : ℝ}
    (hf : ∀ t i, StrongConvexOn Set.univ μ (f t i)) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ μ (fun X : TrajSpace T N d ↦
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0 (fun t i ↦ X t i)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, totalCost_def, Finset.sum_add_distrib]
  have hnorm : ‖X - Y‖ ^ 2 = ∑ t : Fin T, ‖X t - Y t‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have h1 : (∑ t : Fin T, roundHittingPlusDissim (f t) A src tgt β (fun i ↦ (a • X + b • Y) t i)) ≤
      a * (∑ t : Fin T, roundHittingPlusDissim (f t) A src tgt β (fun i ↦ X t i)) +
        b * (∑ t : Fin T, roundHittingPlusDissim (f t) A src tgt β (fun i ↦ Y t i)) -
        (μ / 2) * a * b * ‖X - Y‖ ^ 2 := by
    have ht : ∀ t : Fin T,
        roundHittingPlusDissim (f t) A src tgt β (a • X t + b • Y t) ≤
          a * roundHittingPlusDissim (f t) A src tgt β (X t) +
            b * roundHittingPlusDissim (f t) A src tgt β (Y t) -
            (μ / 2) * a * b * ‖X t - Y t‖ ^ 2 := fun t ↦ by
      have h := (strongConvexOn_roundHittingPlusDissim (hf t) hβ A src tgt).2
        (mem_univ (X t)) (mem_univ (Y t)) ha hb hab
      simp only [smul_eq_mul] at h
      rw [show (μ / 2) * a * b * ‖X t - Y t‖ ^ 2 =
        a * b * (μ / 2 * ‖X t - Y t‖ ^ 2) by ring]
      exact h
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ ht t
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hnorm]
    exact hsum
  have h2 := (convexOn_roundSwitchingCost_traj (T := T) x0).2 (mem_univ X) (mem_univ Y) ha hb hab
  simp only [smul_eq_mul] at h2
  linarith

private lemma rHopBall_eq_univ_of_connected {N : ℕ} {G : SimpleGraph (Fin N)}
    (hconn : G.Connected) {r : ℕ} (hr : N - 1 ≤ r) (i : Fin N) :
    rHopBall G r i = Finset.univ := by
  ext j
  simp only [mem_rHopBall, Finset.mem_univ, iff_true]
  have hd := dist_add_one_le_card_of_reachable (hconn i j)
  exact ⟨hconn i j, by omega⟩

private lemma lpcWindowObj_eq_mpcWindowObj_of_connected {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} (hconn : G.Connected)
    (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) {r : ℕ}
    (hr : N ≤ r) (i : Fin N) (t : Fin T) (k : ℕ)
    (prevX : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)) :
    lpcWindowObj G f A src tgt β r i t k prevX y = mpcWindowObj f A src tgt β t k prevX y := by
  have hb1 : rHopBall G (r - 1) i = Finset.univ := rHopBall_eq_univ_of_connected hconn (by omega) i
  have hb2 : rHopBall G r i = Finset.univ := rHopBall_eq_univ_of_connected hconn (by omega) i
  simp only [lpcWindowObj_def, mpcWindowObj_def, hb1, hb2, Finset.mem_univ, and_self,
    Finset.filter_true, roundHittingPlusDissim_def, roundDissimCost_def, roundSwitchingCost_def]

/-- When `N ≤ r`, `1 ≤ k`, and `G.Connected`, every `IsLpcSeq` trajectory satisfies
full-component `mpcWindowObj` optimality `yStar` at every round `t` with `x t = yStar ⟨0, _⟩`. -/
theorem isMinOn_mpcWindowObj_of_isLpcSeq {T N d rDim : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} (hconn : G.Connected)
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : E → Matrix (Fin rDim) (Fin d) ℝ} {src tgt : E → Fin N} {μ β : ℝ} (hμ : 0 < μ)
    (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i)) (hβ : 0 ≤ β) {r k : ℕ} (hr : N ≤ r)
    (hk : 1 ≤ k) {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsLpcSeq G f A src tgt β r k x0 x) (t : Fin T) :
    ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
      IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x x0 t)) Set.univ yStar ∧
        x t = yStar ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩ := by
  have hk_pos : 0 < min k (T - t.val) := lt_min hk (Nat.sub_pos_of_lt t.isLt)
  have huniq : ∀ i : Fin N, ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
      IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x x0 t)) Set.univ yStar ∧
        x t i = yStar ⟨0, hk_pos⟩ i := fun i ↦ by
    obtain ⟨yStar, _, hy_min, hy_x⟩ := (isLpcSeq_iff.1 hx) t i
    have hb2 : rHopBall G r i = Finset.univ := rHopBall_eq_univ_of_connected hconn (by omega) i
    have hset : { y : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) |
        ∀ τ j, j ∉ rHopBall G r i → y τ j = 0 } = Set.univ := by
      ext y; simp [hb2]
    have hobj : lpcWindowObj G f A src tgt β r i t k (prevAction x x0 t) =
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) := by
      funext y; exact lpcWindowObj_eq_mpcWindowObj_of_connected hconn f A src tgt β hr i t k _ y
    rw [hobj, hset] at hy_min
    exact ⟨yStar, hy_min, hy_x hk_pos⟩
  obtain ⟨y0, hy0_min, _⟩ := huniq (0 : Fin N)
  refine ⟨y0, hy0_min, funext fun i ↦ ?_⟩
  obtain ⟨yi, hyi_min, hxi⟩ := huniq i
  have heq : yi = y0 := by
    by_contra hne
    let Y1 : TrajSpace (min k (T - t.val)) N d := WithLp.toLp 2 fun τ ↦ WithLp.toLp 2 (yi τ)
    let Y2 : TrajSpace (min k (T - t.val)) N d := WithLp.toLp 2 fun τ ↦ WithLp.toLp 2 (y0 τ)
    have hne' : Y1 ≠ Y2 := fun h ↦ hne (funext fun τ ↦ funext fun j ↦
      congrArg (fun Z : TrajSpace (min k (T - t.val)) N d ↦ Z τ j) h)
    have hsc := strongConvexOn_totalCost
      (f := fun τ : Fin (min k (T - t.val)) ↦ f ⟨t.val + τ.val, by omega⟩)
      (fun τ j ↦ hf_sc _ j) hβ A src tgt (prevAction x x0 t)
    have hstrict := (hsc.strictConvexOn hμ).2 (mem_univ Y1) (mem_univ Y2) hne'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    let ym : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d) :=
      fun τ j ↦ ((1 / 2 : ℝ) • Y1 + (1 / 2 : ℝ) • Y2) τ j
    have hmpc_eq : ∀ Z : TrajSpace (min k (T - t.val)) N d,
        totalCost (fun τ : Fin (min k (T - t.val)) ↦ f ⟨t.val + τ.val, by omega⟩)
          (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β (prevAction x x0 t) (fun τ j ↦ Z τ j) =
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) (fun τ j ↦ Z τ j) := fun Z ↦ by
      simp only [totalCost_def, mpcWindowObj_def]
    have hle1 : mpcWindowObj f A src tgt β t k (prevAction x x0 t) yi ≤
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) ym := hyi_min (mem_univ _)
    have hle2 : mpcWindowObj f A src tgt β t k (prevAction x x0 t) y0 ≤
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) ym := hy0_min (mem_univ _)
    have heq_val : mpcWindowObj f A src tgt β t k (prevAction x x0 t) yi =
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) y0 :=
      le_antisymm (hyi_min (mem_univ y0)) (hy0_min (mem_univ yi))
    simp only [smul_eq_mul, hmpc_eq] at hstrict
    change mpcWindowObj f A src tgt β t k (prevAction x x0 t) ym < _ at hstrict
    linarith
  rw [hxi, heq]

end MpcCollapse

/-! ### 2. First-Order Gradients, Euler–Lagrange Equations, and Quadratic Descent -/

section FirstOrderAnalysis

private def gradDissim {N d rDim : ℕ} {E : Type*} [Fintype E]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u : AgentSpace N d) : AgentSpace N d :=
  WithLp.toLp 2 (SimpleGraph.blockIncidence src tgt fun e ↦
    β • LinearMap.adjoint (A e).toEuclideanLin ((A e).toEuclideanLin (u (src e) - u (tgt e))))

private lemma inner_gradDissim {N d rDim : ℕ} {E : Type*} [Fintype E]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u v : AgentSpace N d) :
    ⟪gradDissim A src tgt β u, v⟫_ℝ =
      β * ∑ e : E, ⟪(A e).toEuclideanLin (u (src e) - u (tgt e)),
        (A e).toEuclideanLin (v (src e) - v (tgt e))⟫_ℝ := by
  classical
  rw [PiLp.inner_apply]
  change ∑ i : Fin N, ⟪SimpleGraph.blockIncidence src tgt _ i, v i⟫_ℝ = _
  rw [SimpleGraph.sum_inner_blockIncidence, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [SimpleGraph.blockIncidenceTranspose_apply, real_inner_smul_left,
    LinearMap.adjoint_inner_left]

private lemma hasFDerivAt_roundDissimCost {N d rDim : ℕ} {E : Type*} [Fintype E]
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u : AgentSpace N d) :
    HasFDerivAt (fun w : AgentSpace N d ↦ roundDissimCost A src tgt β w)
      (innerSL ℝ (gradDissim A src tgt β u)) u := by
  let L : E → AgentSpace N d →L[ℝ] EuclideanSpace ℝ (Fin rDim) := fun e ↦
    (A e).toEuclideanLin.toContinuousLinearMap.comp
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) (src e)) -
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) (tgt e)))
  have hL_apply : ∀ e (w : AgentSpace N d),
      L e w = (A e).toEuclideanLin (w (src e)) - (A e).toEuclideanLin (w (tgt e)) := fun e w ↦ by
    simp [L]
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦
    ((L e).hasFDerivAt (x := u)).norm_sq).const_mul (β / 2)
  have hfn : (fun w : AgentSpace N d ↦ (β / 2) * ∑ e : E, ‖L e w‖ ^ 2) =
      fun w : AgentSpace N d ↦ roundDissimCost A src tgt β w := by
    funext w; rw [roundDissimCost_def]; simp_rw [hL_apply]
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    nsmul_eq_mul, smul_eq_mul, inner_gradDissim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [hL_apply e u, hL_apply e v, ← map_sub, ← map_sub]; ring

/-- Joint gradient `gradH f A src tgt β u` of `roundHittingPlusDissim f A src tgt β` on
`AgentSpace N d`. -/
def gradH {N d rDim : ℕ} {E : Type*} [Fintype E]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u : AgentSpace N d) : AgentSpace N d :=
  (WithLp.toLp 2 fun i ↦ gradient (f i) (u i)) + gradDissim A src tgt β u

private lemma gradH_eq {N d rDim : ℕ} {E : Type*} [Fintype E]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u : AgentSpace N d) :
    gradH f A src tgt β u =
      (WithLp.toLp 2 fun i ↦ gradient (f i) (u i)) + gradDissim A src tgt β u := rfl

private lemma hasFDerivAt_roundHittingPlusDissim {N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad Lf (f i) (gradient (f i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (u : AgentSpace N d) :
    HasFDerivAt (fun w : AgentSpace N d ↦ roundHittingPlusDissim f A src tgt β w)
      (innerSL ℝ (gradH f A src tgt β u)) u := by
  have hhit_i : ∀ i : Fin N, HasFDerivAt (fun w : AgentSpace N d ↦ f i (w i))
      ((innerSL ℝ (gradient (f i) (u i))).comp
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)) u := fun i ↦
    ((hf_sm i).hasFDerivAt (u i)).comp u
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i).hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hhit_i i).add
    (hasFDerivAt_roundDissimCost A src tgt β u)
  have hfn : ((fun w : AgentSpace N d ↦ ∑ i : Fin N, f i (w i)) +
        fun w : AgentSpace N d ↦ roundDissimCost A src tgt β w) =
      fun w : AgentSpace N d ↦ roundHittingPlusDissim f A src tgt β w := by
    funext w; rw [roundHittingPlusDissim_def]; rfl
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    innerSL_apply_apply]
  rw [gradH_eq, inner_add_left, PiLp.inner_apply]
  rfl

/-- Strong monotonicity of `gradH f A src tgt β` under `μ`-strong convexity and `Lf`-smoothness. -/
theorem mul_norm_sq_le_inner_gradH {N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hf_sc : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hf_sm : ∀ i, TauCeti.HasLipschitzGrad Lf (f i) (gradient (f i))) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (u v : AgentSpace N d) :
    μ * ‖u - v‖ ^ 2 ≤ ⟪gradH f A src tgt β u - gradH f A src tgt β v, u - v⟫_ℝ := by
  have hsc := strongConvexOn_roundHittingPlusDissim hf_sc hβ A src tgt
  have hg : ∀ w : AgentSpace N d, HasGradientAt
      (fun z : AgentSpace N d ↦ roundHittingPlusDissim f A src tgt β z)
      (gradH f A src tgt β w) w := fun w ↦
    PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_roundHittingPlusDissim hf_sm A src tgt β w)
  exact (PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun w _ ↦ hg w)).1 hsc v (mem_univ v) u (mem_univ u)

private lemma hasDerivAt_half_norm_sq_add_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖a + s • b‖ ^ 2) ⟪a, b⟫_ℝ 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hnsq := (hasFDerivAt_id (a + (0 : ℝ) • b)).norm_sq
  have hderiv := ((hnsq.comp (0 : ℝ) h1.hasFDerivAt).const_mul (1 / 2 : ℝ)).hasDerivAt
  refine hderiv.congr_deriv ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, id_eq, zero_smul, add_zero,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma hasDerivAt_totalCost_line {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x v : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0
        (fun t i ↦ x t i + s • v t i))
      (∑ t : Fin T, (⟪gradH (f t) A src tgt β (WithLp.toLp 2 (x t)), WithLp.toLp 2 (v t)⟫_ℝ +
        ∑ i : Fin N, ⟪x t i - prevAction x x0 t i,
          v t i - prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i⟫_ℝ)) 0 := by
  let xLine : ℝ → Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun s t i ↦ x t i + s • v t i
  have hprev_line : ∀ s (t : Fin T) (i : Fin N),
      prevAction (xLine s) x0 t i =
        prevAction x x0 t i + s • prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i := by
    intro s t i
    by_cases ht0 : t.val = 0
    · simp [prevAction_def, ht0, smul_zero, add_zero]
    · simp [prevAction_def, ht0, xLine]
  have hround : ∀ t : Fin T,
      HasDerivAt (fun s : ℝ ↦
        roundHittingPlusDissim (f t) A src tgt β (xLine s t) +
          roundSwitchingCost (prevAction (xLine s) x0 t) (xLine s t))
        (⟪gradH (f t) A src tgt β (WithLp.toLp 2 (x t)), WithLp.toLp 2 (v t)⟫_ℝ +
          ∑ i : Fin N, ⟪x t i - prevAction x x0 t i,
            v t i - prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i⟫_ℝ) 0 := fun t ↦ by
    have hH_path : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (x t) + s • WithLp.toLp 2 (v t))
        (WithLp.toLp 2 (v t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 (v t))).const_add
        (WithLp.toLp 2 (x t))
    have hH_base : HasFDerivAt
        (fun w : AgentSpace N d ↦ roundHittingPlusDissim (f t) A src tgt β w)
        (innerSL ℝ (gradH (f t) A src tgt β (WithLp.toLp 2 (x t))))
        (WithLp.toLp 2 (x t) + (0 : ℝ) • WithLp.toLp 2 (v t)) := by
      simpa only [zero_smul, add_zero] using
        hasFDerivAt_roundHittingPlusDissim (hf_sm t) A src tgt β (WithLp.toLp 2 (x t))
    have hH := (hH_base.comp (0 : ℝ) hH_path.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun s : ℝ ↦ roundHittingPlusDissim (f t) A src tgt β (xLine s t)) _ 0 at hH
    have hH' : HasDerivAt (fun s : ℝ ↦ roundHittingPlusDissim (f t) A src tgt β (xLine s t))
        ⟪gradH (f t) A src tgt β (WithLp.toLp 2 (x t)), WithLp.toLp 2 (v t)⟫_ℝ 0 := by
      refine hH.congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply]
    have hsw_i : ∀ i : Fin N, HasDerivAt (fun s : ℝ ↦
        (1 / 2 : ℝ) * ‖xLine s t i - prevAction (xLine s) x0 t i‖ ^ 2)
        ⟪x t i - prevAction x x0 t i,
          v t i - prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i⟫_ℝ 0 := fun i ↦ by
      have hid_s : (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖xLine s t i - prevAction (xLine s) x0 t i‖ ^ 2) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * ‖(x t i - prevAction x x0 t i) +
            s • (v t i - prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i)‖ ^ 2 := by
        funext s; rw [hprev_line s t i]
        have hvec : (x t i + s • v t i) -
            (prevAction x x0 t i + s • prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i) =
            (x t i - prevAction x x0 t i) +
              s • (v t i - prevAction v (0 : Fin N → EuclideanSpace ℝ (Fin d)) t i) := by
          rw [smul_sub]; abel
        simp only [xLine, hvec]
      rw [hid_s]
      exact hasDerivAt_half_norm_sq_add_smul _ _
    have hsw := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hsw_i i
    have hsw_eq : (fun s : ℝ ↦ ∑ i : Fin N,
        (1 / 2 : ℝ) * ‖xLine s t i - prevAction (xLine s) x0 t i‖ ^ 2) =
        fun s : ℝ ↦ roundSwitchingCost (prevAction (xLine s) x0 t) (xLine s t) := by
      funext s; rw [roundSwitchingCost_def]
    rw [hsw_eq] at hsw
    exact hH'.add hsw
  have htot := HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) ↦ hround t
  simpa only [totalCost_def] using htot

/-- Discrete Euler–Lagrange equation at any interior round `t.val + 1 < T` for an optimal
trajectory `xOpt` minimizing `totalCost`. -/
theorem euler_lagrange_totalCost_interior {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {xOpt : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hxOpt : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0) Set.univ xOpt)
    (t : Fin T) (ht : t.val + 1 < T) :
    gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)) +
        (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t)) -
        (WithLp.toLp 2 (xOpt ⟨t.val + 1, ht⟩) - WithLp.toLp 2 (xOpt t)) = 0 := by
  let t1 : Fin T := ⟨t.val + 1, ht⟩
  let u : AgentSpace N d := gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)) +
    (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t)) -
    (WithLp.toLp 2 (xOpt t1) - WithLp.toLp 2 (xOpt t))
  let v : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun τ i ↦ if τ = t then u i else 0
  have hd := hasDerivAt_totalCost_line hf_sm A src tgt β x0 xOpt v
  have hloc : IsLocalMin (fun s : ℝ ↦ totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0
      (fun τ i ↦ xOpt τ i + s • v τ i)) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [zero_smul, add_zero]
    exact hxOpt (mem_univ _)
  have hzero := hloc.hasDerivAt_eq_zero hd
  have hcollapse : ∑ τ : Fin T, (⟪gradH (f τ) A src tgt β (WithLp.toLp 2 (xOpt τ)),
        WithLp.toLp 2 (v τ)⟫_ℝ +
      ∑ i : Fin N, ⟪xOpt τ i - prevAction xOpt x0 τ i,
        v τ i - prevAction v 0 τ i⟫_ℝ) = ⟪u, u⟫_ℝ := by
    have hsplit : ∀ τ : Fin T,
        (⟪gradH (f τ) A src tgt β (WithLp.toLp 2 (xOpt τ)), WithLp.toLp 2 (v τ)⟫_ℝ +
          ∑ i : Fin N, ⟪xOpt τ i - prevAction xOpt x0 τ i, v τ i - prevAction v 0 τ i⟫_ℝ) =
        (if τ = t then ⟪gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)), u⟫_ℝ +
          ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i, u i⟫_ℝ else 0) +
        (if τ = t1 then -∑ i : Fin N, ⟪xOpt t1 i - xOpt t i, u i⟫_ℝ else 0) := fun τ ↦ by
      have hv_τ : WithLp.toLp 2 (v τ) = if τ = t then u else 0 := by
        ext i; by_cases hτ : τ = t <;> simp [v, hτ]
      have hprev_τ : ∀ i : Fin N, prevAction v 0 τ i = if τ = t1 then u i else 0 := fun i ↦ by
        by_cases hτ0 : τ.val = 0
        · have hne1 : τ ≠ t1 := fun h ↦ by
            have := congrArg Fin.val h; simp only [t1] at this; omega
          simp [prevAction_def, hτ0, hne1]
        · have hprev_eq : prevAction v 0 τ i = v ⟨τ.val - 1, by omega⟩ i := by
            simp [prevAction_def, hτ0]
          have hsub_eq : (⟨τ.val - 1, by omega⟩ = t) ↔ τ = t1 := by
            simp only [Fin.ext_iff, t1]; omega
          simp only [hprev_eq, v, hsub_eq]
      have hne_tt1 : t ≠ t1 := fun h ↦ by
        have := congrArg Fin.val h; simp only [t1] at this; omega
      by_cases hτ : τ = t
      · subst hτ
        rw [hv_τ]
        simp_rw [hprev_τ]
        dsimp only [v]
        simp only [↓reduceIte, hne_tt1, sub_zero, add_zero]
      · by_cases hτ1 : τ = t1
        · subst hτ1
          have hne_t1t : t1 ≠ t := hne_tt1.symm
          have hprev1 : prevAction xOpt x0 t1 = xOpt t := by
            ext i; simp [prevAction_def, t1]
          rw [hv_τ]
          simp_rw [hprev_τ]
          dsimp only [v]
          simp only [hne_t1t, ↓reduceIte, inner_zero_right, zero_add, zero_sub, inner_neg_right,
            Finset.sum_neg_distrib, hprev1]
        · rw [hv_τ]
          simp_rw [hprev_τ]
          dsimp only [v]
          simp only [hτ, hτ1, ↓reduceIte, inner_zero_right, zero_add, sub_self,
            Finset.sum_const_zero]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    have h1 : ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i, u i⟫_ℝ =
        ⟪WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t), u⟫_ℝ :=
      (PiLp.inner_apply (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t)) u).symm
    have h2 : ∑ i : Fin N, ⟪xOpt t1 i - xOpt t i, u i⟫_ℝ =
        ⟪WithLp.toLp 2 (xOpt t1) - WithLp.toLp 2 (xOpt t), u⟫_ℝ :=
      (PiLp.inner_apply (WithLp.toLp 2 (xOpt t1) - WithLp.toLp 2 (xOpt t)) u).symm
    rw [h1, h2, ← inner_add_left, ← sub_eq_add_neg, ← inner_sub_left]
  rw [hcollapse, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
  exact hzero

/-- Discrete Euler–Lagrange equation at the terminal round `¬ t.val + 1 < T` for an optimal
trajectory `xOpt` minimizing `totalCost`. -/
theorem euler_lagrange_totalCost_last {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {xOpt : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hxOpt : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0) Set.univ xOpt)
    (t : Fin T) (ht : ¬ t.val + 1 < T) :
    gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)) +
        (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t)) = 0 := by
  let u : AgentSpace N d := gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)) +
    (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t))
  let v : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun τ i ↦ if τ = t then u i else 0
  have hd := hasDerivAt_totalCost_line hf_sm A src tgt β x0 xOpt v
  have hloc : IsLocalMin (fun s : ℝ ↦ totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0
      (fun τ i ↦ xOpt τ i + s • v τ i)) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [zero_smul, add_zero]
    exact hxOpt (mem_univ _)
  have hzero := hloc.hasDerivAt_eq_zero hd
  have hcollapse : ∑ τ : Fin T, (⟪gradH (f τ) A src tgt β (WithLp.toLp 2 (xOpt τ)),
        WithLp.toLp 2 (v τ)⟫_ℝ +
      ∑ i : Fin N, ⟪xOpt τ i - prevAction xOpt x0 τ i,
        v τ i - prevAction v 0 τ i⟫_ℝ) = ⟪u, u⟫_ℝ := by
    have hsplit : ∀ τ : Fin T,
        (⟪gradH (f τ) A src tgt β (WithLp.toLp 2 (xOpt τ)), WithLp.toLp 2 (v τ)⟫_ℝ +
          ∑ i : Fin N, ⟪xOpt τ i - prevAction xOpt x0 τ i, v τ i - prevAction v 0 τ i⟫_ℝ) =
        if τ = t then ⟪gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)), u⟫_ℝ +
          ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i, u i⟫_ℝ else 0 := fun τ ↦ by
      have hv_τ : WithLp.toLp 2 (v τ) = if τ = t then u else 0 := by
        ext i; by_cases hτ : τ = t <;> simp [v, hτ]
      have hprev_τ : ∀ i : Fin N, prevAction v 0 τ i = 0 := fun i ↦ by
        by_cases hτ0 : τ.val = 0
        · simp [prevAction_def, hτ0]
        · have hne : (⟨τ.val - 1, by omega⟩ : Fin T) ≠ t := fun h ↦ by
            have h1 := congrArg Fin.val h
            have hτ_lt := τ.isLt
            have ht_lt := t.isLt
            dsimp at h1
            omega
          simp [prevAction_def, hτ0, v, hne]
      by_cases hτ : τ = t
      · subst hτ
        rw [hv_τ]
        simp_rw [hprev_τ]
        dsimp only [v]
        simp only [↓reduceIte, sub_zero]
      · rw [hv_τ]
        simp_rw [hprev_τ]
        dsimp only [v]
        simp only [hτ, ↓reduceIte, inner_zero_right, sub_self, Finset.sum_const_zero, add_zero]
    simp_rw [hsplit, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    have hpi : ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i, u i⟫_ℝ =
        ⟪WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t), u⟫_ℝ :=
      (PiLp.inner_apply (WithLp.toLp 2 (xOpt t) - WithLp.toLp 2 (prevAction xOpt x0 t)) u).symm
    rw [hpi, ← inner_add_left]
  rw [hcollapse, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero
  exact hzero

private lemma half_norm_sq_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 =
      ⟪b, a - b⟫_ℝ + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
  have hid : a = b + (a - b) := by abel
  conv_lhs => rw [hid, norm_add_sq_real]
  ring

private lemma roundDissimCost_le_maxDeg {N d rDim : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {src tgt : E → Fin N} (hG : G.IsGraphOrientation src tgt)
    {A : E → Matrix (Fin rDim) (Fin d) ℝ} {m l β : ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (u : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundDissimCost A src tgt β u ≤
      (β * l * (G.maxDegree : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
  rw [roundDissimCost_def]
  have h1 : ∑ e : E, ‖(A e).toEuclideanLin (u (src e)) - (A e).toEuclideanLin (u (tgt e))‖ ^ 2 ≤
      l * ∑ e : E, ‖u (src e) - u (tgt e)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← map_sub]
    exact (hA e).norm_sq_le (u (src e) - u (tgt e))
  have h2 : (2 : ℝ) * ∑ e : E, ‖u (src e) - u (tgt e)‖ ^ 2 =
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ‖u i - u j‖ ^ 2 := by
    simpa only [SimpleGraph.blockIncidenceTranspose_apply] using
      (hG.sum_neighborFinset_norm_sub_sq u).symm
  have h3 : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ‖u i - u j‖ ^ 2 ≤
      4 * (G.maxDegree : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have hpair : ∀ i j : Fin N, ‖u i - u j‖ ^ 2 ≤ 2 * ‖u i‖ ^ 2 + 2 * ‖u j‖ ^ 2 := fun i j ↦ by
      have hsq := norm_add_sq_real (u i) (u j)
      have hsub := norm_sub_sq_real (u i) (u j)
      linarith [sq_nonneg ‖u i + u j‖]
    have hsum1 : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ‖u i - u j‖ ^ 2 ≤
        (∑ i : Fin N, ∑ _j ∈ G.neighborFinset i, (2 : ℝ) * ‖u i‖ ^ 2) +
          ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (2 : ℝ) * ‖u j‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hpair i j
    have ha : ∑ i : Fin N, ∑ _j ∈ G.neighborFinset i, (2 : ℝ) * ‖u i‖ ^ 2 =
        ∑ i : Fin N, (G.degree i : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hb : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, (2 : ℝ) * ‖u j‖ ^ 2 =
        ∑ j : Fin N, (G.degree j : ℝ) * ((2 : ℝ) * ‖u j‖ ^ 2) :=
      SimpleGraph.sum_neighborFinset_eq_sum_degree_mul G (fun j ↦ (2 : ℝ) * ‖u j‖ ^ 2)
    have hsum2 : ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ‖u i - u j‖ ^ 2 ≤
        (∑ i : Fin N, (G.degree i : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2)) +
          ∑ j : Fin N, (G.degree j : ℝ) * ((2 : ℝ) * ‖u j‖ ^ 2) :=
      hsum1.trans_eq (by rw [ha, hb])
    have hdeg : ∀ i : Fin N, (G.degree i : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2) ≤
        (G.maxDegree : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2) := fun i ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (G.degree_le_maxDegree i)) (by positivity)
    calc
      ∑ i : Fin N, ∑ j ∈ G.neighborFinset i, ‖u i - u j‖ ^ 2
          ≤ (∑ i : Fin N, (G.degree i : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2)) +
              ∑ j : Fin N, (G.degree j : ℝ) * ((2 : ℝ) * ‖u j‖ ^ 2) := hsum2
      _ ≤ (∑ i : Fin N, (G.maxDegree : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2)) +
            ∑ i : Fin N, (G.maxDegree : ℝ) * ((2 : ℝ) * ‖u i‖ ^ 2) :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hdeg i) (Finset.sum_le_sum fun i _ ↦ hdeg i)
      _ = 4 * (G.maxDegree : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
          simp_rw [← Finset.mul_sum]; ring
  have hcomb : ∑ e : E, ‖(A e).toEuclideanLin (u (src e)) - (A e).toEuclideanLin (u (tgt e))‖ ^ 2 ≤
      2 * l * (G.maxDegree : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have h2' : ∑ e : E, ‖u (src e) - u (tgt e)‖ ^ 2 ≤
        2 * (G.maxDegree : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by linarith
    have h1' := h1.trans (mul_le_mul_of_nonneg_left h2' hl)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hβ zero_le_two)
  linarith

/-- Quadratic smoothness upper bound on `totalCost x - totalCost xOpt` around any global minimizer
`xOpt` when hitting costs have `Lf`-Lipschitz gradients and `A` satisfies
`IsDissimilarityMatrix`. -/
theorem totalCost_sub_opt_le {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {src tgt : E → Fin N} (hG : G.IsGraphOrientation src tgt)
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {Lf m l β : ℝ}
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (hβ : 0 ≤ β) (hl : 0 ≤ l)
    {A : E → Matrix (Fin rDim) (Fin d) ℝ} (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {xOpt x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hxOpt : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0) Set.univ xOpt) :
    totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0 x -
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0 xOpt ≤
      ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) *
        ∑ t : Fin T, ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 := by
  let v : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun t i ↦ x t i - xOpt t i
  have hloc : IsLocalMin (fun s : ℝ ↦ totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0
      (fun t i ↦ xOpt t i + s • v t i)) 0 := by
    refine Eventually.of_forall fun s ↦ ?_
    simp only [zero_smul, add_zero]
    exact hxOpt (mem_univ _)
  have hzero : ∑ t : Fin T, (⟪gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)),
        WithLp.toLp 2 (v t)⟫_ℝ +
      ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i,
        v t i - prevAction v 0 t i⟫_ℝ) = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_totalCost_line hf_sm A src tgt β x0 xOpt v)
  have hhit : ∑ t : Fin T, ∑ i : Fin N, (f t i (x t i) - f t i (xOpt t i)) ≤
      (∑ t : Fin T, ∑ i : Fin N, ⟪gradient (f t i) (xOpt t i), v t i⟫_ℝ) +
        (Lf / 2) * ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := by
    have hti : ∀ t : Fin T, ∀ i : Fin N, f t i (x t i) - f t i (xOpt t i) ≤
        ⟪gradient (f t i) (xOpt t i), v t i⟫_ℝ + (Lf / 2) * ‖v t i‖ ^ 2 := fun t i ↦ by
      linarith [(hf_sm t i).apply_le_add_inner_add_div_norm_sq (xOpt t i) (x t i)]
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hti t i
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hdis : ∑ t : Fin T, (roundDissimCost A src tgt β (x t) -
        roundDissimCost A src tgt β (xOpt t)) ≤
      (∑ t : Fin T, ⟪gradDissim A src tgt β (WithLp.toLp 2 (xOpt t)),
          WithLp.toLp 2 (v t)⟫_ℝ) +
        (β * l * (G.maxDegree : ℝ)) * ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := by
    have ht : ∀ t : Fin T,
        roundDissimCost A src tgt β (x t) - roundDissimCost A src tgt β (xOpt t) ≤
          ⟪gradDissim A src tgt β (WithLp.toLp 2 (xOpt t)), WithLp.toLp 2 (v t)⟫_ℝ +
            (β * l * (G.maxDegree : ℝ)) * ∑ i : Fin N, ‖v t i‖ ^ 2 := fun t ↦ by
      have heq : roundDissimCost A src tgt β (x t) - roundDissimCost A src tgt β (xOpt t) =
          ⟪gradDissim A src tgt β (WithLp.toLp 2 (xOpt t)), WithLp.toLp 2 (v t)⟫_ℝ +
            roundDissimCost A src tgt β (v t) := by
        rw [roundDissimCost_def, roundDissimCost_def, roundDissimCost_def, inner_gradDissim]
        have hinner_fac : β * ∑ e : E, ⟪(A e).toEuclideanLin (xOpt t (src e) - xOpt t (tgt e)),
              (A e).toEuclideanLin (v t (src e) - v t (tgt e))⟫_ℝ =
            (β / 2) * ∑ e : E, 2 * ⟪(A e).toEuclideanLin (xOpt t (src e) - xOpt t (tgt e)),
              (A e).toEuclideanLin (v t (src e) - v t (tgt e))⟫_ℝ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
        rw [hinner_fac, ← mul_sub, ← mul_add]
        refine congrArg ((β / 2) * ·) ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        set a := (A e).toEuclideanLin (x t (src e)) - (A e).toEuclideanLin (x t (tgt e))
        set b := (A e).toEuclideanLin (xOpt t (src e)) - (A e).toEuclideanLin (xOpt t (tgt e))
        have hdiff : (A e).toEuclideanLin (v t (src e)) - (A e).toEuclideanLin (v t (tgt e)) =
            a - b := by
          simp only [v, map_sub, a, b]; abel
        have hdiff_sub : (A e).toEuclideanLin (v t (src e) - v t (tgt e)) = a - b := by
          rw [map_sub, hdiff]
        have hlin : (A e).toEuclideanLin (xOpt t (src e) - xOpt t (tgt e)) = b := by
          simp [map_sub, b]
        rw [hdiff, hdiff_sub, hlin]
        linarith [half_norm_sq_sub_eq a b]
      rw [heq]
      exact add_le_add le_rfl (roundDissimCost_le_maxDeg hG hβ hl hA (v t))
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ ht t
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    exact hsum
  have hsw : ∑ t : Fin T, (roundSwitchingCost (prevAction x x0 t) (x t) -
        roundSwitchingCost (prevAction xOpt x0 t) (xOpt t)) ≤
      (∑ t : Fin T, ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i,
          v t i - prevAction v 0 t i⟫_ℝ) +
        2 * ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := by
    have hdiff_id : ∑ t : Fin T, (roundSwitchingCost (prevAction x x0 t) (x t) -
          roundSwitchingCost (prevAction xOpt x0 t) (xOpt t)) =
        (∑ t : Fin T, ∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i,
            v t i - prevAction v 0 t i⟫_ℝ) +
          ∑ t : Fin T, ∑ i : Fin N, (1 / 2 : ℝ) * ‖v t i - prevAction v 0 t i‖ ^ 2 := by
      have ht : ∀ t : Fin T,
          roundSwitchingCost (prevAction x x0 t) (x t) -
            roundSwitchingCost (prevAction xOpt x0 t) (xOpt t) =
          (∑ i : Fin N, ⟪xOpt t i - prevAction xOpt x0 t i, v t i - prevAction v 0 t i⟫_ℝ) +
            ∑ i : Fin N, (1 / 2 : ℝ) * ‖v t i - prevAction v 0 t i‖ ^ 2 := fun t ↦ by
        rw [roundSwitchingCost_def, roundSwitchingCost_def, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hprev_v : (x t i - prevAction x x0 t i) - (xOpt t i - prevAction xOpt x0 t i) =
            v t i - prevAction v 0 t i := by
          by_cases ht0 : t.val = 0
          · simp [prevAction_def, ht0, v]
          · simp [prevAction_def, ht0, v]; abel
        have hid := half_norm_sq_sub_eq (x t i - prevAction x x0 t i)
          (xOpt t i - prevAction xOpt x0 t i)
        rwa [hprev_v] at hid
      simp_rw [ht, Finset.sum_add_distrib]
    have hsw_norm : ∑ t : Fin T, ∑ i : Fin N, (1 / 2 : ℝ) * ‖v t i - prevAction v 0 t i‖ ^ 2 ≤
        2 * ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := by
      have hterm : ∀ t : Fin T, ∀ i : Fin N,
          (1 / 2 : ℝ) * ‖v t i - prevAction v 0 t i‖ ^ 2 ≤
            ‖v t i‖ ^ 2 + ‖prevAction v 0 t i‖ ^ 2 := fun t i ↦ by
        have h1 := norm_sub_sq_real (v t i) (prevAction v 0 t i)
        have h2 := norm_add_sq_real (v t i) (prevAction v 0 t i)
        linarith [sq_nonneg ‖v t i + prevAction v 0 t i‖]
      have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
        Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm t i
      simp_rw [Finset.sum_add_distrib] at hsum1
      let g : Fin T → ℝ := fun t ↦ ∑ i : Fin N, ‖v t i‖ ^ 2
      have hprev_eq : ∀ t : Fin T, ∑ i : Fin N, ‖prevAction v 0 t i‖ ^ 2 =
          if t.val = 0 then (0 : ℝ) else g ⟨t.val - 1, by omega⟩ := fun t ↦ by
        by_cases ht0 : t.val = 0
        · simp [prevAction_def, ht0]
        · simp [prevAction_def, ht0, g]
      have hprev_sum : ∑ t : Fin T, ∑ i : Fin N, ‖prevAction v 0 t i‖ ^ 2 ≤
          ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := by
        simp_rw [hprev_eq]
        exact sum_prevAction_shift_le g fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    linarith
  have hinner_eq : (∑ t : Fin T, ∑ i : Fin N, ⟪gradient (f t i) (xOpt t i), v t i⟫_ℝ) +
      (∑ t : Fin T, ⟪gradDissim A src tgt β (WithLp.toLp 2 (xOpt t)), WithLp.toLp 2 (v t)⟫_ℝ) =
      ∑ t : Fin T, ⟪gradH (f t) A src tgt β (WithLp.toLp 2 (xOpt t)),
        WithLp.toLp 2 (v t)⟫_ℝ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [gradH_eq, inner_add_left, PiLp.inner_apply]
    rfl
  have htot_eq : totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0 x -
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0 xOpt =
      (∑ t : Fin T, ∑ i : Fin N, (f t i (x t i) - f t i (xOpt t i))) +
        (∑ t : Fin T, (roundDissimCost A src tgt β (x t) -
          roundDissimCost A src tgt β (xOpt t))) +
        (∑ t : Fin T, (roundSwitchingCost (prevAction x x0 t) (x t) -
          roundSwitchingCost (prevAction xOpt x0 t) (xOpt t))) := by
    rw [totalCost_def, totalCost_def, ← Finset.sum_sub_distrib]
    simp_rw [roundHittingPlusDissim_def]
    have hsplit : ∀ t : Fin T,
        (∑ i : Fin N, f t i (x t i) + roundDissimCost A src tgt β (x t) +
            roundSwitchingCost (prevAction x x0 t) (x t)) -
          (∑ i : Fin N, f t i (xOpt t i) + roundDissimCost A src tgt β (xOpt t) +
            roundSwitchingCost (prevAction xOpt x0 t) (xOpt t)) =
        (∑ i : Fin N, (f t i (x t i) - f t i (xOpt t i))) +
          (roundDissimCost A src tgt β (x t) - roundDissimCost A src tgt β (xOpt t)) +
          (roundSwitchingCost (prevAction x x0 t) (x t) -
            roundSwitchingCost (prevAction xOpt x0 t) (xOpt t)) := fun t ↦ by
      rw [Finset.sum_sub_distrib]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at hzero
  have hv_sq : ∑ t : Fin T, ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 =
      ∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2 := rfl
  have hcoeff : (Lf / 2) * (∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2) +
      (β * l * (G.maxDegree : ℝ)) * (∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2) +
      2 * (∑ t : Fin T, ∑ i : Fin N, ‖v t i‖ ^ 2) =
      ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) *
        (∑ t : Fin T, ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2) := by
    rw [hv_sq]; ring
  rw [htot_eq]
  linarith [hzero, hhit, hdis, hsw, hinner_eq, hcoeff]

end FirstOrderAnalysis

end Papers.arxiv_2411_08355

end
