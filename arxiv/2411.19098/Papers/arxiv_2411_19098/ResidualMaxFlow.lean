module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Li, Owen Li, "A Simple and Fast
   Algorithm for Fair Cuts", arXiv:2411.19098, https://arxiv.org/abs/2411.19098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19098.Defs
public import Papers.arxiv_2411_19098.OperatorNorm
public import Papers.arxiv_2411_19098.ThresholdCut

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Max-Flow / Min-Cut on Residual Graphs (`arXiv:2411.19098`, Section 3)

Formalization of:
- **Theorem 8 (`thm:Sherman-1.8`, `main.tex:237-243`)**: the right-stochastic matrix feasibility
  dichotomy (Corollary 1.8 of Sherman, STOC 2017), proved unconditionally under standard Lean
  axioms via Farkas's lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`).
- **General-demand flow-cut duality and exact congestion approximator existence**: proved
  unconditionally from Farkas's lemma and Lemma 10 (`threshold_cut_prefix_exists`).
- **Theorem 4 (`thm:s-t-cut-flow`, `main.tex:149-155, 337-390`)**: both the exact Section 3
  reduction `s_t_cut_flow_via_approximator` using any `α`-congestion approximator `R`, Lemma 9
  (`operator_norm_residual_le_four`), Theorem 8 (`sherman_cor_1_8`), and Lemma 10
  (`findThresholdCut_st_cut`), and the unconditional theorem `s_t_cut_flow` with canonical solver
  `residualFlowCutSolver`.

## Main definitions

- `exactCutMatrix`: the cut-incidence `1`-congestion approximator of an undirected graph `G`.
- `ResidualFlowCutResult`, `ResidualFlowCutSpec`: return type and specification of Theorem 4.
- `residualFlowCutSolver`: unconditional solver satisfying `ResidualFlowCutSpec`.

## Main results

- `sherman_cor_1_8` (**Theorem 8**, `thm:Sherman-1.8`, `main.tex:237-243`): right-stochastic
  primal/dual dichotomy.
- `exists_feasibleFlow_of_forall_cutCap`: general-demand max-flow / min-cut duality.
- `isCongestionApproximator_exactCutMatrix`: unconditional existence of a `1`-congestion
  approximator for every undirected graph `G`.
- `s_t_cut_flow_via_approximator`, `s_t_cut_flow` (**Theorem 4**, `thm:s-t-cut-flow`,
  `main.tex:149-155, 337-390`): residual graph flow-or-cut theorem.
- `s_t_cut_flow_nnz_bound`: `nnz A_2 ≤ 4 * colSparsity R * G'.arcCount` (`main.tex:342-348`).
-/

public section

namespace Papers.arxiv_2411_19098

open scoped BigOperators Matrix

/-! ### 1. Theorem 8 (`thm:Sherman-1.8`, Corollary 1.8 of Sherman STOC 2017) -/

section ShermanDichotomy

variable {ι μ κ : Type*} [Fintype ι] [Fintype μ] [Fintype κ]

/-- **Theorem 8 (`thm:Sherman-1.8`, `main.tex:237-243`, Corollary 1.8 of Sherman STOC 2017)**:
Given `B ∈ ℝ^{n × k}`, `A ∈ ℝ^{n × m}` with `‖A‖_{∞→∞} ≤ 1`, and `ε ≥ 0` (with `k ≥ 1`), either:
1. There exist right-stochastic `X ∈ Δ_k^m` and `R ∈ Δ_k^n` such that `A X ≤ B + ε R`, or
2. There exists entrywise nonnegative `Y ∈ ℝ^{k × n}` such that `tr(Y (A X - B)) > 0` for all
   `X ∈ Δ_k^m`.

Proved unconditionally via Farkas's lemma (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`).
-/
public theorem sherman_cor_1_8 [Nonempty κ]
    (A : Matrix ι μ ℝ) (B : Matrix ι κ ℝ) {ε : ℝ}
    (_hA : linftyOpNorm A ≤ 1) (hε : 0 ≤ ε) :
    (∃ (X : Matrix μ κ ℝ) (R : Matrix ι κ ℝ),
      IsRightStochastic X ∧ IsRightStochastic R ∧ ∀ i j, (A * X) i j ≤ B i j + ε * R i j) ∨
    (∃ Y : Matrix κ ι ℝ,
      (∀ j i, 0 ≤ Y j i) ∧ ∀ X : Matrix μ κ ℝ, IsRightStochastic X →
        0 < (Y * (A * X - B)).trace) := by
  classical
  let M : Matrix ((ι × κ) ⊕ (μ × κ) ⊕ μ ⊕ μ) (μ × κ) ℝ := Matrix.of fun r c ↦
    match r with
    | Sum.inl (i, j) => if c.2 = j then A i c.1 else 0
    | Sum.inr (Sum.inl (e, j)) => if c = (e, j) then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl e)) => if c.1 = e then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr e)) => if c.1 = e then -1 else 0
  let b : ((ι × κ) ⊕ (μ × κ) ⊕ μ ⊕ μ) → ℝ := fun r ↦
    match r with
    | Sum.inl (i, j) => B i j
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl _)) => 1
    | Sum.inr (Sum.inr (Sum.inr _)) => -1
  by_cases hex : ∃ x : μ × κ → ℝ, M *ᵥ x ≤ b
  · left
    rcases hex with ⟨x, hx⟩
    let X : Matrix μ κ ℝ := Matrix.of fun e j ↦ x (e, j)
    let R : Matrix ι κ ℝ := Matrix.of fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹
    have hX_nn : ∀ e j, 0 ≤ X e j := by
      intro e j
      have h := hx (Sum.inr (Sum.inl (e, j)))
      have hval : (M *ᵥ x) (Sum.inr (Sum.inl (e, j))) = -x (e, j) := by
        simp [M, Matrix.mulVec, dotProduct]
      rw [hval] at h
      dsimp only [b, X, Matrix.of_apply] at h ⊢
      linarith
    have hX_row : ∀ e, ∑ j : κ, X e j = 1 := by
      intro e
      have hle := hx (Sum.inr (Sum.inr (Sum.inl e)))
      have hge := hx (Sum.inr (Sum.inr (Sum.inr e)))
      have hval1 : (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inl e))) = ∑ j : κ, x (e, j) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp [M]
      have hval2 : (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inr e))) = -(∑ j : κ, x (e, j)) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp [M]
      rw [hval1] at hle
      rw [hval2] at hge
      dsimp only [b, X, Matrix.of_apply] at hle hge ⊢
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := κ)
    have hR : IsRightStochastic R := by
      rw [isRightStochastic_iff]
      refine ⟨fun _ _ ↦ inv_nonneg.2 (le_of_lt hcard_pos), fun _ ↦ ?_⟩
      simp [R]
    refine ⟨X, R, (isRightStochastic_iff).2 ⟨hX_nn, hX_row⟩, hR, fun i j ↦ ?_⟩
    have hle := hx (Sum.inl (i, j))
    have hval : (M *ᵥ x) (Sum.inl (i, j)) = (A * X) i j := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [M, X]
    rw [hval] at hle
    dsimp only [b] at hle
    have hR_nn : 0 ≤ ε * R i j := mul_nonneg hε (((isRightStochastic_iff).1 hR).1 i j)
    linarith
  · right
    rw [Matrix.not_exists_mulVec_le_iff] at hex
    rcases hex with ⟨y, hy_nn, hyM, hyb⟩
    let Y : Matrix κ ι ℝ := Matrix.of fun j i ↦ y (Sum.inl (i, j))
    let p : μ → ℝ := fun e ↦ y (Sum.inr (Sum.inr (Sum.inl e)))
    let q : μ → ℝ := fun e ↦ y (Sum.inr (Sum.inr (Sum.inr e)))
    have hY_nn : ∀ j i, 0 ≤ Y j i := fun j i ↦ hy_nn (Sum.inl (i, j))
    have hYA_ge : ∀ e j, q e - p e ≤ (Y * A) j e := by
      intro e j
      have h0 : (y ᵥ* M) (e, j) = 0 := congrFun hyM (e, j)
      have hexpand : (y ᵥ* M) (e, j) =
          (Y * A) j e - y (Sum.inr (Sum.inl (e, j))) + p e - q e := by
        rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        have h1 : ∑ ij : ι × κ, y (Sum.inl ij) * M (Sum.inl ij) (e, j) = (Y * A) j e := by
          rw [Fintype.sum_prod_type, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [M, Y, eq_comm]
        have h2 : ∑ ej : μ × κ, y (Sum.inr (Sum.inl ej)) * M (Sum.inr (Sum.inl ej)) (e, j) =
            -y (Sum.inr (Sum.inl (e, j))) := by
          simp [M]
        have h3 : ∑ e' : μ,
            y (Sum.inr (Sum.inr (Sum.inl e'))) * M (Sum.inr (Sum.inr (Sum.inl e'))) (e, j) =
            p e := by
          simp [M, p]
        have h4 : ∑ e' : μ,
            y (Sum.inr (Sum.inr (Sum.inr e'))) * M (Sum.inr (Sum.inr (Sum.inr e'))) (e, j) =
            -q e := by
          simp [M, q]
        rw [h1, h2, h3, h4]
        ring
      rw [hexpand] at h0
      have hu : 0 ≤ y (Sum.inr (Sum.inl (e, j))) := hy_nn (Sum.inr (Sum.inl (e, j)))
      linarith
    have hyb_eq : y ⬝ᵥ b = (Y * B).trace + ∑ e : μ, (p e - q e) := by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ ij : ι × κ, y (Sum.inl ij) * b (Sum.inl ij) = (Y * B).trace := by
        rw [Fintype.sum_prod_type, Matrix.trace]
        simp only [Matrix.diag_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply]
        rfl
      have h2 : ∑ ej : μ × κ, y (Sum.inr (Sum.inl ej)) * b (Sum.inr (Sum.inl ej)) = 0 := by
        simp [b]
      have h3 : ∑ e : μ, y (Sum.inr (Sum.inr (Sum.inl e))) * b (Sum.inr (Sum.inr (Sum.inl e))) =
          ∑ e : μ, p e := by
        simp [b, p]
      have h4 : ∑ e : μ, y (Sum.inr (Sum.inr (Sum.inr e))) * b (Sum.inr (Sum.inr (Sum.inr e))) =
          -(∑ e : μ, q e) := by
        simp [b, q]
      rw [h1, h2, h3, h4, Finset.sum_sub_distrib]
      ring
    rw [hyb_eq] at hyb
    refine ⟨Y, hY_nn, fun X hX ↦ ?_⟩
    rw [isRightStochastic_iff] at hX
    have htr : (Y * (A * X - B)).trace = ((Y * A) * X).trace - (Y * B).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    rw [htr]
    have hYAX : ∑ e : μ, (q e - p e) ≤ ((Y * A) * X).trace := by
      have htr_expand : ((Y * A) * X).trace = ∑ e : μ, ∑ j : κ, (Y * A) j e * X e j := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_comm
      rw [htr_expand]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      calc
        q e - p e = (q e - p e) * ∑ j : κ, X e j := by rw [hX.2 e, mul_one]
        _ = ∑ j : κ, (q e - p e) * X e j := Finset.mul_sum _ _ _
        _ ≤ ∑ j : κ, (Y * A) j e * X e j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hYA_ge e j) (hX.1 e j)
    have hsum_neg : ∑ e : μ, (q e - p e) = -(∑ e : μ, (p e - q e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    linarith

end ShermanDichotomy

/-! ### 2. General-demand flow-cut duality and exact congestion approximator -/

section FlowCutDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General-demand max-flow / min-cut theorem proved directly from Farkas's lemma and Lemma 10
(`threshold_cut_prefix_exists`): if a demand `d` satisfies `∑_{v ∈ S} d_v ≤ c_G(∂⃗ S)` for every
cut `S ⊆ V`, then there exists a feasible flow `f` in `G` routing `d`. -/
public theorem exists_feasibleFlow_of_forall_cutCap (G : DirGraph V) {d : V → ℝ}
    (hd : IsDemand d) (hcut : ∀ S : Finset V, demandSum d S ≤ G.cutCap S) :
    ∃ f : V → V → ℝ, IsFeasibleFlow G f ∧ RoutesDemand f d := by
  classical
  let M : Matrix ((V × V) ⊕ (V × V) ⊕ V ⊕ V) (V × V) ℝ := Matrix.of fun r e ↦
    match r with
    | Sum.inl e' => if e = e' then 1 else 0
    | Sum.inr (Sum.inl e') => if e = e' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl v)) =>
        (if v = e.1 then (1 : ℝ) else 0) - (if v = e.2 then (1 : ℝ) else 0)
    | Sum.inr (Sum.inr (Sum.inr v)) =>
        (if v = e.2 then (1 : ℝ) else 0) - (if v = e.1 then (1 : ℝ) else 0)
  let b : ((V × V) ⊕ (V × V) ⊕ V ⊕ V) → ℝ := fun r ↦
    match r with
    | Sum.inl e' => G.cap e'.1 e'.2
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl v)) => d v
    | Sum.inr (Sum.inr (Sum.inr v)) => -d v
  by_cases hex : ∃ x : V × V → ℝ, M *ᵥ x ≤ b
  · rcases hex with ⟨x, hx⟩
    let f : V → V → ℝ := fun u v ↦ x (u, v)
    have hnn : ∀ u v, 0 ≤ f u v := by
      intro u v
      have h := hx (Sum.inr (Sum.inl (u, v)))
      have hv : (M *ᵥ x) (Sum.inr (Sum.inl (u, v))) = -x (u, v) := by
        simp [M, Matrix.mulVec, dotProduct]
      rw [hv] at h
      dsimp only [b, f] at h ⊢
      linarith
    have hcap : ∀ u v, f u v ≤ G.cap u v := by
      intro u v
      have h := hx (Sum.inl (u, v))
      have hv : (M *ᵥ x) (Sum.inl (u, v)) = x (u, v) := by
        simp [M, Matrix.mulVec, dotProduct]
      rw [hv] at h
      exact h
    have hroute : RoutesDemand f d := by
      rw [routesDemand_iff]
      intro v
      have hle := hx (Sum.inr (Sum.inr (Sum.inl v)))
      have hge := hx (Sum.inr (Sum.inr (Sum.inr v)))
      have hv1 : (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inl v))) = netOutflow f v := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [M, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib]
        have hsum1 : ∑ u : V, ∑ w : V, (if v = u then x (u, w) else 0) =
            ∑ w : V, x (v, w) := by
          have hpull : ∀ u : V, ∑ w : V, (if v = u then x (u, w) else 0) =
              if v = u then ∑ w : V, x (u, w) else 0 := by
            intro u; by_cases h : v = u <;> simp [h]
          simp_rw [hpull]
          simp
        have hsum2 : ∑ u : V, ∑ w : V, (if v = w then x (u, w) else 0) =
            ∑ u : V, x (u, v) := by
          refine Finset.sum_congr rfl fun u _ ↦ by simp
        rw [hsum1, hsum2, netOutflow_eq]
      have hv2 : (M *ᵥ x) (Sum.inr (Sum.inr (Sum.inr v))) = -netOutflow f v := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        simp only [M, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_sub_distrib]
        have hsum1 : ∑ u : V, ∑ w : V, (if v = u then x (u, w) else 0) =
            ∑ w : V, x (v, w) := by
          have hpull : ∀ u : V, ∑ w : V, (if v = u then x (u, w) else 0) =
              if v = u then ∑ w : V, x (u, w) else 0 := by
            intro u; by_cases h : v = u <;> simp [h]
          simp_rw [hpull]
          simp
        have hsum2 : ∑ u : V, ∑ w : V, (if v = w then x (u, w) else 0) =
            ∑ u : V, x (u, v) := by
          refine Finset.sum_congr rfl fun u _ ↦ by simp
        rw [hsum1, hsum2, netOutflow_eq]
        dsimp only [f]
        ring
      rw [hv1] at hle
      rw [hv2] at hge
      dsimp only [b] at hle hge
      linarith
    exact ⟨f, (isFeasibleFlow_iff).2 ⟨hnn, hcap⟩, hroute⟩
  · exfalso
    rw [Matrix.not_exists_mulVec_le_iff] at hex
    rcases hex with ⟨y, hy_nn, hyM, hyb⟩
    let r : V × V → ℝ := fun e ↦ y (Sum.inl e)
    let p : V → ℝ := fun v ↦ y (Sum.inr (Sum.inr (Sum.inl v)))
    let q : V → ℝ := fun v ↦ y (Sum.inr (Sum.inr (Sum.inr v)))
    let φ : V → ℝ := fun v ↦ q v - p v
    have hr_ge : ∀ u v : V, max 0 (φ u - φ v) ≤ r (u, v) := by
      intro u v
      have h0 : (y ᵥ* M) (u, v) = 0 := congrFun hyM (u, v)
      have hexp : (y ᵥ* M) (u, v) =
          r (u, v) - y (Sum.inr (Sum.inl (u, v))) - (φ u - φ v) := by
        rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Fintype.sum_sum_type]
        have h1 : ∑ e' : V × V, y (Sum.inl e') * M (Sum.inl e') (u, v) = r (u, v) := by
          simp [M, r]
        have h2 : ∑ e' : V × V, y (Sum.inr (Sum.inl e')) * M (Sum.inr (Sum.inl e')) (u, v) =
            -y (Sum.inr (Sum.inl (u, v))) := by
          simp [M]
        have h3 : ∑ w : V,
            y (Sum.inr (Sum.inr (Sum.inl w))) * M (Sum.inr (Sum.inr (Sum.inl w))) (u, v) =
            p u - p v := by
          simp [M, p, mul_sub, Finset.sum_sub_distrib]
        have h4 : ∑ w : V,
            y (Sum.inr (Sum.inr (Sum.inr w))) * M (Sum.inr (Sum.inr (Sum.inr w))) (u, v) =
            q v - q u := by
          simp [M, q, mul_sub, Finset.sum_sub_distrib]
        rw [h1, h2, h3, h4]
        dsimp only [φ]
        ring
      rw [hexp] at h0
      have hr_nn : 0 ≤ r (u, v) := hy_nn (Sum.inl (u, v))
      have hs_nn : 0 ≤ y (Sum.inr (Sum.inl (u, v))) := hy_nn (Sum.inr (Sum.inl (u, v)))
      exact max_le hr_nn (by linarith)
    have hyb_eq : y ⬝ᵥ b = (∑ u : V, ∑ v : V, G.cap u v * r (u, v)) - φ ⬝ᵥ d := by
      rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ e : V × V, y (Sum.inl e) * b (Sum.inl e) =
          ∑ u : V, ∑ v : V, G.cap u v * r (u, v) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
      have h2 : ∑ e : V × V, y (Sum.inr (Sum.inl e)) * b (Sum.inr (Sum.inl e)) = 0 := by
        simp [b]
      have h3 : ∑ v : V, y (Sum.inr (Sum.inr (Sum.inl v))) * b (Sum.inr (Sum.inr (Sum.inl v))) =
          ∑ v : V, p v * d v := by
        simp [b, p]
      have h4 : ∑ v : V, y (Sum.inr (Sum.inr (Sum.inr v))) * b (Sum.inr (Sum.inr (Sum.inr v))) =
          -(∑ v : V, q v * d v) := by
        simp [b, q]
      have h5 : (∑ v : V, p v * d v) + -(∑ v : V, q v * d v) = -(φ ⬝ᵥ d) := by
        rw [dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [φ]
        ring
      rw [h1, h2, h3, h4, zero_add, h5]
      ring
    rw [hyb_eq] at hyb
    have hpot_le : φ ⬝ᵥ ((divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) ≤
        ∑ u : V, ∑ v : V, G.cap u v * r (u, v) := by
      rw [dotProduct_divergence_capDiag_potentialFlow]
      exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (hr_ge u v) (G.cap_nonneg u v)
    have hpos : 0 < φ ⬝ᵥ (d - (divergenceMatrix V * capDiag G) *ᵥ potentialFlow φ) := by
      rw [dotProduct_sub]
      linarith
    have hex_cut :=
      threshold_cut_prefix_exists G hd hpos (isDecreasingOrder_decreasingOrder φ)
    rcases hex_cut with ⟨k, _, hlt, _⟩
    exact not_le_of_gt hlt (hcut _)

/-- The subtype of positive-capacity cuts of an undirected graph `G`. -/
public abbrev PosCut (G : UndirGraph V) := {S : Finset V // 0 < G.toDirGraph.cutCap S}

/-- Exact cut-incidence `1`-congestion approximator `R` indexed by positive-capacity cuts of `G`:
row `S` equals `1_S / c_G(∂ S)`. -/
public noncomputable def exactCutMatrix (G : UndirGraph V) : Matrix (PosCut G) V ℝ :=
  Matrix.of fun S v ↦ if v ∈ S.1 then (G.toDirGraph.cutCap S.1)⁻¹ else 0

/-- Evaluation of `exactCutMatrix G *ᵥ d` at cut `S`: equals `Δ(S) / c_G(∂ S)`. -/
public theorem exactCutMatrix_mulVec (G : UndirGraph V) (d : V → ℝ) (S : PosCut G) :
    (exactCutMatrix G *ᵥ d) S = demandSum d S.1 / G.toDirGraph.cutCap S.1 := by
  rw [Matrix.mulVec, dotProduct, demandSum_eq_sum, div_eq_inv_mul, Finset.mul_sum]
  have h1 : ∑ v : V, exactCutMatrix G S v * d v =
      ∑ v : V, if v ∈ S.1 then (G.toDirGraph.cutCap S.1)⁻¹ * d v else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ S.1 <;> simp [exactCutMatrix, hv]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v
  simp

/-- Unconditional existence of an exact `1`-congestion approximator for every undirected graph `G`
(connected or disconnected). -/
public theorem isCongestionApproximator_exactCutMatrix (G : UndirGraph V) :
    IsCongestionApproximator G 1 (exactCutMatrix G) := by
  classical
  refine ⟨le_rfl, ?_, ?_⟩
  · intro d κ f hf hr
    have hf' := (hasCongestion_iff).1 hf
    have hr' := (routesDemand_iff).1 hr
    rw [vecLinftyNorm_le_iff hf'.1]
    intro S
    rw [exactCutMatrix_mulVec]
    have hpos : 0 < G.toDirGraph.cutCap S.1 := S.2
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hsum : demandSum d S.1 = netFlowAcross f S.1 := by
      rw [demandSum_eq_sum, Finset.sum_congr rfl fun v _ ↦ (hr' v).symm]
      exact sum_netOutflow_eq_netFlowAcross f S.1
    rw [hsum]
    exact abs_netFlowAcross_le_of_hasCongestion hf S.1
  · intro d hd
    let κ := vecLinftyNorm (exactCutMatrix G *ᵥ d)
    have hκ : 0 ≤ κ := vecLinftyNorm_nonneg _
    have hcut : ∀ S : Finset V, demandSum d S ≤ (G.toDirGraph.scale κ hκ).cutCap S := by
      intro S
      rw [DirGraph.cutCap_scale]
      rcases eq_or_lt_of_le (G.toDirGraph.cutCap_nonneg S) with h0 | hpos
      · have hzero : demandSum d S = 0 := by
          rw [demandSum_eq_sum]
          exact hd.sum_eq_zero_of_cutCap_eq_zero h0.symm
        rw [hzero, ← h0, mul_zero]
      · have hle : |(exactCutMatrix G *ᵥ d) ⟨S, hpos⟩| ≤ κ :=
          abs_le_vecLinftyNorm (exactCutMatrix G *ᵥ d) ⟨S, hpos⟩
        rw [exactCutMatrix_mulVec, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hle
        exact (le_abs_self _).trans hle
    rcases exists_feasibleFlow_of_forall_cutCap (G.toDirGraph.scale κ hκ) hd.isDemand hcut with
      ⟨f, hf, hr⟩
    refine ⟨f, ?_, hr⟩
    rw [isFeasibleFlow_iff] at hf
    rw [hasCongestion_iff, isNonnegFlow_iff]
    refine ⟨by simp, hf.1, fun u v ↦ ?_⟩
    have hfv := hf.2 u v
    simp only [DirGraph.scale_cap, UndirGraph.toDirGraph_cap] at hfv ⊢
    linarith

/-- If every `(s, t)`-cut of undirected graph `G` has positive capacity, then `stDemand s t τ`
is routable in `G` (for any `τ ≥ 0`). -/
public theorem isRoutableDemand_stDemand_of_pos_cuts (G : UndirGraph V) {s t : V} {τ : ℝ}
    (hτ : 0 ≤ τ) (hpos : ∀ S : Finset V, IsSTCut s t S → 0 < G.toDirGraph.cutCap S) :
    IsRoutableDemand G (stDemand s t τ) := by
  classical
  rw [isRoutableDemand_iff]
  let stCuts : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦ IsSTCut s t S
  by_cases hst : s = t
  · subst hst
    refine ⟨0, fun _ _ ↦ 0, hasCongestion_zero G.toDirGraph, ?_⟩
    rw [routesDemand_iff]
    intro v
    simp [netOutflow_eq_sum_sub, stDemand_apply]
  · have hne : stCuts.Nonempty :=
      ⟨{s}, Finset.mem_filter.2 ⟨Finset.mem_univ _, isSTCut_singleton hst⟩⟩
    let cmin : ℝ := stCuts.inf' hne fun S ↦ G.toDirGraph.cutCap S
    have hcmin_pos : 0 < cmin := by
      rw [Finset.lt_inf'_iff]
      intro S hS
      exact hpos S (Finset.mem_filter.1 hS).2
    let κ : ℝ := τ / cmin
    have hκ : 0 ≤ κ := div_nonneg hτ (le_of_lt hcmin_pos)
    have hcut : ∀ S : Finset V,
        demandSum (stDemand s t τ) S ≤ (G.toDirGraph.scale κ hκ).cutCap S := by
      intro S
      rw [DirGraph.cutCap_scale]
      have hdem : demandSum (stDemand s t τ) S =
          (if s ∈ S then τ else 0) - (if t ∈ S then τ else 0) := by
        rw [demandSum_eq_sum]
        simp [stDemand_apply, Finset.sum_sub_distrib]
      rw [hdem]
      by_cases hs : s ∈ S <;> by_cases ht : t ∈ S
      · simp only [hs, ht, ↓reduceIte, sub_self]
        exact mul_nonneg hκ (G.toDirGraph.cutCap_nonneg S)
      · simp only [hs, ht, ↓reduceIte, sub_zero]
        have hmem : S ∈ stCuts := Finset.mem_filter.2 ⟨Finset.mem_univ _, (isSTCut_iff).2 ⟨hs, ht⟩⟩
        have hle : cmin ≤ G.toDirGraph.cutCap S := Finset.inf'_le _ hmem
        calc τ = (τ / cmin) * cmin := (div_mul_cancel₀ τ (ne_of_gt hcmin_pos)).symm
          _ ≤ κ * G.toDirGraph.cutCap S := mul_le_mul_of_nonneg_left hle hκ
      · simp only [hs, ht, ↓reduceIte, zero_sub]
        have hnn : 0 ≤ κ * G.toDirGraph.cutCap S := mul_nonneg hκ (G.toDirGraph.cutCap_nonneg S)
        linarith
      · simp only [hs, ht, ↓reduceIte, sub_self]
        exact mul_nonneg hκ (G.toDirGraph.cutCap_nonneg S)
    rcases exists_feasibleFlow_of_forall_cutCap (G.toDirGraph.scale κ hκ)
        (isDemand_stDemand s t τ) hcut with ⟨f, hf, hr⟩
    rw [isFeasibleFlow_iff] at hf
    refine ⟨κ, f, (hasCongestion_iff).2 ⟨hκ, (isNonnegFlow_iff).2 hf.1, fun u v ↦ ?_⟩, hr⟩
    simpa [DirGraph.scale_cap] using hf.2 u v

end FlowCutDuality

/-! ### 3. Theorem 4 (`thm:s-t-cut-flow`, `main.tex:149-155, 337-390`) -/

section ResidualFlowCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Output of Theorem 4 (`thm:s-t-cut-flow`): either an `(s, t)`-cut `S` or a flow `f` routing
a demand `d`. -/
public inductive ResidualFlowCutResult (V : Type*) where
  /-- Case 1: an `(s, t)`-cut `S` of residual capacity strictly less than `τ`. -/
  | cut (S : Finset V)
  /-- Case 2: a feasible residual flow `f` routing demand `d`. -/
  | flow (f : V → V → ℝ) (d : V → ℝ)

/-- Specification of Theorem 4 (`thm:s-t-cut-flow`, `main.tex:149-155`) for undirected graph `G`,
residual graph `G'`, terminals `s, t`, flow target `τ`, and congestion error `ε`. -/
public def ResidualFlowCutSpec (G : UndirGraph V) (G' : DirGraph V) (s t : V) (τ ε : ℝ) :
    ResidualFlowCutResult V → Prop
  | .cut S => IsSTCut s t S ∧ G'.cutCap S < τ
  | .flow f d =>
      IsFeasibleFlow G' f ∧ RoutesDemand f d ∧
        ∃ r : V → V → ℝ, HasCongestion G.toDirGraph ε r ∧ RoutesDemand r (stDemand s t τ - d)

/-- Characterization of `ResidualFlowCutSpec` on a `.cut` result. -/
public theorem residualFlowCutSpec_cut_iff (G : UndirGraph V) (G' : DirGraph V) (s t : V)
    (τ ε : ℝ) (S : Finset V) :
    ResidualFlowCutSpec G G' s t τ ε (.cut S) ↔ IsSTCut s t S ∧ G'.cutCap S < τ :=
  Iff.rfl

/-- Characterization of `ResidualFlowCutSpec` on a `.flow` result. -/
public theorem residualFlowCutSpec_flow_iff (G : UndirGraph V) (G' : DirGraph V) (s t : V)
    (τ ε : ℝ) (f : V → V → ℝ) (d : V → ℝ) :
    ResidualFlowCutSpec G G' s t τ ε (.flow f d) ↔
      IsFeasibleFlow G' f ∧ RoutesDemand f d ∧
        ∃ r : V → V → ℝ, HasCongestion G.toDirGraph ε r ∧ RoutesDemand r (stDemand s t τ - d) :=
  Iff.rfl

/-- Exact Section 3 reduction proving **Theorem 4 (`thm:s-t-cut-flow`,
`main.tex:149-155, 337-390`)** from any `α`-congestion approximator `R` of `G`, using Lemma 9
(`operator_norm_residual_le_four`), Theorem 8 (`sherman_cor_1_8`), and Lemma 10
(`findThresholdCut_st_cut`). -/
public theorem s_t_cut_flow_via_approximator {ι : Type*} [Fintype ι]
    (G : UndirGraph V) {G' : DirGraph V} (hres : IsResidualGraph G G')
    (s t : V) {τ ε α : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    {R : Matrix ι V ℝ} (hR : IsCongestionApproximator G α R) :
    ∃ res : ResidualFlowCutResult V, ResidualFlowCutSpec G G' s t τ ε res := by
  classical
  -- If `s` and `t` are already separated by a zero-capacity cut in `G`, it has capacity `0 < τ`
  -- in `G' ≤ 2 • G↔`.
  by_cases hdisc : ∃ S : Finset V, IsSTCut s t S ∧ G.toDirGraph.cutCap S = 0
  · rcases hdisc with ⟨S, hSst, hS0⟩
    have hle2 := residualGraph_le_two_mul hres
    have hcut_le : G'.cutCap S ≤ 0 := by
      have hm := DirGraph.cutCap_mono hle2 S
      rw [DirGraph.cutCap_scale, hS0, mul_zero] at hm
      exact hm
    exact ⟨.cut S, hSst, lt_of_le_of_lt hcut_le hτ⟩
  -- Otherwise every `(s, t)`-cut in `G` has positive capacity, so `d = τ (1_s - 1_t)` is routable.
  push Not at hdisc
  have hpos_cuts : ∀ S : Finset V, IsSTCut s t S → 0 < G.toDirGraph.cutCap S := fun S hS ↦
    lt_of_le_of_ne (G.toDirGraph.cutCap_nonneg S) (Ne.symm (hdisc S hS))
  have hd_routable : IsRoutableDemand G (stDemand s t τ) :=
    isRoutableDemand_stDemand_of_pos_cuts G (le_of_lt hτ) hpos_cuts
  -- Construct `A = D_{G'} C_{G'}`, `B = [d, d_empty]`, `R' = R / 4`, `A_2`, `B_2`
  -- (`main.tex:340-347`).
  let A : Matrix V (V × V) ℝ := divergenceMatrix V * capDiag G'
  let d : V → ℝ := stDemand s t τ
  let ones : V × V → ℝ := fun _ ↦ 1
  let d_empty : V → ℝ := A *ᵥ ones - d
  let B : Matrix V (Fin 2) ℝ := Matrix.of fun v j ↦ if j = 0 then d v else d_empty v
  let R' : Matrix ι V ℝ := (1 / 4 : ℝ) • R
  let A_2 : Matrix (ι ⊕ ι) (V × V) ℝ := stackNeg (R' * A)
  let B_2 : Matrix (ι ⊕ ι) (Fin 2) ℝ := stackNeg (R' * B)
  -- Step 1: Verify `‖A_2‖_{∞→∞} ≤ 1` via Lemma 9 (`operator_norm_residual_le_four`).
  have hA2_norm : linftyOpNorm A_2 ≤ 1 := by
    have h4 : linftyOpNorm (R * A) ≤ 4 := operator_norm_residual_le_four hres hR
    have hR'A_eq : R' * A = (1 / 4 : ℝ) • (R * A) := Matrix.smul_mul (1 / 4 : ℝ) R A
    have hR'A_le : linftyOpNorm (R' * A) ≤ 1 := by
      rw [hR'A_eq]
      have hs := linftyOpNorm_smul_le (1 / 4 : ℝ) (R * A) (by norm_num) h4
      norm_num at hs
      exact hs
    exact linftyOpNorm_stackNeg_le zero_le_one hR'A_le
  -- Step 2: Invoke Theorem 8 (`sherman_cor_1_8`) with accuracy `ε' = ε / (4 * α)`.
  have hα_pos : 0 < α := by linarith [hR.one_le_alpha]
  let ε' : ℝ := ε / (4 * α)
  have hε'_nn : 0 ≤ ε' := div_nonneg (le_of_lt hε) (by positivity)
  rcases sherman_cor_1_8 A_2 B_2 hA2_norm hε'_nn with
    ⟨X, S_err, hX, hS_err, hAX_le⟩ | ⟨Y, hY_nn, hY_pos⟩
  · -- Case 1 (`main.tex:359-370`): Extract feasible flow `f` in `G'` with congestion-`ε` residual.
    rw [isRightStochastic_iff] at hX hS_err
    let fvec : V × V → ℝ := fun e ↦ X e 0
    have hfvec_0 : ∀ e, 0 ≤ fvec e := fun e ↦ hX.1 e 0
    have hfvec_1 : ∀ e, fvec e ≤ 1 := fun e ↦ by
      have hsum := hX.2 e
      rw [Fin.sum_univ_two] at hsum
      have h1 : 0 ≤ X e 1 := hX.1 e 1
      dsimp only [fvec]
      linarith
    let f : V → V → ℝ := fun u v ↦ G'.cap u v * fvec (u, v)
    let df : V → ℝ := A *ᵥ fvec
    have hf_feas : IsFeasibleFlow G' f := by
      rw [isFeasibleFlow_iff]
      refine ⟨fun u v ↦ mul_nonneg (G'.cap_nonneg u v) (hfvec_0 (u, v)), fun u v ↦ ?_⟩
      calc G'.cap u v * fvec (u, v) ≤ G'.cap u v * 1 :=
            mul_le_mul_of_nonneg_left (hfvec_1 (u, v)) (G'.cap_nonneg u v)
        _ = G'.cap u v := mul_one _
    have hf_routes : RoutesDemand f df := by
      rw [routesDemand_iff]
      intro v
      exact (divergenceMatrix_mul_capDiag_mulVec G' fvec v).symm
    have hdf_routable : IsRoutableDemand G df := by
      rw [isRoutableDemand_iff]
      have hle2 := (DirGraph.isSubgraph_iff).1 (residualGraph_le_two_mul hres)
      have hf_G : HasCongestion G.toDirGraph 2 f := by
        rw [hasCongestion_iff, isNonnegFlow_iff]
        have hf_f := (isFeasibleFlow_iff).1 hf_feas
        refine ⟨by norm_num, hf_f.1, fun u v ↦ ?_⟩
        have h1 : f u v ≤ G'.cap u v := hf_f.2 u v
        have h2 : G'.cap u v ≤ 2 * G.cap u v := by
          simpa [DirGraph.scale_cap, UndirGraph.toDirGraph_cap] using hle2 u v
        simpa [UndirGraph.toDirGraph_cap] using h1.trans h2
      exact ⟨2, f, hf_G, hf_routes⟩
    -- Bound `‖R (d - df)‖_∞ ≤ ε / α`.
    have hR_bound : vecLinftyNorm (R *ᵥ (d - df)) ≤ ε / α := by
      rw [vecLinftyNorm_le_iff (div_nonneg (le_of_lt hε) (le_of_lt hα_pos))]
      intro i
      have hcol0_AX : ∀ p : ι ⊕ ι, (A_2 * X) p 0 = (A_2 *ᵥ fvec) p := fun p ↦ by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, fvec]
      have hcol0_R'A : ((R' * A) *ᵥ fvec) i = (R' *ᵥ df) i := by
        rw [Matrix.mulVec_mulVec]
      have hcol0_B : (R' * B) i 0 = (R' *ᵥ d) i := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [B]
      have hS1_le : S_err (Sum.inl i) 0 ≤ 1 := by
        have hs := hS_err.2 (Sum.inl i)
        rw [Fin.sum_univ_two] at hs
        linarith [hS_err.1 (Sum.inl i) 1]
      have hS2_le : S_err (Sum.inr i) 0 ≤ 1 := by
        have hs := hS_err.2 (Sum.inr i)
        rw [Fin.sum_univ_two] at hs
        linarith [hS_err.1 (Sum.inr i) 1]
      have htop := hAX_le (Sum.inl i) 0
      have hbot := hAX_le (Sum.inr i) 0
      rw [hcol0_AX] at htop hbot
      have hA2_top : (A_2 *ᵥ fvec) (Sum.inl i) = (R' *ᵥ df) i := by
        rw [← hcol0_R'A]
        simp [A_2, Matrix.mulVec, dotProduct]
      have hA2_bot : (A_2 *ᵥ fvec) (Sum.inr i) = -(R' *ᵥ df) i := by
        rw [← hcol0_R'A]
        simp [A_2, Matrix.mulVec, dotProduct]
      have hB2_top : B_2 (Sum.inl i) 0 = (R' *ᵥ d) i := by
        simpa [B_2] using hcol0_B
      have hB2_bot : B_2 (Sum.inr i) 0 = -(R' *ᵥ d) i := by
        simpa [B_2] using congrArg Neg.neg hcol0_B
      rw [hA2_top, hB2_top] at htop
      rw [hA2_bot, hB2_bot] at hbot
      have hdiff_i : (R' *ᵥ (d - df)) i = (R' *ᵥ d) i - (R' *ᵥ df) i := by
        rw [Matrix.mulVec_sub]
        rfl
      have hscale_i : (R' *ᵥ (d - df)) i = (1 / 4 : ℝ) * (R *ᵥ (d - df)) i := by
        simp [R', Matrix.smul_mulVec]
      have hle_top : (R' *ᵥ df) i - (R' *ᵥ d) i ≤ ε' := by
        have hmul : ε' * S_err (Sum.inl i) 0 ≤ ε' := by nlinarith
        linarith
      have hle_bot : (R' *ᵥ d) i - (R' *ᵥ df) i ≤ ε' := by
        have hmul : ε' * S_err (Sum.inr i) 0 ≤ ε' := by nlinarith
        linarith
      rw [abs_le]
      have h4eq : 4 * ε' = ε / α := by
        dsimp only [ε']
        field_simp [ne_of_gt hα_pos]
      constructor <;> linarith
    rcases hR.upper_bound (d - df) (hd_routable.sub hdf_routable) with ⟨r, hr_cong, hr_routes⟩
    have hr_eps : HasCongestion G.toDirGraph ε r := by
      refine hr_cong.mono_congestion ?_
      calc α * vecLinftyNorm (R *ᵥ (d - df)) ≤ α * (ε / α) :=
            mul_le_mul_of_nonneg_left hR_bound (le_of_lt hα_pos)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hα_pos)
    exact ⟨.flow f df, hf_feas, hf_routes, r, hr_eps, hr_routes⟩
  · -- Case 2 (`main.tex:372-389`): Construct potential `φ = R'ᵀ (w₂ - w₁ + z₁ - z₂)` and apply
    -- Lemma 10 (`findThresholdCut_st_cut`).
    let u : ι → ℝ := fun i ↦
      (Y 1 (Sum.inl i) - Y 0 (Sum.inl i)) + (Y 0 (Sum.inr i) - Y 1 (Sum.inr i))
    let φ : V → ℝ := R'ᵀ *ᵥ u
    let fφ : V × V → ℝ := potentialFlow φ
    let Xφ : Matrix (V × V) (Fin 2) ℝ :=
      Matrix.of fun e j ↦ if j = 0 then fφ e else 1 - fφ e
    have hXφ : IsRightStochastic Xφ := by
      rw [isRightStochastic_iff]
      refine ⟨fun e j ↦ ?_, fun e ↦ ?_⟩
      · fin_cases j
        · simpa [Xφ] using (potentialFlow_mem_Icc φ e).1
        · have h1 := (potentialFlow_mem_Icc φ e).2
          simpa [Xφ] using sub_nonneg.2 h1
      · rw [Fin.sum_univ_two]
        simp [Xφ]
    have htr_pos : 0 < (Y * (A_2 * Xφ - B_2)).trace := hY_pos Xφ hXφ
    -- Verify `(Y * (A_2 * Xφ - B_2)).trace = φ ⬝ᵥ (d - A *ᵥ fφ)`.
    have htr_eq : (Y * (A_2 * Xφ - B_2)).trace = φ ⬝ᵥ (d - A *ᵥ fφ) := by
      have hA2_inl : ∀ (v : V × V → ℝ) (i : ι),
          (A_2 *ᵥ v) (Sum.inl i) = (R' *ᵥ (A *ᵥ v)) i := fun v i ↦ by
        have h : (A_2 *ᵥ v) (Sum.inl i) = ((R' * A) *ᵥ v) i := by
          simp [A_2, Matrix.mulVec, dotProduct]
        rw [h, Matrix.mulVec_mulVec]
      have hA2_inr : ∀ (v : V × V → ℝ) (i : ι),
          (A_2 *ᵥ v) (Sum.inr i) = -(R' *ᵥ (A *ᵥ v)) i := fun v i ↦ by
        have h : (A_2 *ᵥ v) (Sum.inr i) = -((R' * A) *ᵥ v) i := by
          simp [A_2, Matrix.mulVec, dotProduct]
        rw [h, Matrix.mulVec_mulVec]
      have hB0 : ∀ i, (R' * B) i 0 = (R' *ᵥ d) i := fun i ↦ by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [B]
      have hB1 : ∀ i, (R' * B) i 1 = (R' *ᵥ d_empty) i := fun i ↦ by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun v _ ↦ by simp [B]
      have hcol0 : ∀ p : ι ⊕ ι, (A_2 * Xφ - B_2) p 0 =
          match p with
          | Sum.inl i => (R' *ᵥ (A *ᵥ fφ - d)) i
          | Sum.inr i => -(R' *ᵥ (A *ᵥ fφ - d)) i := by
        intro p
        have hAX0 : (A_2 * Xφ) p 0 = (A_2 *ᵥ fφ) p := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Xφ]
        cases p with
        | inl i =>
          rw [Matrix.sub_apply, hAX0, hA2_inl]
          have h2 : B_2 (Sum.inl i) 0 = (R' *ᵥ d) i := by
            simpa [B_2] using hB0 i
          rw [h2]
          exact (congrFun (Matrix.mulVec_sub R' (A *ᵥ fφ) d) i).symm
        | inr i =>
          dsimp only
          rw [Matrix.sub_apply, hAX0, hA2_inr]
          have h2 : B_2 (Sum.inr i) 0 = -(R' *ᵥ d) i := by
            simpa [B_2] using congrArg Neg.neg (hB0 i)
          rw [h2, congrFun (Matrix.mulVec_sub R' (A *ᵥ fφ) d) i]
          change -(R' *ᵥ (A *ᵥ fφ)) i - -(R' *ᵥ d) i = -((R' *ᵥ (A *ᵥ fφ)) i - (R' *ᵥ d) i)
          ring
      have hcol1 : ∀ p : ι ⊕ ι, (A_2 * Xφ - B_2) p 1 = -(A_2 * Xφ - B_2) p 0 := by
        intro p
        have hcol1_val : (A *ᵥ (fun e ↦ Xφ e 1)) - d_empty = -(A *ᵥ fφ - d) := by
          have h1 : A *ᵥ (fun e ↦ Xφ e 1) = A *ᵥ ones - A *ᵥ fφ := by
            have : (fun e ↦ Xφ e 1) = ones - fφ := by
              funext e; simp [Xφ, ones]
            rw [this, Matrix.mulVec_sub]
          rw [h1]
          dsimp only [d_empty]
          ext v
          simp only [Pi.sub_apply, Pi.neg_apply]
          ring
        have hAX1 : (A_2 * Xφ) p 1 = (A_2 *ᵥ (fun e ↦ Xφ e 1)) p := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol0 p]
        cases p with
        | inl i =>
          rw [Matrix.sub_apply, hAX1, hA2_inl]
          have h2 : B_2 (Sum.inl i) 1 = (R' *ᵥ d_empty) i := by
            simpa [B_2] using hB1 i
          rw [h2]
          have hsub : (R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1))) i - (R' *ᵥ d_empty) i =
              (R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1) - d_empty)) i :=
            (congrFun (Matrix.mulVec_sub R' (A *ᵥ (fun e ↦ Xφ e 1)) d_empty) i).symm
          rw [hsub, hcol1_val, Matrix.mulVec_neg]
          rfl
        | inr i =>
          rw [Matrix.sub_apply, hAX1, hA2_inr]
          have h2 : B_2 (Sum.inr i) 1 = -(R' *ᵥ d_empty) i := by
            simpa [B_2] using congrArg Neg.neg (hB1 i)
          rw [h2]
          have hsub : -(R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1))) i - -(R' *ᵥ d_empty) i =
              -(R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1) - d_empty)) i := by
            rw [congrFun (Matrix.mulVec_sub R' (A *ᵥ (fun e ↦ Xφ e 1)) d_empty) i]
            change -(R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1))) i - -(R' *ᵥ d_empty) i =
              -((R' *ᵥ (A *ᵥ (fun e ↦ Xφ e 1))) i - (R' *ᵥ d_empty) i)
            ring
          rw [hsub, hcol1_val, Matrix.mulVec_neg]
          simp
      have htr_u : (Y * (A_2 * Xφ - B_2)).trace = u ⬝ᵥ (R' *ᵥ (d - A *ᵥ fφ)) := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Fintype.sum_sum_type,
          hcol1, hcol0]
        rw [dotProduct]
        have hstep :
            ∑ i : ι, (Y 0 (Sum.inl i) * (R' *ᵥ (A *ᵥ fφ - d)) i +
              Y 0 (Sum.inr i) * -(R' *ᵥ (A *ᵥ fφ - d)) i +
              (Y 1 (Sum.inl i) * -(R' *ᵥ (A *ᵥ fφ - d)) i +
                Y 1 (Sum.inr i) * - -(R' *ᵥ (A *ᵥ fφ - d)) i)) =
            ∑ i : ι, u i * (R' *ᵥ (d - A *ᵥ fφ)) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hneg : (R' *ᵥ (A *ᵥ fφ - d)) i = -(R' *ᵥ (d - A *ᵥ fφ)) i := by
            have : A *ᵥ fφ - d = -(d - A *ᵥ fφ) := by ext v; simp
            rw [this, Matrix.mulVec_neg]
            rfl
          rw [hneg]
          dsimp only [u]
          ring
        rw [← hstep]
        simp only [Finset.sum_add_distrib]
      rw [htr_u]
      dsimp only [φ]
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [htr_eq] at htr_pos
    have hcut := findThresholdCut_st_cut G' hτ htr_pos
    exact ⟨.cut (findThresholdCut G' φ (stDemand s t τ)), hcut.1, hcut.2⟩

/-- **Theorem 4 (`thm:s-t-cut-flow`, `main.tex:149-155, 337-390`)**: Unconditional residual-graph
approximate max-flow / min-cut theorem, instantiating `s_t_cut_flow_via_approximator` with the
unconditionally proved `exactCutMatrix` congestion approximator. -/
public theorem s_t_cut_flow (G : UndirGraph V) {G' : DirGraph V} (hres : IsResidualGraph G G')
    (s t : V) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ res : ResidualFlowCutResult V, ResidualFlowCutSpec G G' s t τ ε res :=
  s_t_cut_flow_via_approximator G hres s t hτ hε (isCongestionApproximator_exactCutMatrix G)

/-- Canonical solver witnessing Theorem 4 (`thm:s-t-cut-flow`) for use in Section 2's iterative
fair-cut algorithm. -/
public noncomputable def residualFlowCutSolver (G : UndirGraph V) (G' : DirGraph V)
    (hres : IsResidualGraph G G') (s t : V) (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ResidualFlowCutResult V :=
  (s_t_cut_flow G hres s t hτ hε).choose

/-- Correctness specification of `residualFlowCutSolver`. -/
public theorem residualFlowCutSolver_spec (G : UndirGraph V) (G' : DirGraph V)
    (hres : IsResidualGraph G G') (s t : V) (τ ε : ℝ) (hτ : 0 < τ) (hε : 0 < ε) :
    ResidualFlowCutSpec G G' s t τ ε (residualFlowCutSolver G G' hres s t τ ε hτ hε) :=
  (s_t_cut_flow G hres s t hτ hε).choose_spec

/-- Matrix sparsity bound for the Section 3 stacked system `A_2 = [R' A; -R' A]`
(`main.tex:342-348`): `nnz A_2 ≤ 4 * colSparsity R * G'.arcCount`. -/
public theorem s_t_cut_flow_nnz_bound {ι : Type*} [Fintype ι]
    (R : Matrix ι V ℝ) (G' : DirGraph V) :
    nnz (stackNeg (((1 / 4 : ℝ) • R) * (divergenceMatrix V * capDiag G'))) ≤
      4 * colSparsity R * G'.arcCount := by
  have h1 := nnz_stackNeg_le (((1 / 4 : ℝ) • R) * (divergenceMatrix V * capDiag G'))
  have h2 := nnz_mul_divergence_capDiag_le ((1 / 4 : ℝ) • R) G'
  have hcol := colSparsity_smul_le (1 / 4 : ℝ) R
  calc
    nnz (stackNeg (((1 / 4 : ℝ) • R) * (divergenceMatrix V * capDiag G')))
      ≤ 2 * nnz (((1 / 4 : ℝ) • R) * (divergenceMatrix V * capDiag G')) := h1
    _ ≤ 2 * (2 * colSparsity ((1 / 4 : ℝ) • R) * G'.arcCount) := Nat.mul_le_mul_left 2 h2
    _ ≤ 2 * (2 * colSparsity R * G'.arcCount) := by gcongr
    _ = 4 * colSparsity R * G'.arcCount := by ring

end ResidualFlowCut

end Papers.arxiv_2411_19098
