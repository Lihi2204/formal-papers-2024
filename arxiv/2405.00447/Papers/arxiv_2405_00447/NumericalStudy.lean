module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00447.Examples

/-!
# Eco-Driving Numerical Simulation Study and Regularization Discrepancy

This module formalizes, under standard Lean axioms, the Section IV simulation study of
`arXiv:2405.00447v1` built on `ecoDrivingOCP`:

1. **Infeasibility of literal `F_{1,1} = +1` sign (`ecoSignPlusOCP`)**: writing
   `y_{ℓ,k} + u_{v,k} = 0` together with `0 < u_v_low` and `0 < u_ℓ_low` makes
   `relaxedFeasibleSet = ∅`.
2. **Table 1 parameter instantiation (`ecoTable1OCP`)**: `K = 2500`, `m = 13400`, `δ_s = 5`,
   `A_d = 0.9981`, `B_d = 0.005`, `b_0 = 1`, verifying structural requirements, KKT exactness,
   and an explicit non-vacuity trajectory `ecoTable1SampleTraj ∈ nonconvexFeasibleSet`.
3. **Downhill non-uniqueness, Case 3 regularization, and literal line-391 counterexample**:
   on `ecoDownhillOCP`, Case 1 (`T_max = 3/2`) has unique exact minimizer
   `downhillTraj 1 2 1 (1/2)`, Case 2 (`T_max = 10^5`) has both an exact minimizer and a strictly
   slack minimizer `downhillTraj 1 1 1 1`, the literal line-391 output penalty `σ_y = 0.01` drives
   every relaxed minimizer strictly slack (`pCR = 1/100 < 3/100 ≤ pNC`), and lethargy input penalty
   `σ_u = 0.01` yields a unique exact global minimizer (`pCR = pNC = 3/200`).

## Main declarations

- `Papers.arxiv_2405_00447.ecoSignPlusOCP`, `Papers.arxiv_2405_00447.ecoSignPlusOCP_infeasible`.
- `Papers.arxiv_2405_00447.ecoTable1OCP`, `Papers.arxiv_2405_00447.ecoTable1OCP_reqs_and_exact`,
  `Papers.arxiv_2405_00447.ecoTable1SampleTraj`,
  `Papers.arxiv_2405_00447.ecoTable1SampleTraj_mem_nonconvexFeasibleSet`.
- `Papers.arxiv_2405_00447.ecoDownhillOCP`, `Papers.arxiv_2405_00447.downhillTraj`,
  `Papers.arxiv_2405_00447.ecoDownhill_case1_exact`,
  `Papers.arxiv_2405_00447.ecoDownhill_case2_nonunique`,
  `Papers.arxiv_2405_00447.ecoDownhill_literalLine391_slack`,
  `Papers.arxiv_2405_00447.ecoDownhill_case3_exact`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Section IV
(`\label{sec:numex}`, Table 1 `\label{tab:my_label}`, Cases 1–3).

## Formalization Notes

- In `arXiv:2405.00447v1`, line 396 writes `F = [[0, 0, 0], [0, 1, 0]]` (`y_{ℓ,k} + u_{v,k} = 0`)
  under `0 < u_{v,k}` and `0 < u_{ℓ,k}` (infeasible by `ecoSignPlusOCP_infeasible`).
- Line 391 writes Case 3 regularization as `+ σ y_{ℓ,k}` (`σ = 0.01`), which penalizes velocity
  outputs toward their lower bound and forces every relaxed minimizer strictly slack with a strict
  relaxation gap (`ecoDownhill_literalLine391_slack`), whereas penalizing lethargy `+ σ u_{ℓ,k}`
  eliminates the downhill slack minimizers (`ecoDownhill_case3_exact`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

section EcoProjections

private lemma stateIdx_eco_sum (φ : StateIdx ecoNx → ℝ) :
    (∑ q : StateIdx ecoNx, φ q) = φ ⟨0, 0⟩ + φ ⟨2, 0⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  have h1 : (∑ i : Fin (ecoNx 1), φ ⟨1, i⟩) = 0 := Fintype.sum_empty (fun i ↦ φ ⟨1, i⟩)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, add_zero]

private lemma inputIdx_eco_sum (φ : InputIdx ecoNu → ℝ) :
    (∑ q : InputIdx ecoNu, φ q) = φ ⟨0, 0⟩ + φ ⟨1, 0⟩ + φ ⟨2, 0⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

private lemma ecoDrivingOCP_dyn_kin {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp
      b_0 σ_u σ_y : ℝ} (w : Trajectory 3 2 K ecoNx ecoNu)
    (hdyn : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsDynamicsFeasible w) (k : Fin K) :
    w.x k.succ ⟨0, 0⟩ = A_d * w.x k.castSucc ⟨0, 0⟩ + B_d * w.u k ⟨0, 0⟩ + f_kin k := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  have h := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.2 k) ⟨0, 0⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
    ecoDrivingOCP_A, ecoDrivingOCP_B, ecoDrivingOCP_f, P] at h
  norm_num at h
  linarith

private lemma ecoDrivingOCP_dyn_leth {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp
      b_0 σ_u σ_y : ℝ} (w : Trajectory 3 2 K ecoNx ecoNu)
    (hdyn : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsDynamicsFeasible w) (k : Fin K) :
    w.x k.succ ⟨2, 0⟩ = w.x k.castSucc ⟨2, 0⟩ + δ_s * w.u k ⟨2, 0⟩ := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  have h := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.2 k) ⟨2, 0⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
    ecoDrivingOCP_A, ecoDrivingOCP_B, ecoDrivingOCP_f, P] at h
  norm_num at h
  linarith

private lemma ecoDrivingOCP_net_0 {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp
      b_0 σ_u σ_y : ℝ} (w : Trajectory 3 2 K ecoNx ecoNu)
    (hnet : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsNetworkFeasible w)
    (hslk : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsSlackFeasible w) (k : Fin K) :
    w.y k 1 = w.x k.castSucc ⟨0, 0⟩ := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  have hn := congr_fun ((P.isNetworkFeasible_iff w).1 hnet k) 0
  have hs := ((P.isSlackFeasible_iff w).1 hslk).2 k 0 rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
    Fin.sum_univ_three, ecoDrivingOCP_E, ecoDrivingOCP_F, ecoDrivingOCP_G, ecoDrivingOCP_v,
    hs, P] at hn
  norm_num at hn
  linarith

private lemma ecoDrivingOCP_net_1 {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp
      b_0 σ_u σ_y : ℝ} (w : Trajectory 3 2 K ecoNx ecoNu)
    (hnet : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsNetworkFeasible w)
    (hslk : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsSlackFeasible w) (k : Fin K) :
    w.y k 2 = w.u k ⟨1, 0⟩ := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  have hn := congr_fun ((P.isNetworkFeasible_iff w).1 hnet k) 1
  have hs := ((P.isSlackFeasible_iff w).1 hslk).2 k 1 rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
    Fin.sum_univ_three, ecoDrivingOCP_E, ecoDrivingOCP_F, ecoDrivingOCP_G, ecoDrivingOCP_v,
    hs, P] at hn
  norm_num at hn
  linarith

private lemma ecoDrivingOCP_objective_eq {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp
      b_0 σ_u σ_y : ℝ} (w : Trajectory 3 2 K ecoNx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).objective w =
      ∑ k : Fin K, (σ_u * w.u k ⟨2, 0⟩ + b_0 * w.y k 0 + σ_y * w.y k 2) := by
  rw [PowerNetworkOCP.objective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [dotProduct, inputIdx_eco_sum, Fin.sum_univ_three]
  ring

end EcoProjections

section SectionIVStudy

/-- Variant of `ecoDrivingOCP` with `F_{1,1} = +1` (`y_{ℓ,k} + u_{v,k} = 0` at network node 2). -/
noncomputable def ecoSignPlusOCP (K : ℕ) (m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ)
    (f_kin : Fin K → ℝ) (x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp
      u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ) :
    PowerNetworkOCP 3 2 K ecoNx ecoNu :=
  { ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y with
    F := fun j q ↦ if j = 1 ∧ q.1 = 1 then 1 else 0 }

/-- Infeasibility of `ecoSignPlusOCP`: under `0 < K`, `0 < u_v_low`, and `0 < u_ℓ_low`, the
literal sign `y_{ℓ,k} + u_{v,k} = 0` (`F_{1,1} = +1`) yields an empty relaxed feasible set. -/
theorem ecoSignPlusOCP_infeasible {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ} {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp
      u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ}
    (hK : 0 < K) (hv : 0 < u_v_low) (hℓ : 0 < u_ℓ_low) :
    (ecoSignPlusOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).relaxedFeasibleSet = ∅ := by
  let P := ecoSignPlusOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨_, hbox, hslk⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  let k : Fin K := ⟨0, hK⟩
  have huv_ge : u_v_low ≤ w.u k ⟨1, 0⟩ := (((P.isBoxFeasible_iff w).1 hbox).2 k ⟨1, 0⟩).1
  have huℓ_ge : u_ℓ_low ≤ w.u k ⟨2, 0⟩ := (((P.isBoxFeasible_iff w).1 hbox).2 k ⟨2, 0⟩).1
  have huv_pos : 0 < w.u k ⟨1, 0⟩ := hv.trans_le huv_ge
  have huℓ_pos : 0 < w.u k ⟨2, 0⟩ := hℓ.trans_le huℓ_ge
  have hc2 := hrel.2.2 k 2
  rw [P.evalConverter_apply] at hc2
  change hyperbolicConverter 0 (w.u k ⟨2, 0⟩) (w.y k 2) ≤ 0 at hc2
  rw [hyperbolicConverter_apply, add_zero] at hc2
  have hyℓ_pos : 0 < w.y k 2 := lt_of_lt_of_le (inv_pos.mpr huℓ_pos) (by linarith)
  have hs1 : w.s k 1 = 0 := ((P.isSlackFeasible_iff w).1 hslk).2 k 1 rfl
  have hn1 := congr_fun ((P.isNetworkFeasible_iff w).1 hrel.2.1 k) 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
    Fin.sum_univ_three, hs1, P, ecoSignPlusOCP] at hn1
  norm_num at hn1
  linarith

/-- Benchmark `ecoDrivingOCP` parameterization with `K = 2500`, `m = 13400`, `δ_s = 5`,
`A_d = 0.9981`, `B_d = 0.005`, and `b_0 = 1`. -/
noncomputable def ecoTable1OCP (E_0 T_max α₂ α₁ : ℝ) (f_kin : Fin 2500 → ℝ)
    (x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp σ_u σ_y : ℝ) :
    PowerNetworkOCP 3 2 2500 ecoNx ecoNu :=
  ecoDrivingOCP 2500 13400 5 (9981 / 10000) (5 / 1000) E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
    u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp 1 σ_u σ_y

/-- `ecoTable1OCP` satisfies `ReqConvex`, `ReqStrictDecOutput`, `ReqNoSelfLoop`, `ReqFullRowRank`,
`IsSOCRepresentableConverter`, and KKT exactness at any strict-box KKT point when `σ_y = 0` and
either `0 < σ_u` or `0 < λ_T`. -/
theorem ecoTable1OCP_reqs_and_exact {E_0 T_max α₂ α₁ : ℝ} {f_kin : Fin 2500 → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp σ_u σ_y : ℝ}
    (hα₂ : 0 ≤ α₂) (hv : 0 < u_v_low) (hℓ : 0 < u_ℓ_low) :
    let P := ecoTable1OCP E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp σ_u σ_y
    P.ReqConvex ∧ P.ReqStrictDecOutput ∧ P.ReqNoSelfLoop ∧ P.ReqFullRowRank ∧
      (∀ sub : Fin 3, P.IsSOCRepresentableConverter sub) ∧
      (σ_y = 0 → 0 ≤ σ_u → ∀ {w}, w ∈ P.relaxedFeasibleSet → ∀ {μEq lamIneq},
        P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq →
        (∀ k : Fin 2500, w.u k ⟨1, 0⟩ < u_v_upp) →
        (∀ k : Fin 2500, u_ℓ_low < w.u k ⟨2, 0⟩) →
        (0 < σ_u ∨ 0 < ecoDrivingTimeBudgetMult P lamIneq) →
        w ∈ P.nonconvexFeasibleSet ∧ IsMinOn P.objective P.nonconvexFeasibleSet w ∧
          P.pCR = P.pNC) := by
  refine ⟨ecoDrivingOCP_reqConvex (by norm_num) hα₂ hℓ, ecoDrivingOCP_reqStrictDecOutput hℓ,
    ecoDrivingOCP_reqNoSelfLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    ecoDrivingOCP_reqFullRowRank (by norm_num) hv hℓ,
    fun sub ↦ ecoDrivingOCP_isSOCRepresentable (by norm_num) hα₂ hℓ sub, ?_⟩
  rintro rfl hσ w hw μEq lamIneq hkkt huv_upp huℓ_low hact
  exact ecoDrivingOCP_exact_of_isKKTPoint (by norm_num) (by norm_num) one_pos hα₂ hv hℓ hσ
    hw hkkt huv_upp huℓ_low hact

/-- Non-vacuity `20 m/s` steady-cruise trajectory for `ecoTable1OCP` (`625 s ≤ 700 s` over
`2500` `5 m` stages). -/
noncomputable def ecoTable1SampleTraj : Trajectory 3 2 2500 ecoNx ecoNu where
  x k p := if p.1 = 0 then 2680000 else (k.val : ℝ) / 4
  u _ q := ![0, 20, 1 / 20] q.1
  y _ := ![0, 2680000, 20]
  s _ _ := 0

/-- `ecoTable1SampleTraj` belongs to `nonconvexFeasibleSet` of `ecoTable1OCP` with `T_max = 700`,
`E_0 = 2680000`, `α₂ = 0`, `α₁ = 1`, `f_kin = 5092`, `u_v ∈ [1, 40]`, and `u_ℓ ∈ [1/40, 1]`. -/
theorem ecoTable1SampleTraj_mem_nonconvexFeasibleSet (σ_u σ_y : ℝ) :
    ecoTable1SampleTraj ∈
      (ecoTable1OCP 2680000 700 0 1 (fun _ ↦ 5092) 0 5000000 (-50000) 50000 1 40 (1 / 40) 1
        σ_u σ_y).nonconvexFeasibleSet := by
  let P := ecoTable1OCP 2680000 700 0 1 (fun _ ↦ 5092) 0 5000000 (-50000) 50000 1 40 (1 / 40) 1
    σ_u σ_y
  rw [P.mem_nonconvexFeasibleSet_iff, P.isNonconvexFeasible_iff, P.isOmegaFeasible_iff,
    P.isDynamicsFeasible_iff, P.isBoxFeasible_iff, P.isSlackFeasible_iff, P.isNetworkFeasible_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩⟩, ?_, ?_⟩
  · ext ⟨m, i⟩; fin_cases m <;> fin_cases i <;> simp [P, ecoTable1OCP, ecoTable1SampleTraj]
  · intro k; ext ⟨m, i⟩; fin_cases m
    · fin_cases i; dsimp only [Fin.zero_eta]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
        ecoTable1OCP, ecoDrivingOCP_A, ecoDrivingOCP_B, ecoDrivingOCP_f, ecoTable1SampleTraj, P]
      norm_num
    · exact Fin.elim0 i
    · fin_cases i; dsimp only [Fin.zero_eta]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
        ecoTable1OCP, ecoDrivingOCP_A, ecoDrivingOCP_B, ecoDrivingOCP_f, ecoTable1SampleTraj, P]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      norm_num; ring
  · intro k ⟨m, i⟩; fin_cases m
    · fin_cases i; simp only [ecoTable1SampleTraj, ecoTable1OCP, ecoDrivingOCP_xLower,
        ecoDrivingOCP_xUpper, P]; norm_num
    · exact Fin.elim0 i
    · fin_cases i
      have hk : (k.val : ℝ) ≤ 2500 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      simp only [ecoTable1SampleTraj, ecoTable1OCP, ecoDrivingOCP_xLower, ecoDrivingOCP_xUpper, P]
      norm_num
      constructor
      · positivity
      · linarith
  · intro k ⟨m, i⟩; fin_cases m <;> fin_cases i <;>
      simp [ecoTable1SampleTraj, ecoTable1OCP, P] <;> norm_num
  · intro k; ext j; fin_cases j <;>
      (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
        Fin.sum_univ_three, P, ecoTable1OCP, ecoTable1SampleTraj, ecoDrivingOCP_E,
        ecoDrivingOCP_F, ecoDrivingOCP_G, ecoDrivingOCP_v]; norm_num)
  · intro k m; rw [P.evalConverter_apply]; fin_cases m
    · simp [P, ecoTable1OCP, ecoTable1SampleTraj]
    · simp [P, ecoTable1OCP, ecoTable1SampleTraj]; norm_num
    · simp [P, ecoTable1OCP, ecoTable1SampleTraj]

/-- Two-stage downhill eco-driving benchmark instance illustrating Case 1 (`T_max = 3/2`),
Case 2 (`T_max = 10^5`), velocity-output regularization (`σ_y = 1/100`), and Case 3 lethargy-input
regularization (`σ_u = 1/100`). -/
noncomputable def ecoDownhillOCP (T_max σ_u σ_y : ℝ) : PowerNetworkOCP 3 2 2 ecoNx ecoNu :=
  ecoDrivingOCP 2 2 1 1 1 1 T_max 0 1 ![3, 0] 0 100 0 10 (1 / 2) 10 (1 / 10) 10 1 σ_u σ_y

private lemma ecoDownhillOCP_objective_eq (T_max σ_u σ_y : ℝ) (w : Trajectory 3 2 2 ecoNx ecoNu) :
    (ecoDownhillOCP T_max σ_u σ_y).objective w =
      σ_u * w.u 0 ⟨2, 0⟩ + w.y 0 0 + σ_y * w.y 0 2 +
        (σ_u * w.u 1 ⟨2, 0⟩ + w.y 1 0 + σ_y * w.y 1 2) := by
  dsimp only [ecoDownhillOCP]
  rw [ecoDrivingOCP_objective_eq, Fin.sum_univ_two]
  ring

/-- Two-stage downhill benchmark trajectory parameterized by velocities `uv0, uv1` and lethargies
`uℓ0, uℓ1`. -/
noncomputable def downhillTraj (uv0 uv1 uℓ0 uℓ1 : ℝ) : Trajectory 3 2 2 ecoNx ecoNu where
  x k p := if p.1 = 0 then ![1, 4, 4] k else ![0, uℓ0, uℓ0 + uℓ1] k
  u k q := ![0, ![uv0, uv1] k, ![uℓ0, uℓ1] k] q.1
  y k := ![0, ![1, 4] k, ![uv0, uv1] k]
  s _ _ := 0

private lemma downhillTraj_omega_and_net (T_max σ_u σ_y uv0 uv1 uℓ0 uℓ1 : ℝ)
    (huv0 : 1 / 2 ≤ uv0) (huv0' : uv0 ≤ 10) (huv1 : 1 / 2 ≤ uv1) (huv1' : uv1 ≤ 10)
    (huℓ0 : 1 / 10 ≤ uℓ0) (huℓ0' : uℓ0 ≤ 10) (huℓ1 : 1 / 10 ≤ uℓ1) (huℓ1' : uℓ1 ≤ 10)
    (hT : uℓ0 + uℓ1 ≤ T_max) :
    (ecoDownhillOCP T_max σ_u σ_y).IsOmegaFeasible (downhillTraj uv0 uv1 uℓ0 uℓ1) ∧
      (ecoDownhillOCP T_max σ_u σ_y).IsNetworkFeasible (downhillTraj uv0 uv1 uℓ0 uℓ1) := by
  let P := ecoDownhillOCP T_max σ_u σ_y
  rw [P.isOmegaFeasible_iff, P.isDynamicsFeasible_iff, P.isBoxFeasible_iff, P.isSlackFeasible_iff,
    P.isNetworkFeasible_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩⟩, ?_⟩
  · ext ⟨m, i⟩; fin_cases m <;> fin_cases i <;> simp [P, ecoDownhillOCP, downhillTraj]
  · intro k; ext ⟨m, i⟩; fin_cases m
    · fin_cases i; fin_cases k <;>
        simp [P, ecoDownhillOCP, downhillTraj, Matrix.mulVec, dotProduct, stateIdx_eco_sum,
          inputIdx_eco_sum]
      norm_num
    · exact Fin.elim0 i
    · fin_cases i; fin_cases k <;>
        simp [P, ecoDownhillOCP, downhillTraj, Matrix.mulVec, dotProduct, stateIdx_eco_sum,
          inputIdx_eco_sum]
  · intro k ⟨m, i⟩; fin_cases m
    · fin_cases i; fin_cases k <;>
        simp [P, ecoDownhillOCP, downhillTraj] <;> norm_num
    · exact Fin.elim0 i
    · fin_cases i; fin_cases k <;>
        simp only [downhillTraj, ecoDownhillOCP, ecoDrivingOCP_xLower, ecoDrivingOCP_xUpper, P] <;>
        dsimp <;> constructor <;> linarith
  · intro k ⟨m, i⟩; fin_cases m <;> fin_cases i <;> fin_cases k <;>
      simp only [downhillTraj, ecoDownhillOCP, ecoDrivingOCP_uLower, ecoDrivingOCP_uUpper, P] <;>
      dsimp <;> constructor <;> linarith
  · intro k; ext j; fin_cases j <;> fin_cases k <;>
      (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, stateIdx_eco_sum, inputIdx_eco_sum,
        Fin.sum_univ_three, P, ecoDownhillOCP, downhillTraj, ecoDrivingOCP_E, ecoDrivingOCP_F,
        ecoDrivingOCP_G, ecoDrivingOCP_v]; norm_num)

private lemma downhillTraj_exact_mem {T_max σ_u σ_y : ℝ} (hT : 3 / 2 ≤ T_max) :
    downhillTraj 1 2 1 (1 / 2) ∈ (ecoDownhillOCP T_max σ_u σ_y).nonconvexFeasibleSet := by
  let P := ecoDownhillOCP T_max σ_u σ_y
  obtain ⟨hom, hnet⟩ := downhillTraj_omega_and_net T_max σ_u σ_y 1 2 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  rw [P.mem_nonconvexFeasibleSet_iff, P.isNonconvexFeasible_iff]
  refine ⟨hom, hnet, fun k m ↦ ?_⟩
  rw [P.evalConverter_apply]
  fin_cases k <;> fin_cases m <;> simp [P, ecoDownhillOCP, downhillTraj]
  norm_num

private structure DownhillBounds (w : Trajectory 3 2 2 ecoNx ecoNu) (T_max : ℝ) : Prop where
  hx00 : w.x 0 ⟨0, 0⟩ = 1
  hx02 : w.x 0 ⟨2, 0⟩ = 0
  hx10 : w.x 1 ⟨0, 0⟩ = 4 + w.u 0 ⟨0, 0⟩
  hx12 : w.x 1 ⟨2, 0⟩ = w.u 0 ⟨2, 0⟩
  hx20 : w.x 2 ⟨0, 0⟩ = 4 + w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩
  hx22 : w.x 2 ⟨2, 0⟩ = w.u 0 ⟨2, 0⟩ + w.u 1 ⟨2, 0⟩
  hy01 : w.y 0 1 = 1
  hy11 : w.y 1 1 = 4 + w.u 0 ⟨0, 0⟩
  hy02 : w.y 0 2 = w.u 0 ⟨1, 0⟩
  hy12 : w.y 1 2 = w.u 1 ⟨1, 0⟩
  huk0 : 0 ≤ w.u 0 ⟨0, 0⟩
  huk1 : 0 ≤ w.u 1 ⟨0, 0⟩
  huv0_lo : 1 / 2 ≤ w.u 0 ⟨1, 0⟩
  huv1_lo : 1 / 2 ≤ w.u 1 ⟨1, 0⟩
  huℓ0_lo : 1 / 10 ≤ w.u 0 ⟨2, 0⟩
  huℓ1_lo : 1 / 10 ≤ w.u 1 ⟨2, 0⟩
  hT : w.u 0 ⟨2, 0⟩ + w.u 1 ⟨2, 0⟩ ≤ T_max
  hc00 : w.u 0 ⟨0, 0⟩ ≤ w.y 0 0
  hc10 : w.u 1 ⟨0, 0⟩ ≤ w.y 1 0
  hc01 : (w.u 0 ⟨1, 0⟩) ^ 2 ≤ 1
  hc11 : (w.u 1 ⟨1, 0⟩) ^ 2 ≤ 4 + w.u 0 ⟨0, 0⟩
  hc02 : 1 ≤ w.u 0 ⟨2, 0⟩ * w.u 0 ⟨1, 0⟩
  hc12 : 1 ≤ w.u 1 ⟨2, 0⟩ * w.u 1 ⟨1, 0⟩
  hs00 : w.s 0 0 = 0
  hs01 : w.s 0 1 = 0
  hs10 : w.s 1 0 = 0
  hs11 : w.s 1 1 = 0

private lemma downhillBounds_of_mem {T_max σ_u σ_y : ℝ} {w : Trajectory 3 2 2 ecoNx ecoNu}
    (hw : w ∈ (ecoDownhillOCP T_max σ_u σ_y).relaxedFeasibleSet) :
    DownhillBounds w T_max := by
  let P := ecoDownhillOCP T_max σ_u σ_y
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨hdyn, hbox, hslk⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  have hnet := hrel.2.1
  have hconv := hrel.2.2
  have hx00 : w.x 0 ⟨0, 0⟩ = 1 := by
    have h := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.1) ⟨0, 0⟩
    simpa [P, ecoDownhillOCP] using h
  have hx02 : w.x 0 ⟨2, 0⟩ = 0 := by
    have h := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.1) ⟨2, 0⟩
    simpa [P, ecoDownhillOCP] using h
  have hx10 : w.x 1 ⟨0, 0⟩ = 4 + w.u 0 ⟨0, 0⟩ := by
    have h := ecoDrivingOCP_dyn_kin w hdyn 0
    change w.x 1 ⟨0, 0⟩ = 1 * w.x 0 ⟨0, 0⟩ + 1 * w.u 0 ⟨0, 0⟩ + (![3, 0] : Fin 2 → ℝ) 0 at h
    rw [hx00] at h; norm_num at h; linarith
  have hx20 : w.x 2 ⟨0, 0⟩ = 4 + w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩ := by
    have h := ecoDrivingOCP_dyn_kin w hdyn 1
    change w.x 2 ⟨0, 0⟩ = 1 * w.x 1 ⟨0, 0⟩ + 1 * w.u 1 ⟨0, 0⟩ + (![3, 0] : Fin 2 → ℝ) 1 at h
    rw [hx10] at h; norm_num at h; linarith
  have hx12 : w.x 1 ⟨2, 0⟩ = w.u 0 ⟨2, 0⟩ := by
    have h := ecoDrivingOCP_dyn_leth w hdyn 0
    change w.x 1 ⟨2, 0⟩ = w.x 0 ⟨2, 0⟩ + 1 * w.u 0 ⟨2, 0⟩ at h
    rw [hx02] at h; linarith
  have hx22 : w.x 2 ⟨2, 0⟩ = w.u 0 ⟨2, 0⟩ + w.u 1 ⟨2, 0⟩ := by
    have h := ecoDrivingOCP_dyn_leth w hdyn 1
    change w.x 2 ⟨2, 0⟩ = w.x 1 ⟨2, 0⟩ + 1 * w.u 1 ⟨2, 0⟩ at h
    rw [hx12] at h; linarith
  have hy01 : w.y 0 1 = 1 := (ecoDrivingOCP_net_0 w hnet hslk 0).trans hx00
  have hy11 : w.y 1 1 = 4 + w.u 0 ⟨0, 0⟩ := (ecoDrivingOCP_net_0 w hnet hslk 1).trans hx10
  have hy02 : w.y 0 2 = w.u 0 ⟨1, 0⟩ := ecoDrivingOCP_net_1 w hnet hslk 0
  have hy12 : w.y 1 2 = w.u 1 ⟨1, 0⟩ := ecoDrivingOCP_net_1 w hnet hslk 1
  have huB := ((P.isBoxFeasible_iff w).1 hbox).2
  have hxB := ((P.isBoxFeasible_iff w).1 hbox).1
  have huk0 : 0 ≤ w.u 0 ⟨0, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 0 ⟨0, 0⟩).1
  have huk1 : 0 ≤ w.u 1 ⟨0, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 1 ⟨0, 0⟩).1
  have huv0_lo : 1 / 2 ≤ w.u 0 ⟨1, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 0 ⟨1, 0⟩).1
  have huv1_lo : 1 / 2 ≤ w.u 1 ⟨1, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 1 ⟨1, 0⟩).1
  have huℓ0_lo : 1 / 10 ≤ w.u 0 ⟨2, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 0 ⟨2, 0⟩).1
  have huℓ1_lo : 1 / 10 ≤ w.u 1 ⟨2, 0⟩ := by simpa [P, ecoDownhillOCP] using (huB 1 ⟨2, 0⟩).1
  have hT : w.u 0 ⟨2, 0⟩ + w.u 1 ⟨2, 0⟩ ≤ T_max := by
    have h := (hxB 2 ⟨2, 0⟩).2
    simp only [ecoDownhillOCP, ecoDrivingOCP_xUpper, P] at h
    norm_num at h; linarith
  have hc00 : w.u 0 ⟨0, 0⟩ ≤ w.y 0 0 := by
    have h := hconv 0 0; simp [P, ecoDownhillOCP] at h; linarith
  have hc10 : w.u 1 ⟨0, 0⟩ ≤ w.y 1 0 := by
    have h := hconv 1 0; simp [P, ecoDownhillOCP] at h; linarith
  have hc01 : (w.u 0 ⟨1, 0⟩) ^ 2 ≤ 1 := by
    have h := hconv 0 1
    simp only [PowerNetworkOCP.evalConverter_apply, ecoDownhillOCP, ecoDrivingOCP_h,
      quadPolyConverter_apply, subsysInput_apply, hy01, P] at h
    linarith
  have hc11 : (w.u 1 ⟨1, 0⟩) ^ 2 ≤ 4 + w.u 0 ⟨0, 0⟩ := by
    have h := hconv 1 1
    simp only [PowerNetworkOCP.evalConverter_apply, ecoDownhillOCP, ecoDrivingOCP_h,
      quadPolyConverter_apply, subsysInput_apply, hy11, P] at h
    linarith
  have hc02 : 1 ≤ w.u 0 ⟨2, 0⟩ * w.u 0 ⟨1, 0⟩ := by
    have h := hconv 0 2
    rw [P.evalConverter_apply, hy02] at h
    change hyperbolicConverter 0 (w.u 0 ⟨2, 0⟩) (w.u 0 ⟨1, 0⟩) ≤ 0 at h
    rw [hyperbolicConverter_nonpos_iff_one_le_mul (by linarith), add_zero, mul_comm] at h
    exact h.1
  have hc12 : 1 ≤ w.u 1 ⟨2, 0⟩ * w.u 1 ⟨1, 0⟩ := by
    have h := hconv 1 2
    rw [P.evalConverter_apply, hy12] at h
    change hyperbolicConverter 0 (w.u 1 ⟨2, 0⟩) (w.u 1 ⟨1, 0⟩) ≤ 0 at h
    rw [hyperbolicConverter_nonpos_iff_one_le_mul (by linarith), add_zero, mul_comm] at h
    exact h.1
  have hs := ((P.isSlackFeasible_iff w).1 hslk).2
  exact ⟨hx00, hx02, hx10, hx12, hx20, hx22, hy01, hy11, hy02, hy12, huk0, huk1, huv0_lo, huv1_lo,
    huℓ0_lo, huℓ1_lo, hT, hc00, hc10, hc01, hc11, hc02, hc12, hs 0 0 rfl, hs 0 1 rfl, hs 1 0 rfl,
    hs 1 1 rfl⟩

private lemma eq_downhillTraj_of_bounds {w : Trajectory 3 2 2 ecoNx ecoNu}
    (hb : DownhillBounds w (10 ^ 5)) (hu0 : w.u 0 ⟨0, 0⟩ = 0) (hu1 : w.u 1 ⟨0, 0⟩ = 0)
    (hy0 : w.y 0 0 = 0) (hy1 : w.y 1 0 = 0) (huv0 : w.u 0 ⟨1, 0⟩ = 1) (huv1 : w.u 1 ⟨1, 0⟩ = 2)
    (huℓ0 : w.u 0 ⟨2, 0⟩ = 1) (huℓ1 : w.u 1 ⟨2, 0⟩ = 1 / 2) :
    w = downhillTraj 1 2 1 (1 / 2) := by
  ext k p
  · rcases p with ⟨m, i⟩
    fin_cases m
    · fin_cases i; fin_cases k <;>
        simp [downhillTraj, hb.hx00, hb.hx10, hb.hx20, hu0, hu1]
    · exact Fin.elim0 i
    · fin_cases i; fin_cases k <;>
        simp [downhillTraj, hb.hx02, hb.hx12, hb.hx22, huℓ0, huℓ1]
  · rcases p with ⟨m, i⟩
    fin_cases m <;> fin_cases i <;> fin_cases k <;>
      simp [downhillTraj, hu0, hu1, huv0, huv1, huℓ0, huℓ1]
  · fin_cases k <;> fin_cases p <;>
      simp [downhillTraj, hy0, hy1, hb.hy01, hb.hy11, hb.hy02, hb.hy12, hu0, huv0, huv1]
  · fin_cases k <;> fin_cases p <;>
      simp [downhillTraj, hb.hs00, hb.hs01, hb.hs10, hb.hs11]

/-- **Case 1 (`T_max = 3/2`, `σ_u = σ_y = 0`)**: `downhillTraj 1 2 1 (1/2)` is the unique global
minimizer of the relaxed problem, lies in `nonconvexFeasibleSet`, and achieves `pCR = pNC = 0`. -/
theorem ecoDownhill_case1_exact :
    let P := ecoDownhillOCP (3 / 2) 0 0
    downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 2 1 (1 / 2)) ∧
      (∀ w ∈ P.relaxedFeasibleSet, IsMinOn P.objective P.relaxedFeasibleSet w →
        w = downhillTraj 1 2 1 (1 / 2)) ∧
      P.pCR = (0 : EReal) ∧ P.pNC = (0 : EReal) := by
  let P := ecoDownhillOCP (3 / 2) 0 0
  have hex_nc : downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet :=
    downhillTraj_exact_mem le_rfl
  have hex_rel := P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hex_nc
  have hex_obj : P.objective (downhillTraj 1 2 1 (1 / 2)) = 0 := by
    rw [ecoDownhillOCP_objective_eq]; simp [downhillTraj]
  have hobj_ge : ∀ w ∈ P.relaxedFeasibleSet, 0 ≤ P.objective w := fun w hw ↦ by
    have hb := downhillBounds_of_mem hw
    rw [ecoDownhillOCP_objective_eq]
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hmin : IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 2 1 (1 / 2)) :=
    fun w hw ↦ by change P.objective _ ≤ P.objective w; rw [hex_obj]; exact hobj_ge w hw
  have hpCR : P.pCR = (0 : EReal) :=
    (P.pCR_eq_coe_of_isMinOn hex_rel hmin).trans (by rw [hex_obj]; rfl)
  have hpNC : P.pNC = (0 : EReal) :=
    (P.pNC_eq_coe_of_isMinOn hex_nc fun _ hw ↦
      hmin (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)).trans (by rw [hex_obj]; rfl)
  refine ⟨hex_nc, hmin, fun w hw hwmin ↦ ?_, hpCR, hpNC⟩
  have hb := downhillBounds_of_mem hw
  have hw0 : P.objective w = 0 := le_antisymm
    (by have h := hwmin hex_rel; change P.objective w ≤ P.objective _ at h; linarith [hex_obj])
    (hobj_ge w hw)
  rw [ecoDownhillOCP_objective_eq] at hw0
  have hu0 : w.u 0 ⟨0, 0⟩ = 0 := by linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hu1 : w.u 1 ⟨0, 0⟩ = 0 := by linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hy0 : w.y 0 0 = 0 := by linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hy1 : w.y 1 0 = 0 := by linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have huv0_le : w.u 0 ⟨1, 0⟩ ≤ 1 := by nlinarith [hb.huv0_lo, hb.hc01]
  have huv1_le : w.u 1 ⟨1, 0⟩ ≤ 2 := by nlinarith [hb.huv1_lo, hb.hc11, hu0]
  have huℓ0_ge : 1 ≤ w.u 0 ⟨2, 0⟩ := by nlinarith [hb.hc02, hb.huℓ0_lo, hb.huv0_lo, huv0_le]
  have huℓ1_ge : 1 / 2 ≤ w.u 1 ⟨2, 0⟩ := by nlinarith [hb.hc12, hb.huℓ1_lo, hb.huv1_lo, huv1_le]
  have huℓ0 : w.u 0 ⟨2, 0⟩ = 1 := by linarith [hb.hT, huℓ0_ge, huℓ1_ge]
  have huℓ1 : w.u 1 ⟨2, 0⟩ = 1 / 2 := by linarith [hb.hT, huℓ0_ge, huℓ1_ge]
  have huv0 : w.u 0 ⟨1, 0⟩ = 1 := by nlinarith [hb.hc02, huℓ0, huv0_le]
  have huv1 : w.u 1 ⟨1, 0⟩ = 2 := by nlinarith [hb.hc12, huℓ1, huv1_le]
  exact eq_downhillTraj_of_bounds ⟨hb.hx00, hb.hx02, hb.hx10, hb.hx12, hb.hx20, hb.hx22, hb.hy01,
    hb.hy11, hb.hy02, hb.hy12, hb.huk0, hb.huk1, hb.huv0_lo, hb.huv1_lo, hb.huℓ0_lo, hb.huℓ1_lo,
    by linarith [hb.hT], hb.hc00, hb.hc10, hb.hc01, hb.hc11, hb.hc02, hb.hc12, hb.hs00, hb.hs01,
    hb.hs10, hb.hs11⟩ hu0 hu1 hy0 hy1 huv0 huv1 huℓ0 huℓ1

/-- **Case 2 (`T_max = 10^5`, `σ_u = σ_y = 0`)**: multiple global minimizers exist — both the exact
trajectory `downhillTraj 1 2 1 (1/2)` and the strictly slack trajectory `downhillTraj 1 1 1 1`
achieve `objective = 0 = pCR = pNC`, while `evalConverter (downhillTraj 1 1 1 1) 1 1 < 0`. -/
theorem ecoDownhill_case2_nonunique :
    let P := ecoDownhillOCP (10 ^ 5) 0 0
    downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 2 1 (1 / 2)) ∧
      downhillTraj 1 1 1 1 ∈ P.relaxedFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 1 1 1) ∧
      P.evalConverter (downhillTraj 1 1 1 1) 1 1 < 0 ∧
      downhillTraj 1 1 1 1 ∉ P.nonconvexFeasibleSet := by
  let P := ecoDownhillOCP (10 ^ 5) 0 0
  have hex_nc : downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet :=
    downhillTraj_exact_mem (by norm_num)
  obtain ⟨hom_sl, hnet_sl⟩ := downhillTraj_omega_and_net (10 ^ 5) 0 0 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hsl_rel : downhillTraj 1 1 1 1 ∈ P.relaxedFeasibleSet :=
    (P.mem_relaxedFeasibleSet_iff).2 ((P.isRelaxedFeasible_iff _).2 ⟨hom_sl, hnet_sl, fun k m ↦ by
      rw [P.evalConverter_apply]; fin_cases k <;> fin_cases m <;>
        simp [P, ecoDownhillOCP, downhillTraj]⟩)
  have hobj_ge : ∀ w ∈ P.relaxedFeasibleSet, 0 ≤ P.objective w := fun w hw ↦ by
    have hb := downhillBounds_of_mem hw
    rw [ecoDownhillOCP_objective_eq]
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hmin_of_zero : ∀ w, P.objective w = 0 → IsMinOn P.objective P.relaxedFeasibleSet w :=
    fun w hw0 w' hw' ↦ by change P.objective w ≤ P.objective w'; rw [hw0]; exact hobj_ge w' hw'
  have hex0 : P.objective (downhillTraj 1 2 1 (1 / 2)) = 0 := by
    rw [ecoDownhillOCP_objective_eq]; simp [downhillTraj]
  have hsl0 : P.objective (downhillTraj 1 1 1 1) = 0 := by
    rw [ecoDownhillOCP_objective_eq]; simp [downhillTraj]
  have hlt : P.evalConverter (downhillTraj 1 1 1 1) 1 1 < 0 := by
    rw [P.evalConverter_apply]; simp [P, ecoDownhillOCP, downhillTraj]
  refine ⟨hex_nc, hmin_of_zero _ hex0, hsl_rel, hmin_of_zero _ hsl0, hlt, fun hnc ↦ ?_⟩
  linarith [((P.isNonconvexFeasible_iff _).1 ((P.mem_nonconvexFeasibleSet_iff).1 hnc)).2.2 1 1]

/-- **Velocity-output penalty regularization fails on `ecoDownhillOCP`**: taking `σ_u = 0` and
`σ_y = 1/100` (`min ∑ (y_{kin,k} + (1/100) y_{ℓ,k})`) yields `pCR = 1/100 < 3/100 ≤ pNC` and
forces **every** relaxed global minimizer `w` to have `u_{v,0} = u_{v,1} = 1/2`, strictly slack
converters (`evalConverter w 0 1 < 0 ∧ evalConverter w 1 1 < 0`), and
`w ∉ nonconvexFeasibleSet`. -/
theorem ecoDownhill_literalLine391_slack :
    let P := ecoDownhillOCP (10 ^ 5) 0 (1 / 100)
    downhillTraj (1 / 2) (1 / 2) 2 2 ∈ P.relaxedFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj (1 / 2) (1 / 2) 2 2) ∧
      (∀ w ∈ P.relaxedFeasibleSet, IsMinOn P.objective P.relaxedFeasibleSet w →
        P.evalConverter w 0 1 < 0 ∧ P.evalConverter w 1 1 < 0 ∧
          w ∉ P.nonconvexFeasibleSet) ∧
      P.pCR = ((1 / 100 : ℝ) : EReal) ∧ ((3 / 100 : ℝ) : EReal) ≤ P.pNC ∧ P.pCR < P.pNC := by
  let P := ecoDownhillOCP (10 ^ 5) 0 (1 / 100)
  obtain ⟨hom, hnet⟩ := downhillTraj_omega_and_net (10 ^ 5) 0 (1 / 100) (1 / 2) (1 / 2) 2 2
    le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hsl_rel : downhillTraj (1 / 2) (1 / 2) 2 2 ∈ P.relaxedFeasibleSet :=
    (P.mem_relaxedFeasibleSet_iff).2 ((P.isRelaxedFeasible_iff _).2 ⟨hom, hnet, fun k m ↦ by
      rw [P.evalConverter_apply]; fin_cases m
      · fin_cases k <;> simp [P, ecoDownhillOCP, downhillTraj]
      · fin_cases k <;> (simp [P, ecoDownhillOCP, downhillTraj]; norm_num)
      · fin_cases k <;> simp [P, ecoDownhillOCP, downhillTraj]⟩)
  have hsl_obj : P.objective (downhillTraj (1 / 2) (1 / 2) 2 2) = 1 / 100 := by
    rw [ecoDownhillOCP_objective_eq]; simp [downhillTraj]; norm_num
  have hobj_ge : ∀ w ∈ P.relaxedFeasibleSet, 1 / 100 ≤ P.objective w := fun w hw ↦ by
    have hb := downhillBounds_of_mem hw
    rw [ecoDownhillOCP_objective_eq, hb.hy02, hb.hy12]
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10, hb.huv0_lo, hb.huv1_lo]
  have hmin : IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj (1 / 2) (1 / 2) 2 2) :=
    fun w hw ↦ by change P.objective _ ≤ P.objective w; rw [hsl_obj]; exact hobj_ge w hw
  have hpCR : P.pCR = ((1 / 100 : ℝ) : EReal) :=
    (P.pCR_eq_coe_of_isMinOn hsl_rel hmin).trans (by rw [hsl_obj])
  have hpNC_ge : ((3 / 100 : ℝ) : EReal) ≤ P.pNC := by
    rw [P.pNC_def]
    refine le_iInf₂ fun w hw ↦ EReal.coe_le_coe_iff.2 ?_
    have hb := downhillBounds_of_mem (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)
    have hnc := ((P.isNonconvexFeasible_iff w).1 ((P.mem_nonconvexFeasibleSet_iff).1 hw)).2.2
    have h0 : (w.u 0 ⟨1, 0⟩) ^ 2 = 1 := by
      have h := hnc 0 1
      simp only [PowerNetworkOCP.evalConverter_apply, ecoDownhillOCP, ecoDrivingOCP_h,
        quadPolyConverter_apply, subsysInput_apply, hb.hy01, P] at h
      linarith
    have h1 : (w.u 1 ⟨1, 0⟩) ^ 2 = 4 + w.u 0 ⟨0, 0⟩ := by
      have h := hnc 1 1
      simp only [PowerNetworkOCP.evalConverter_apply, ecoDownhillOCP, ecoDrivingOCP_h,
        quadPolyConverter_apply, subsysInput_apply, hb.hy11, P] at h
      linarith
    have huv0_ge : 1 ≤ w.u 0 ⟨1, 0⟩ := by nlinarith [hb.huv0_lo, h0]
    have huv1_ge : 2 ≤ w.u 1 ⟨1, 0⟩ := by nlinarith [hb.huv1_lo, hb.huk0, h1]
    rw [ecoDownhillOCP_objective_eq, hb.hy02, hb.hy12]
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10]
  have hgap : P.pCR < P.pNC := by
    rw [hpCR]; exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by norm_num)) hpNC_ge
  refine ⟨hsl_rel, hmin, fun w hw hwmin ↦ ?_, hpCR, hpNC_ge, hgap⟩
  have hb := downhillBounds_of_mem hw
  have hw_obj : P.objective w = 1 / 100 := le_antisymm
    (by have h := hwmin hsl_rel; change P.objective w ≤ P.objective _ at h; linarith [hsl_obj])
    (hobj_ge w hw)
  rw [ecoDownhillOCP_objective_eq, hb.hy02, hb.hy12] at hw_obj
  have hu0 : w.u 0 ⟨0, 0⟩ = 0 := by
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10, hb.huv0_lo, hb.huv1_lo]
  have huv0 : w.u 0 ⟨1, 0⟩ = 1 / 2 := by
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10, hb.huv0_lo, hb.huv1_lo]
  have huv1 : w.u 1 ⟨1, 0⟩ = 1 / 2 := by
    linarith [hb.huk0, hb.huk1, hb.hc00, hb.hc10, hb.huv0_lo, hb.huv1_lo]
  have he0 : P.evalConverter w 0 1 < 0 := by
    rw [P.evalConverter_apply, hb.hy01]; simp [P, ecoDownhillOCP, huv0]; norm_num
  have he1 : P.evalConverter w 1 1 < 0 := by
    rw [P.evalConverter_apply, hb.hy11]; simp [P, ecoDownhillOCP, huv1, hu0]; norm_num
  refine ⟨he0, he1, fun hnc ↦ ?_⟩
  linarith [((P.isNonconvexFeasible_iff w).1 ((P.mem_nonconvexFeasibleSet_iff).1 hnc)).2.2 0 1]

private lemma downhill_case3_poly {t : ℝ} (ht0 : 0 ≤ t) (ht_hi : t ≤ 1 / 200) :
    200 * t ≤ 1 - (4 + t) * (1 / 2 - 100 * t) ^ 2 := by
  have hid : 1 - (4 + t) * (1 / 2 - 100 * t) ^ 2 - 200 * t =
      t * (799 / 4 - 39900 * t - 10000 * t ^ 2) := by ring
  have hquad : 0 ≤ 799 / 4 - 39900 * t - 10000 * t ^ 2 := by nlinarith
  linarith [mul_nonneg ht0 hquad]

/-- **Case 3 (lethargy input regularization, `T_max = 10^5`, `σ_u = 1/100`, `σ_y = 0`)**:
`downhillTraj 1 2 1 (1/2)` is the **unique** global minimizer of the relaxed problem, belongs to
`nonconvexFeasibleSet`, and gives `pCR = pNC = 3/200`. -/
theorem ecoDownhill_case3_exact :
    let P := ecoDownhillOCP (10 ^ 5) (1 / 100) 0
    downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet ∧
      IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 2 1 (1 / 2)) ∧
      (∀ w ∈ P.relaxedFeasibleSet, IsMinOn P.objective P.relaxedFeasibleSet w →
        w = downhillTraj 1 2 1 (1 / 2)) ∧
      P.pCR = ((3 / 200 : ℝ) : EReal) ∧ P.pNC = ((3 / 200 : ℝ) : EReal) := by
  let P := ecoDownhillOCP (10 ^ 5) (1 / 100) 0
  have hex_nc : downhillTraj 1 2 1 (1 / 2) ∈ P.nonconvexFeasibleSet :=
    downhillTraj_exact_mem (by norm_num)
  have hex_rel := P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hex_nc
  have hex_obj : P.objective (downhillTraj 1 2 1 (1 / 2)) = 3 / 200 := by
    rw [ecoDownhillOCP_objective_eq]; simp [downhillTraj]; norm_num
  have hobj_ge : ∀ w ∈ P.relaxedFeasibleSet,
      3 / 200 ≤ P.objective w ∧ (P.objective w = 3 / 200 → w = downhillTraj 1 2 1 (1 / 2)) := by
    intro w hw
    have hb := downhillBounds_of_mem hw
    have huv0_le : w.u 0 ⟨1, 0⟩ ≤ 1 := by nlinarith [hb.huv0_lo, hb.hc01]
    have huℓ0_ge : 1 ≤ w.u 0 ⟨2, 0⟩ := by nlinarith [hb.hc02, hb.huℓ0_lo, hb.huv0_lo, huv0_le]
    set t : ℝ := w.u 0 ⟨0, 0⟩
    have ht0 : 0 ≤ t := hb.huk0
    have hlow_expr : t + (1 / 100) * (1 + w.u 1 ⟨2, 0⟩) ≤ P.objective w := by
      rw [ecoDownhillOCP_objective_eq]
      linarith [hb.huk1, hb.hc00, hb.hc10, huℓ0_ge]
    have hprod_ge : 1 ≤ (4 + t) * (w.u 1 ⟨2, 0⟩) ^ 2 := by
      have h1 : 1 ≤ w.u 1 ⟨2, 0⟩ * w.u 1 ⟨1, 0⟩ := hb.hc12
      have hsq : 1 ≤ (w.u 1 ⟨2, 0⟩ * w.u 1 ⟨1, 0⟩) ^ 2 := by nlinarith
      have heq : (w.u 1 ⟨2, 0⟩ * w.u 1 ⟨1, 0⟩) ^ 2 =
          (w.u 1 ⟨1, 0⟩) ^ 2 * (w.u 1 ⟨2, 0⟩) ^ 2 := by ring
      rw [heq] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hb.hc11 (sq_nonneg _))
    have hle_case : P.objective w ≤ 3 / 200 →
        P.objective w = 3 / 200 ∧ w = downhillTraj 1 2 1 (1 / 2) := by
      intro hle
      have hsub_le : t + (1 / 100) * w.u 1 ⟨2, 0⟩ ≤ 1 / 200 := by linarith
      have huℓ1_le : w.u 1 ⟨2, 0⟩ ≤ 1 / 2 - 100 * t := by linarith
      have ht_hi : t ≤ 1 / 200 := by linarith [hb.huℓ1_lo]
      have hsq_le : (w.u 1 ⟨2, 0⟩) ^ 2 ≤ (1 / 2 - 100 * t) ^ 2 :=
        sq_le_sq' (by linarith [hb.huℓ1_lo]) huℓ1_le
      have h4_le : 1 ≤ (4 + t) * (1 / 2 - 100 * t) ^ 2 :=
        hprod_ge.trans (mul_le_mul_of_nonneg_left hsq_le (by linarith [ht0]))
      have ht_zero : t = 0 := by linarith [downhill_case3_poly ht0 ht_hi, ht0]
      have hw_obj : P.objective w = 3 / 200 := by
        have hℓ1_ge : 1 / 2 ≤ w.u 1 ⟨2, 0⟩ := by
          rw [ht_zero] at hprod_ge
          nlinarith [hb.huℓ1_lo]
        linarith
      have hu0 : w.u 0 ⟨0, 0⟩ = 0 := ht_zero
      have h12 : w.u 1 ⟨2, 0⟩ = 1 / 2 := by
        rw [ht_zero] at huℓ1_le hprod_ge
        nlinarith [hb.huℓ1_lo]
      have hw_obj' := hw_obj
      rw [ecoDownhillOCP_objective_eq] at hw_obj'
      have huℓ0 : w.u 0 ⟨2, 0⟩ = 1 := by linarith [hb.huk1, hb.hc00, hb.hc10, hu0, h12]
      have hu1 : w.u 1 ⟨0, 0⟩ = 0 := by linarith [hb.huk1, hb.hc00, hb.hc10, hu0, h12, huℓ0]
      have hy0 : w.y 0 0 = 0 := by linarith [hb.huk1, hb.hc00, hb.hc10, hu0, hu1, h12, huℓ0]
      have hy1 : w.y 1 0 = 0 := by linarith [hb.huk1, hb.hc00, hb.hc10, hu0, hu1, hy0, h12, huℓ0]
      have huv0 : w.u 0 ⟨1, 0⟩ = 1 := by nlinarith [hb.hc02, huℓ0, huv0_le]
      have huv1_le : w.u 1 ⟨1, 0⟩ ≤ 2 := by nlinarith [hb.huv1_lo, hb.hc11, hu0]
      have huv1 : w.u 1 ⟨1, 0⟩ = 2 := by nlinarith [hb.hc12, h12, huv1_le]
      exact ⟨hw_obj, eq_downhillTraj_of_bounds hb hu0 hu1 hy0 hy1 huv0 huv1 huℓ0 h12⟩
    by_cases hle : P.objective w ≤ 3 / 200
    · obtain ⟨heq, hw_eq⟩ := hle_case hle
      exact ⟨heq.ge, fun _ ↦ hw_eq⟩
    · have hgt : 3 / 200 < P.objective w := lt_of_not_ge hle
      exact ⟨hgt.le, fun heq ↦ absurd heq hgt.ne'⟩
  have hmin : IsMinOn P.objective P.relaxedFeasibleSet (downhillTraj 1 2 1 (1 / 2)) :=
    fun w hw ↦ by change P.objective _ ≤ P.objective w; rw [hex_obj]; exact (hobj_ge w hw).1
  have hpCR : P.pCR = ((3 / 200 : ℝ) : EReal) :=
    (P.pCR_eq_coe_of_isMinOn hex_rel hmin).trans (by rw [hex_obj])
  have hpNC : P.pNC = ((3 / 200 : ℝ) : EReal) :=
    (P.pNC_eq_coe_of_isMinOn hex_nc fun _ hw ↦
      hmin (P.nonconvexFeasibleSet_subset_relaxedFeasibleSet hw)).trans (by rw [hex_obj])
  exact ⟨hex_nc, hmin, fun w hw hwmin ↦
    (hobj_ge w hw).2 (le_antisymm
      (by have h := hwmin hex_rel; change P.objective w ≤ P.objective _ at h; linarith [hex_obj])
      (hobj_ge w hw).1),
    hpCR, hpNC⟩

end SectionIVStudy

end Papers.arxiv_2405_00447
