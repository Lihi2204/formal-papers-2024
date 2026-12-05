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

public import PaperLib.Optimization.Control.ZeroOrderHold
public import Papers.arxiv_2405_00447.ConstraintQualification
public import Papers.arxiv_2405_00447.ExactRelaxation
public import Papers.arxiv_2405_00447.SecondOrderCone

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Eco-Driving Optimal Control Example for Power-Network Convex Relaxations

This module formalizes, under standard Lean axioms, Example 1 of
`arXiv:2405.00447v1` together with shared KKT coordinate stationarity and rank helpers:

1. **Continuous-time eco-driving model and exact ZOH discretization**: longitudinal kinetic energy
   coordinate transformation `v (dv/ds) = (1/2) d(v^2)/ds`, exact zero-order hold discretization
   via `Dynamics.zohStateMat` and `Dynamics.zohInputMat` yielding `A_d = exp(-c_g δ_s / m_e)` and
   `B_d = (m_e / c_g)(1 - A_d)`, and trajectory agreement at all spatial grid nodes.
2. **Canonical `K`-stage `ecoDrivingOCP` formulation**: 3 converters (`kin`, `v`, `ℓ`), 2
   conservative nodes (`y_{v,k} - x_{kin,k} = 0` and `y_{ℓ,k} - u_{v,k} = 0`), verification of
   structural requirements `ReqConvex`, `ReqStrictDecOutput`, `ReqNoSelfLoop`, `ReqFullRowRank`,
   and `IsSOCRepresentableConverter`, plus KKT exactness under either positive lethargy penalty
   `0 < σ_u` or strictly active terminal time-budget multiplier `0 < λ_T`.

## Main declarations

- `Papers.arxiv_2405_00447.kineticEnergy`,
  `Papers.arxiv_2405_00447.hasDerivAt_kineticEnergy_comp`,
  `Papers.arxiv_2405_00447.ecoZOH_matrices_and_trajectory`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_reqConvex`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_reqStrictDecOutput`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_reqNoSelfLoop`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_reqFullRowRank`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_isSOCRepresentable`,
  `Papers.arxiv_2405_00447.ecoDrivingTimeBudgetMult`,
  `Papers.arxiv_2405_00447.ecoDrivingOCP_exact_of_isKKTPoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Example 1: `kineticEnergy`,
`hasDerivAt_kineticEnergy_comp`,
`ecoZOH_matrices_and_trajectory`, `ecoDrivingOCP`, `ecoDrivingOCP_reqConvex`,
`ecoDrivingOCP_reqStrictDecOutput`, `ecoDrivingOCP_reqNoSelfLoop`,
`ecoDrivingOCP_reqFullRowRank`, `ecoDrivingOCP_isSOCRepresentable`,
`ecoDrivingOCP_exact_of_isKKTPoint`.

## Formalization Notes

- In `arXiv:2405.00447v1`, Example 1 (line 142) and Section IV (line 396) write node 2 with
  `F = [[0, 0, 0], [0, 1, 0]]` (`y_{\ell,k} + u_{v,k} = 0`) alongside `\underline{u}_{v,k} > 0`
  and `\underline{u}_{\ell,k} > 0` (line 414), which is mutually infeasible (see
  `ecoSignPlusOCP_infeasible` in `NumericalStudy.lean`); for `u_{v,k} > 0` the physical coupling
  `y_{\ell,k} = v = u_{v,k}` corresponds to `y_{\ell,k} - u_{v,k} = 0` (`F_{1,1} = -1`).
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

/-! ### 0. Shared KKT Coordinate and Rank Helpers -/

section Helpers

private lemma rank_two_of_cols {C : Type*} [Fintype C] (M : Matrix (Fin 2) C ℝ)
    (c₀ c₁ : C) (h01 : M 0 c₁ = 0) (h00 : M 0 c₀ ≠ 0) (h11 : M 1 c₁ ≠ 0) :
    M.rank = 2 := by
  classical
  have hsurj : Function.Surjective M.mulVecLin := fun v ↦ by
    let α₁ : ℝ := (v 1 - (M 1 c₀ / M 0 c₀) * v 0) / M 1 c₁
    let α₀ : ℝ := v 0 / M 0 c₀
    refine ⟨fun c ↦ if c = c₀ then α₀ else if c = c₁ then α₁ else 0, funext fun j ↦ ?_⟩
    have hne : c₀ ≠ c₁ := fun h ↦ h00 (h ▸ h01)
    change (M *ᵥ fun c ↦ if c = c₀ then α₀ else if c = c₁ then α₁ else 0) j = v j
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ c : C, M j c * (if c = c₀ then α₀ else if c = c₁ then α₁ else 0)) =
        M j c₀ * α₀ + M j c₁ * α₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
        Finset.sum_eq_single c₁ (fun c hc hnc1 ↦ by
          have hnc0 : c ≠ c₀ := Finset.ne_of_mem_erase hc
          simp [hnc0, hnc1]) (fun h ↦ absurd (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩) h)]
      simp [hne.symm]
    rw [hsum]
    rcases j with ⟨_ | _ | j', hj'⟩
    · change M 0 c₀ * α₀ + M 0 c₁ * α₁ = v 0
      rw [h01, zero_mul, add_zero]; dsimp only [α₀]; exact mul_div_cancel₀ _ h00
    · change M 1 c₀ * α₀ + M 1 c₁ * α₁ = v 1
      dsimp only [α₀, α₁]
      field_simp [h00, h11]
      ring
    · omega
  rw [Matrix.rank, LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi,
    Fintype.card_fin]

private lemma kkt_u_stationarity {M J K : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (k : Fin K) (m : Fin M) (i : Fin (nu m))
    (hd : DifferentiableAt ℝ (P.hTuple m)
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)) :
    P.a ⟨m, i⟩ +
      (∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k, j'))) * P.B j' ⟨m, i⟩) +
      (P.Fᵀ *ᵥ P.kktNetMult μEq k) ⟨m, i⟩ +
      P.kktConvMult lamIneq k m *
        P.inputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) i -
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨m, i⟩))))) +
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨m, i⟩)))))) = 0 := by
  let idx : InputIdx nu := ⟨m, i⟩
  let dw : Trajectory M J K nx nu := ⟨0, Pi.single k (Pi.single idx 1), 0, 0⟩
  have hB_single : ∀ j' : StateIdx nx, (P.B *ᵥ Pi.single idx (1 : ℝ)) j' = P.B j' idx :=
    fun j' ↦ by simp
  have hF_single : ∀ j : Fin J, (P.F *ᵥ Pi.single idx (1 : ℝ)) j = P.F j idx :=
    fun j ↦ by simp
  have hstat := congr_arg (fun L ↦ L (Trajectory.equivEuclidean dw)) hkkt.stationarity
  simp only [sub_apply, zero_apply, sum_apply, smul_apply, smul_eq_mul,
    P.fderiv_toRelaxedNLP_obj_apply] at hstat
  repeat rw [Fintype.sum_sum_type] at hstat
  simp only [Fintype.sum_prod_type] at hstat
  simp only [P.fderiv_toRelaxedNLP_eqCon_init_apply, P.fderiv_toRelaxedNLP_eqCon_dyn_apply,
    P.fderiv_toRelaxedNLP_eqCon_net_apply, P.fderiv_toRelaxedNLP_eqCon_slack_apply,
    P.fderiv_toRelaxedNLP_ineqCon_xLower_apply, P.fderiv_toRelaxedNLP_ineqCon_xUpper_apply,
    P.fderiv_toRelaxedNLP_ineqCon_uLower_apply, P.fderiv_toRelaxedNLP_ineqCon_uUpper_apply,
    P.fderiv_toRelaxedNLP_ineqCon_slack_apply] at hstat
  have hobj : P.objective dw = P.a idx := by
    rw [P.objective_apply, Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [dw, dotProduct, Pi.single_apply]
  have hdyn : ∑ k' : Fin K, ∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k', j'))) *
      (dw.x k'.succ j' - (P.A *ᵥ dw.x k'.castSucc + P.B *ᵥ dw.u k') j') =
      -∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k, j'))) * P.B j' idx := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j' _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [dw, Pi.zero_apply, Matrix.mulVec_zero, zero_add, Pi.add_apply, Pi.single_eq_same,
      hB_single, zero_sub, mul_neg, Finset.sum_neg_distrib]
  have hnet : ∑ k' : Fin K, ∑ j : Fin J, μEq (Sum.inr (Sum.inr (Sum.inl (k', j)))) *
      (P.E *ᵥ dw.x k'.castSucc + P.F *ᵥ dw.u k' + P.G *ᵥ dw.y k' + dw.s k') j =
      -(P.Fᵀ *ᵥ P.kktNetMult μEq k) idx := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [dw, Pi.zero_apply, Matrix.mulVec_zero, zero_add, add_zero, Pi.add_apply,
      Pi.single_eq_same, hF_single]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      PowerNetworkOCP.kktNetMult_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hconv : ∑ k' : Fin K, ∑ m' : Fin M, lamIneq (Sum.inl (k', m')) *
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) =
      -(P.kktConvMult lamIneq k m *
        P.inputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) i) := by
    have hterm : ∀ k' : Fin K, ∀ m' : Fin M, lamIneq (Sum.inl (k', m')) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
          (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) =
        if (k', m') = (k, m) then -(P.kktConvMult lamIneq k m *
          P.inputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) i)
        else 0 := fun k' m' ↦ by
      by_cases hkm : (k', m') = (k, m)
      · rcases Prod.mk.inj hkm with ⟨rfl, rfl⟩
        rw [ite_eq_left rfl, P.fderiv_toRelaxedNLP_ineqCon_conv_apply k' m' w dw hd]
        have hx0 : subsysState (dw.x k'.castSucc) m' = 0 := by simp [dw]
        have hy0 : dw.y k' m' = 0 := by simp [dw]
        have hu1 : subsysInput (dw.u k') m' = Pi.single i (1 : ℝ) := by
          ext i'; by_cases hi : i' = i <;> simp [dw, idx, hi]
        rw [hx0, hy0, hu1, dotProduct_zero, zero_add, mul_zero, add_zero, dotProduct_single,
          mul_one, PowerNetworkOCP.kktConvMult_apply]; ring
      · rw [ite_eq_right hkm]
        have hzero_fn : ∀ t : ℝ, P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
            (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw) =
            P.toRelaxedNLP.ineqCon (Sum.inl (k', m')) (Trajectory.equivEuclidean w) := fun t ↦ by
          rw [← map_smul, ← map_add, P.toRelaxedNLP_ineqCon_conv, P.toRelaxedNLP_ineqCon_conv,
            LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, P.evalConverter_apply,
            P.evalConverter_apply]
          have hxu : dw.x k'.castSucc = 0 ∧ subsysInput (dw.u k') m' = 0 ∧ dw.y k' m' = 0 := by
            refine ⟨rfl, ?_, rfl⟩
            ext i'
            by_cases hk' : k' = k
            · subst hk'
              have hm' : m' ≠ m := fun h ↦ hkm (congrArg (Prod.mk k') h)
              have hne : (⟨m', i'⟩ : InputIdx nu) ≠ idx := fun h ↦ hm' (congrArg Sigma.fst h)
              simp [dw, hne]
            · simp [dw, hk']
          simp [hxu.1, hxu.2.1, hxu.2.2]
        by_cases hd' : DifferentiableAt ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
            (Trajectory.equivEuclidean w)
        · have hline : HasDerivAt (fun t : ℝ ↦
              Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw)
              (Trajectory.equivEuclidean dw) 0 := by
            simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
              (Trajectory.equivEuclidean dw)).const_add (Trajectory.equivEuclidean w)
          have hAt : HasFDerivAt (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
              (fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
                (Trajectory.equivEuclidean w))
              (Trajectory.equivEuclidean w + (0 : ℝ) • Trajectory.equivEuclidean dw) := by
            simpa using hd'.hasFDerivAt
          have hcomp0 : HasDerivAt (fun t : ℝ ↦ P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
              (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw)) 0 0 := by
            rw [funext hzero_fn]; exact hasDerivAt_const 0 _
          rw [(HasFDerivAt.comp_hasDerivAt 0 hAt hline).unique hcomp0, mul_zero]
        · rw [fderiv_zero_of_not_differentiableAt hd', zero_apply, mul_zero]
    simp only [Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m' _ ↦ hterm k' m',
      ← Fintype.sum_prod_type', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hx0 : ∑ i' : StateIdx nx, μEq (Sum.inl i') * dw.x 0 i' = 0 := by simp [dw]
  have hslackEq : ∑ k' : Fin K, ∑ j : {j : Fin J // P.isDissipative j = false},
      μEq (Sum.inr (Sum.inr (Sum.inr (k', j)))) * dw.s k' j.1 = 0 := by simp [dw]
  have hxL : ∑ k' : Fin (K + 1), ∑ i' : StateIdx nx,
      lamIneq (Sum.inr (Sum.inl (k', i'))) * dw.x k' i' = 0 := by simp [dw]
  have hxU : ∑ k' : Fin (K + 1), ∑ i' : StateIdx nx,
      lamIneq (Sum.inr (Sum.inr (Sum.inl (k', i')))) * (-dw.x k' i') = 0 := by simp [dw]
  have hslackI : ∑ k' : Fin K, ∑ j : {j : Fin J // P.isDissipative j = true},
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k', j)))))) * dw.s k' j.1 = 0 := by
    simp [dw]
  have huL : ∑ k' : Fin K, ∑ idx' : InputIdx nu,
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', idx'))))) * dw.u k' idx' =
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, idx))))) := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [dw, Pi.single_apply, idx]
  have huU : ∑ k' : Fin K, ∑ idx' : InputIdx nu,
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', idx')))))) * (-dw.u k' idx') =
      -lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, idx)))))) := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [dw, Pi.single_apply, idx]
  rw [hobj, hx0, hdyn, hnet, hslackEq, hconv, hxL, hxU, huL, huU, hslackI] at hstat
  linarith

private lemma kkt_x_succ_conv_zero {M J K : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    {lamIneq : P.RelaxedIneqIdx → ℝ} (k : Fin K) (m : Fin M) (i : Fin (nx m))
    (hconvZero : ∀ (k' : Fin K) (m' : Fin M) (t : ℝ),
      P.h m' (subsysState (w.x k'.castSucc + t • (Pi.single k.succ (Pi.single ⟨m, i⟩ 1) :
          Fin (K + 1) → StateIdx nx → ℝ) k'.castSucc) m')
        (subsysInput (w.u k') m') (w.y k' m') =
      P.evalConverter w k' m') :
    let dw : Trajectory M J K nx nu := ⟨Pi.single k.succ (Pi.single ⟨m, i⟩ 1), 0, 0, 0⟩
    ∑ k' : Fin K, ∑ m' : Fin M, lamIneq (Sum.inl (k', m')) *
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
        (Trajectory.equivEuclidean w) (Trajectory.equivEuclidean dw) = 0 := by
  intro dw
  refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
  have hconst : ∀ t : ℝ, P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
      (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw) =
      P.toRelaxedNLP.ineqCon (Sum.inl (k', m')) (Trajectory.equivEuclidean w) := fun t ↦ by
    rw [← map_smul, ← map_add, P.toRelaxedNLP_ineqCon_conv, P.toRelaxedNLP_ineqCon_conv,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, P.evalConverter_apply]
    congr 1
    simpa [dw] using hconvZero k' m' t
  by_cases hd' : DifferentiableAt ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
      (Trajectory.equivEuclidean w)
  · have hline : HasDerivAt (fun t : ℝ ↦
        Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw)
        (Trajectory.equivEuclidean dw) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Trajectory.equivEuclidean dw)).const_add (Trajectory.equivEuclidean w)
    have hAt : HasFDerivAt (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
        (fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k', m')))
          (Trajectory.equivEuclidean w))
        (Trajectory.equivEuclidean w + (0 : ℝ) • Trajectory.equivEuclidean dw) := by
      simpa using hd'.hasFDerivAt
    have hcomp0 : HasDerivAt (fun t : ℝ ↦ P.toRelaxedNLP.ineqCon (Sum.inl (k', m'))
        (Trajectory.equivEuclidean w + t • Trajectory.equivEuclidean dw)) 0 0 := by
      rw [funext hconst]; exact hasDerivAt_const 0 _
    rw [(HasFDerivAt.comp_hasDerivAt 0 hAt hline).unique hcomp0, mul_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd', zero_apply, mul_zero]

private lemma kkt_x_succ_stationarity_no_conv {M J K : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq)
    (k : Fin K) (m : Fin M) (i : Fin (nx m))
    (hconvZero : ∀ (k' : Fin K) (m' : Fin M) (t : ℝ),
      P.h m' (subsysState (w.x k'.castSucc + t • (Pi.single k.succ (Pi.single ⟨m, i⟩ 1) :
          Fin (K + 1) → StateIdx nx → ℝ) k'.castSucc) m')
        (subsysInput (w.u k') m') (w.y k' m') =
      P.evalConverter w k' m') :
    -μEq (Sum.inr (Sum.inl (k, ⟨m, i⟩))) +
      (if hk : k.val + 1 < K then
        (∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (⟨k.val + 1, hk⟩, j'))) * P.A j' ⟨m, i⟩) +
          (P.Eᵀ *ᵥ P.kktNetMult μEq ⟨k.val + 1, hk⟩) ⟨m, i⟩
      else 0) -
      lamIneq (Sum.inr (Sum.inl (k.succ, ⟨m, i⟩))) +
      lamIneq (Sum.inr (Sum.inr (Sum.inl (k.succ, ⟨m, i⟩)))) = 0 := by
  let idx : StateIdx nx := ⟨m, i⟩
  let dw : Trajectory M J K nx nu := ⟨Pi.single k.succ (Pi.single idx 1), 0, 0, 0⟩
  have hA_single : ∀ j' : StateIdx nx, (P.A *ᵥ Pi.single idx (1 : ℝ)) j' = P.A j' idx :=
    fun j' ↦ by simp
  have hE_single : ∀ j : Fin J, (P.E *ᵥ Pi.single idx (1 : ℝ)) j = P.E j idx :=
    fun j ↦ by simp
  have hstat := congr_arg (fun L ↦ L (Trajectory.equivEuclidean dw)) hkkt.stationarity
  simp only [sub_apply, zero_apply, sum_apply, smul_apply, smul_eq_mul,
    P.fderiv_toRelaxedNLP_obj_apply] at hstat
  repeat rw [Fintype.sum_sum_type] at hstat
  simp only [Fintype.sum_prod_type] at hstat
  simp only [P.fderiv_toRelaxedNLP_eqCon_init_apply, P.fderiv_toRelaxedNLP_eqCon_dyn_apply,
    P.fderiv_toRelaxedNLP_eqCon_net_apply, P.fderiv_toRelaxedNLP_eqCon_slack_apply,
    P.fderiv_toRelaxedNLP_ineqCon_xLower_apply, P.fderiv_toRelaxedNLP_ineqCon_xUpper_apply,
    P.fderiv_toRelaxedNLP_ineqCon_uLower_apply, P.fderiv_toRelaxedNLP_ineqCon_uUpper_apply,
    P.fderiv_toRelaxedNLP_ineqCon_slack_apply] at hstat
  have hobj : P.objective dw = 0 := by simp [dw]
  have hx0 : ∑ i' : StateIdx nx, μEq (Sum.inl i') * dw.x 0 i' = 0 := by
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hne : (0 : Fin (K + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp [dw, hne]
  have hslackEq : ∑ k' : Fin K, ∑ j : {j : Fin J // P.isDissipative j = false},
      μEq (Sum.inr (Sum.inr (Sum.inr (k', j)))) * dw.s k' j.1 = 0 := by simp [dw]
  have huL : ∑ k' : Fin K, ∑ idx' : InputIdx nu,
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', idx'))))) * dw.u k' idx' = 0 := by
    simp [dw]
  have huU : ∑ k' : Fin K, ∑ idx' : InputIdx nu,
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k', idx')))))) *
        (-dw.u k' idx') = 0 := by
    simp [dw]
  have hslackI : ∑ k' : Fin K, ∑ j : {j : Fin J // P.isDissipative j = true},
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k', j)))))) * dw.s k' j.1 = 0 := by
    simp [dw]
  have hxL : ∑ k' : Fin (K + 1), ∑ i' : StateIdx nx,
      lamIneq (Sum.inr (Sum.inl (k', i'))) * dw.x k' i' =
      lamIneq (Sum.inr (Sum.inl (k.succ, idx))) := by
    rw [Finset.sum_eq_single k.succ (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k.succ) hk)]
    simp [dw, Pi.single_apply, idx]
  have hxU : ∑ k' : Fin (K + 1), ∑ i' : StateIdx nx,
      lamIneq (Sum.inr (Sum.inr (Sum.inl (k', i')))) * (-dw.x k' i') =
      -lamIneq (Sum.inr (Sum.inr (Sum.inl (k.succ, idx)))) := by
    rw [Finset.sum_eq_single k.succ (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [dw, hk'])
      (fun hk ↦ absurd (Finset.mem_univ k.succ) hk)]
    simp [dw, Pi.single_apply, idx]
  have hconv := kkt_x_succ_conv_zero P (lamIneq := lamIneq) k m i hconvZero
  have hdyn_succ : ∑ k' : Fin K, ∑ j' : StateIdx nx,
      μEq (Sum.inr (Sum.inl (k', j'))) * dw.x k'.succ j' =
      μEq (Sum.inr (Sum.inl (k, idx))) := by
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun j' _ ↦ by
      have hne : k'.succ ≠ k.succ := fun h ↦ hk' (Fin.succ_inj.mp h)
      simp [dw, hne]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp [dw, Pi.single_apply, idx]
  have hdyn_split : ∑ k' : Fin K, ∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k', j'))) *
      (dw.x k'.succ j' - (P.A *ᵥ dw.x k'.castSucc + P.B *ᵥ dw.u k') j') =
      μEq (Sum.inr (Sum.inl (k, idx))) -
        (if hk : k.val + 1 < K then
          ∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (⟨k.val + 1, hk⟩, j'))) * P.A j' idx
        else 0) := by
    have hsplit : ∀ k' : Fin K, ∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k', j'))) *
        (dw.x k'.succ j' - (P.A *ᵥ dw.x k'.castSucc + P.B *ᵥ dw.u k') j') =
        (∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k', j'))) * dw.x k'.succ j') -
          ∑ j' : StateIdx nx, μEq (Sum.inr (Sum.inl (k', j'))) *
            (P.A *ᵥ dw.x k'.castSucc) j' := fun k' ↦ by
      simp only [dw, Pi.zero_apply, Matrix.mulVec_zero, add_zero, Pi.add_apply, mul_sub,
        Finset.sum_sub_distrib]
    simp_rw [hsplit, Finset.sum_sub_distrib, hdyn_succ]
    congr 1
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k.val + 1, hk⟩ : Fin K)]
      · have hce : (⟨k.val + 1, hk⟩ : Fin K).castSucc = k.succ := Fin.ext rfl
        simp only [dw, hce, Pi.single_eq_same, hA_single]
      · intro k' _ hk'
        have hne : k'.castSucc ≠ k.succ := fun h ↦ hk' (Fin.ext (by simpa using congrArg Fin.val h))
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        simp [dw, hne]
      · intro hk'; exact absurd (Finset.mem_univ _) hk'
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      have hne : k'.castSucc ≠ k.succ := fun h ↦ hk (by
        have := congrArg Fin.val h; dsimp at this; omega)
      simp [dw, hne]
  have hnet : ∑ k' : Fin K, ∑ j : Fin J, μEq (Sum.inr (Sum.inr (Sum.inl (k', j)))) *
      (P.E *ᵥ dw.x k'.castSucc + P.F *ᵥ dw.u k' + P.G *ᵥ dw.y k' + dw.s k') j =
      if hk : k.val + 1 < K then -(P.Eᵀ *ᵥ P.kktNetMult μEq ⟨k.val + 1, hk⟩) idx else 0 := by
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨k.val + 1, hk⟩ : Fin K)]
      · have hce : (⟨k.val + 1, hk⟩ : Fin K).castSucc = k.succ := Fin.ext rfl
        simp only [dw, hce, Pi.zero_apply, Matrix.mulVec_zero, add_zero, Pi.add_apply,
          Pi.single_eq_same, hE_single]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          PowerNetworkOCP.kktNetMult_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · intro k' _ hk'
        have hne : k'.castSucc ≠ k.succ := fun h ↦ hk' (Fin.ext (by simpa using congrArg Fin.val h))
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [dw, hne]
      · intro hk'; exact absurd (Finset.mem_univ _) hk'
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k'.castSucc ≠ k.succ := fun h ↦ hk (by
        have := congrArg Fin.val h; dsimp at this; omega)
      simp [dw, hne]
  rw [hobj, hx0, hdyn_split, hnet, hslackEq, hconv, hxL, hxU, huL, huU, hslackI] at hstat
  by_cases hk : k.val + 1 < K
  · simp only [hk, ↓reduceDIte] at hstat ⊢; linarith
  · simp only [hk, ↓reduceDIte] at hstat ⊢; linarith

end Helpers

/-! ### 1. Example 1 and Numerical Study -/

section EcoDrivingContinuous

/-- Kinetic energy $E_k(m_e, v) = \frac{1}{2} m_e v^2$. -/
noncomputable def kineticEnergy (m_e v : ℝ) : ℝ := (1 / 2 : ℝ) * m_e * v ^ 2

theorem kineticEnergy_def (m_e v : ℝ) : kineticEnergy m_e v = (1 / 2 : ℝ) * m_e * v ^ 2 := rfl

@[simp, grind =] theorem kineticEnergy_apply (m_e v : ℝ) :
    kineticEnergy m_e v = (1 / 2 : ℝ) * m_e * v ^ 2 := rfl

/-- Time-to-distance chain rule `dv/dt = v (dv/ds) = (1/2) d(v^2)/ds` and kinetic-energy
derivative `dE_k/ds = m_e v (dv/ds) = m_e dv/dt`, yielding the distance-domain longitudinal ODE
`dE_k/ds = F_p - R_r - (2 c_g / m_e) E_k` (or `- (c_eff / m_e) E_k` under absorbed factor `2`). -/
theorem hasDerivAt_kineticEnergy_comp {s v : ℝ → ℝ} {t v' m_e : ℝ}
    (hs : HasDerivAt s (v (s t)) t) (hv : HasDerivAt v v' (s t)) :
    HasDerivAt (fun τ ↦ v (s τ)) (v (s t) * v') t ∧
      HasDerivAt (fun σ ↦ kineticEnergy 1 (v σ)) (v (s t) * v') (s t) ∧
      HasDerivAt (fun σ ↦ kineticEnergy m_e (v σ)) (m_e * (v (s t) * v')) (s t) := by
  have hcomp : HasDerivAt (fun τ ↦ v (s τ)) (v' * v (s t)) t := hv.comp t hs
  have hsq : HasDerivAt (fun σ ↦ v σ ^ 2) (2 * v (s t) ^ (2 - 1) * v') (s t) := hv.pow 2
  refine ⟨by simpa [mul_comm] using hcomp, ?_, ?_⟩
  · have hk1 := hsq.const_mul (1 / 2 : ℝ)
    simpa [kineticEnergy_apply, mul_one] using hk1.congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one]; ring)
  · have hkm := hsq.const_mul ((1 / 2 : ℝ) * m_e)
    simpa [kineticEnergy_apply, mul_assoc] using hkm.congr_deriv (by
      simp only [Nat.add_one_sub_one, pow_one]; ring)

/-- Exact zero-order hold (ZOH) distance-domain discretization of the scalar kinetic energy ODE
`dE/ds = -(c_g / m_e) E + u` over `[0, S]` partitioned into `K` intervals of step `δ_s = S / K`:
the continuous ZOH state and input matrices equal `A_d = exp(-c_g δ_s / m_e)` and
`B_d = (m_e / c_g)(1 - A_d)`, and every continuous solution matches `Matrix.controlTrajectory` at
every grid node `s_k = k δ_s`. -/
theorem ecoZOH_matrices_and_trajectory {m_e c_g S : ℝ} {K : ℕ}
    (hm : m_e ≠ 0) (hc : c_g ≠ 0) (hS : 0 ≤ S) (u : ℕ → Fin 1 → ℝ) :
    let δ_s : ℝ := Dynamics.timeGridStep 0 S K
    let A : Matrix (Fin 1) (Fin 1) ℝ := (-(c_g / m_e)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := Dynamics.zohStateMat A δ_s
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := Dynamics.zohInputMat A B δ_s
    Ad = Matrix.diagonal (fun _ ↦ Real.exp (-(c_g * δ_s / m_e))) ∧
      Bd = Matrix.diagonal (fun _ ↦ (m_e / c_g) * (1 - Real.exp (-(c_g * δ_s / m_e)))) ∧
      ∀ E : ℝ → Fin 1 → ℝ, ContinuousOn E (Set.Icc 0 S) →
        (∀ s ∈ Set.Ioo 0 S \ (Dynamics.gridNodesFinset 0 S K : Set ℝ),
          HasDerivAt E (A *ᵥ E s + B *ᵥ Dynamics.piecewiseConstFun 0 S K u s) s) →
        ∀ k ≤ K, E (Dynamics.timeGridNode 0 S K k) =
          Matrix.controlTrajectory Ad Bd (E 0) u k := by
  intro δ_s A B Ad Bd
  have hAd : Ad = Matrix.diagonal (fun _ ↦ Real.exp (-(c_g * δ_s / m_e))) := by
    have hsm := Dynamics.zohStateMat_fin_one_neg_smul (c_g / m_e) δ_s
    have heq : (c_g / m_e) * δ_s = c_g * δ_s / m_e := by ring
    simpa [Ad, A, heq] using hsm
  have hBd : Bd = Matrix.diagonal (fun _ ↦ (m_e / c_g) * (1 - Real.exp (-(c_g * δ_s / m_e)))) := by
    have hcgm : c_g / m_e ≠ 0 := div_ne_zero hc hm
    have him := Dynamics.zohInputMat_fin_one_neg_smul hcgm δ_s
    have heq1 : (c_g / m_e) * δ_s = c_g * δ_s / m_e := by ring
    have heq2 : ∀ x : ℝ, x / (c_g / m_e) = (m_e / c_g) * x := fun x ↦ by
      field_simp [hm, hc]
    simpa [Bd, A, B, heq1, heq2] using him
  refine ⟨hAd, hBd, fun E hE hd k hk ↦ ?_⟩
  exact Dynamics.eq_zoh_trajectory_of_piecewiseConstFun hS hE hd k hk

end EcoDrivingContinuous

section EcoDrivingOCP

/-- Subsystem state dimensions `![1, 0, 1]` for the eco-driving network (`0 = kin`, `1 = v`,
`2 = ℓ`). -/
abbrev ecoNx : Fin 3 → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1

/-- Subsystem input dimensions `![1, 1, 1]` for the eco-driving network (`0 = kin`, `1 = v`,
`2 = ℓ`). -/
abbrev ecoNu : Fin 3 → ℕ := fun _ ↦ 1

/-- Canonical `K`-stage `PowerNetworkOCP` formulation of the eco-driving problem (`M = 3`
converters: `0 = kin`, `1 = v`, `2 = ℓ`; `J = 2` conservative nodes: `y_{v,k} - x_{kin,k} = 0` and
`y_{ℓ,k} - u_{v,k} = 0`), with quadratic/linear propulsion converter `quadPolyConverter α₂ α₁ 0`,
quadratic speed-energy converter `0.5 m u_{v,k}^2 - y_{v,k}`, and hyperbolic lethargy converter
`u_{ℓ,k}⁻¹ - y_{ℓ,k}`. -/
noncomputable def ecoDrivingOCP (K : ℕ) (m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ)
    (f_kin : Fin K → ℝ) (x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp
      u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ) :
    PowerNetworkOCP 3 2 K ecoNx ecoNu where
  a idx := ![0, 0, σ_u] idx.1
  b := ![b_0, 0, σ_y]
  h sub _ um ym := match sub with
    | 0 => quadPolyConverter α₂ α₁ 0 (um 0) ym
    | 1 => quadPolyConverter ((1 / 2) * m) 0 0 (um 0) ym
    | 2 => hyperbolicConverter 0 (um 0) ym
  A p q := if p.1 = 0 ∧ q.1 = 0 then A_d else if p.1 = 2 ∧ q.1 = 2 then 1 else 0
  B p q := if p.1 = 0 ∧ q.1 = 0 then B_d else if p.1 = 2 ∧ q.1 = 2 then δ_s else 0
  xInit p := if p.1 = 0 then E_0 else 0
  f k p := if p.1 = 0 then f_kin k else 0
  E j p := if j = 0 ∧ p.1 = 0 then -1 else 0
  F j q := if j = 1 ∧ q.1 = 1 then -1 else 0
  G := Matrix.of fun j m ↦ if j = 0 ∧ m = 1 then 1 else if j = 1 ∧ m = 2 then 1 else 0
  v _ _ := 0
  isDissipative := ![false, false]
  xLower _ p := if p.1 = 0 then x_kin_low else 0
  xUpper _ p := if p.1 = 0 then x_kin_upp else T_max
  uLower _ q := ![u_kin_low, u_v_low, u_ℓ_low] q.1
  uUpper _ q := ![u_kin_upp, u_v_upp, u_ℓ_upp] q.1

section EcoDrivingOCPSimp
variable (K : ℕ) (m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ) (f_kin : Fin K → ℝ)
  (x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ)

@[simp] theorem ecoDrivingOCP_a (idx : InputIdx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).a idx =
      ![0, 0, σ_u] idx.1 := rfl
@[simp] theorem ecoDrivingOCP_b :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).b = ![b_0, 0, σ_y] := rfl
@[simp] theorem ecoDrivingOCP_h (sub : Fin 3) (xm : Fin (ecoNx sub) → ℝ)
    (um : Fin (ecoNu sub) → ℝ) (ym : ℝ) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).h sub xm um ym =
      match sub with
      | 0 => quadPolyConverter α₂ α₁ 0 (um 0) ym
      | 1 => quadPolyConverter ((1 / 2) * m) 0 0 (um 0) ym
      | 2 => hyperbolicConverter 0 (um 0) ym := rfl
@[simp] theorem ecoDrivingOCP_A (p q : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).A p q =
      (if p.1 = 0 ∧ q.1 = 0 then A_d else if p.1 = 2 ∧ q.1 = 2 then 1 else 0) := rfl
@[simp] theorem ecoDrivingOCP_B (p : StateIdx ecoNx) (q : InputIdx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).B p q =
      (if p.1 = 0 ∧ q.1 = 0 then B_d else if p.1 = 2 ∧ q.1 = 2 then δ_s else 0) := rfl
@[simp] theorem ecoDrivingOCP_xInit (p : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).xInit p =
      if p.1 = 0 then E_0 else 0 := rfl
@[simp] theorem ecoDrivingOCP_f (k : Fin K) (p : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).f k p =
      if p.1 = 0 then f_kin k else 0 := rfl
@[simp] theorem ecoDrivingOCP_E (j : Fin 2) (p : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).E j p =
      if j = 0 ∧ p.1 = 0 then -1 else 0 := rfl
@[simp] theorem ecoDrivingOCP_F (j : Fin 2) (q : InputIdx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).F j q =
      if j = 1 ∧ q.1 = 1 then -1 else 0 := rfl
@[simp] theorem ecoDrivingOCP_G :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).G =
      Matrix.of fun j m ↦ if j = 0 ∧ m = 1 then 1 else if j = 1 ∧ m = 2 then 1 else 0 := rfl
@[simp] theorem ecoDrivingOCP_v (k : Fin K) (j : Fin 2) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).v k j = 0 := rfl
@[simp] theorem ecoDrivingOCP_isDissipative :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).isDissipative =
      ![false, false] := rfl
@[simp] theorem ecoDrivingOCP_xLower (k : Fin (K + 1)) (p : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).xLower k p =
      if p.1 = 0 then x_kin_low else 0 := rfl
@[simp] theorem ecoDrivingOCP_xUpper (k : Fin (K + 1)) (p : StateIdx ecoNx) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).xUpper k p =
      if p.1 = 0 then x_kin_upp else T_max := rfl
@[simp] theorem ecoDrivingOCP_uLower (k : Fin K) (q : InputIdx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).uLower k q =
      ![u_kin_low, u_v_low, u_ℓ_low] q.1 := rfl
@[simp] theorem ecoDrivingOCP_uUpper (k : Fin K) (q : InputIdx ecoNu) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).uUpper k q =
      ![u_kin_upp, u_v_upp, u_ℓ_upp] q.1 := rfl
end EcoDrivingOCPSimp

/-- `ecoDrivingOCP` satisfies `ReqConvex` whenever `0 ≤ m`, `0 ≤ α₂`, and `0 < u_ℓ_low`. -/
theorem ecoDrivingOCP_reqConvex {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ} {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ}
    (hm : 0 ≤ m) (hα₂ : 0 ≤ α₂) (hℓ : 0 < u_ℓ_low) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).ReqConvex := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  rw [PowerNetworkOCP.reqConvex_iff]; intro k sub
  fin_cases sub
  · exact P.convexOn_subsysCyl_of_quadPolyConverter k 0 0 hα₂ α₁ 0 (fun _ _ _ ↦ rfl)
  · exact P.convexOn_subsysCyl_of_quadPolyConverter k 1 0 (by positivity) 0 0 (fun _ _ _ ↦ rfl)
  · exact P.convexOn_subsysCyl_of_hyperbolicConverter k 2 0 0
      (by simp [P]; linarith) (fun _ _ _ ↦ rfl)

/-- `ecoDrivingOCP` satisfies `ReqStrictDecOutput` whenever `0 < u_ℓ_low`. -/
theorem ecoDrivingOCP_reqStrictDecOutput {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ}
    (hℓ : 0 < u_ℓ_low) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).ReqStrictDecOutput := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  rw [PowerNetworkOCP.reqStrictDecOutput_iff]; intro k sub xm um ym hbox
  rcases sub with ⟨_ | _ | _ | s', hs'⟩
  · refine ⟨?_, ?_⟩
    · have hfn : P.hTuple ⟨0, hs'⟩ =
          fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ quadPolyConverter α₂ α₁ 0 (z.2.1 0) z.2.2 := rfl
      rw [hfn]; exact differentiableAt_quadPolyConverter α₂ α₁ 0 (xm, um, ym)
    · have hfn : (fun y ↦ P.h ⟨0, hs'⟩ xm um y) =
          fun y ↦ quadPolyConverter α₂ α₁ 0 (um 0) y := rfl
      rw [hfn]; exact deriv_quadPolyConverter_output_neg α₂ α₁ 0 (um 0) ym
  · refine ⟨?_, ?_⟩
    · have hfn : P.hTuple ⟨0 + 1, hs'⟩ = fun z : (Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ ↦
          quadPolyConverter ((1 / 2) * m) 0 0 (z.2.1 0) z.2.2 := rfl
      rw [hfn]; exact differentiableAt_quadPolyConverter ((1 / 2) * m) 0 0 (xm, um, ym)
    · have hfn : (fun y ↦ P.h ⟨0 + 1, hs'⟩ xm um y) =
          fun y ↦ quadPolyConverter ((1 / 2) * m) 0 0 (um 0) y := rfl
      rw [hfn]; exact deriv_quadPolyConverter_output_neg ((1 / 2) * m) 0 0 (um 0) ym
  · have hlow : P.uLower k ⟨⟨0 + 1 + 1, hs'⟩, 0⟩ ≤ um 0 :=
      ((P.mem_subsysBox_iff k ⟨0 + 1 + 1, hs'⟩).mp hbox).2 0 |>.1
    have hlow' : u_ℓ_low ≤ um 0 := by simpa [P] using hlow
    have hne : um 0 + 0 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · have hfn : P.hTuple ⟨0 + 1 + 1, hs'⟩ =
          fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ hyperbolicConverter 0 (z.2.1 0) z.2.2 := rfl
      rw [hfn]; exact differentiableAt_hyperbolicConverter (z := (xm, um, ym)) 0 hne
    · have hfn : (fun y ↦ P.h ⟨0 + 1 + 1, hs'⟩ xm um y) =
          fun y ↦ hyperbolicConverter 0 (um 0) y := rfl
      rw [hfn]; exact deriv_hyperbolicConverter_output_neg 0 (um 0) ym
  · omega

/-- `ecoDrivingOCP` satisfies `ReqNoSelfLoop` unconditionally. -/
theorem ecoDrivingOCP_reqNoSelfLoop (K : ℕ) (m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ)
    (f_kin : Fin K → ℝ) (x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp
      u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).ReqNoSelfLoop := by
  rw [PowerNetworkOCP.reqNoSelfLoop_iff]; intro j sub hG
  fin_cases j <;> fin_cases sub <;> simp at hG ⊢

/-- `ecoDrivingOCP` satisfies `ReqFullRowRank` whenever `m ≠ 0`, `0 < u_v_low`, and
`0 < u_ℓ_low`. -/
theorem ecoDrivingOCP_reqFullRowRank {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ}
    (hm : m ≠ 0) (hv : 0 < u_v_low) (hℓ : 0 < u_ℓ_low) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).ReqFullRowRank := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  rw [PowerNetworkOCP.reqFullRowRank_iff]; intro w hw k
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  have huv_pos : 0 < w.u k ⟨1, 0⟩ := by
    have hl := (((P.isBoxFeasible_iff w).1 hbox).2 k ⟨1, 0⟩).1
    simp [P] at hl; linarith
  have huℓ_pos : 0 < w.u k ⟨2, 0⟩ := by
    have hl := (((P.isBoxFeasible_iff w).1 hbox).2 k ⟨2, 0⟩).1
    simp [P] at hl; linarith
  let M := P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)
  have h1 : -(P.outputPartial 1 (subsysState (w.x k.castSucc) 1) (subsysInput (w.u k) 1)
      (w.y k 1))⁻¹ * P.inputPartial 1 (subsysState (w.x k.castSucc) 1)
      (subsysInput (w.u k) 1) (w.y k 1) 0 = m * w.u k ⟨1, 0⟩ := by
    rw [P.outputPartial_apply, P.inputPartial_apply]
    have hout : (fun y : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
        (subsysInput (w.u k) 1) y) = fun y ↦ (1 / 2) * m * (w.u k ⟨1, 0⟩) ^ 2 - y := by
      ext y; simp [P]
    have hin : (fun t : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
        (Function.update (subsysInput (w.u k) 1) 0 t) (w.y k 1)) =
        fun t ↦ (1 / 2) * m * t ^ 2 - w.y k 1 := by
      ext t; simp [P]
    have hd1 : deriv (fun y : ℝ ↦ (1 / 2) * m * (w.u k ⟨1, 0⟩) ^ 2 - y) (w.y k 1) = -1 := by
      have hd := (hasDerivAt_const (w.y k 1) ((1 / 2) * m * (w.u k ⟨1, 0⟩) ^ 2)).fun_sub
        (hasDerivAt_id' (w.y k 1))
      rw [hd.deriv]; ring
    have hd2 : deriv (fun t : ℝ ↦ (1 / 2) * m * t ^ 2 - w.y k 1) (w.u k ⟨1, 0⟩) =
        m * w.u k ⟨1, 0⟩ := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w.u k ⟨1, 0⟩) (w.u k ⟨1, 0⟩) := by
        simpa [pow_one] using (hasDerivAt_id' (w.u k ⟨1, 0⟩)).fun_pow 2
      have hd := (hp.const_mul ((1 / 2 : ℝ) * m)).fun_sub
        (hasDerivAt_const (w.u k ⟨1, 0⟩) (w.y k 1))
      rw [hd.deriv]; ring
    rw [hout, hin, hd1, subsysInput_apply, hd2]; ring
  have h2 : -(P.outputPartial 2 (subsysState (w.x k.castSucc) 2) (subsysInput (w.u k) 2)
      (w.y k 2))⁻¹ * P.inputPartial 2 (subsysState (w.x k.castSucc) 2)
      (subsysInput (w.u k) 2) (w.y k 2) 0 = -((w.u k ⟨2, 0⟩) ^ 2)⁻¹ := by
    rw [P.outputPartial_apply, P.inputPartial_apply]
    have hout : (fun y : ℝ ↦ P.h 2 (subsysState (w.x k.castSucc) 2)
        (subsysInput (w.u k) 2) y) = fun y ↦ (w.u k ⟨2, 0⟩)⁻¹ - y := by
      ext y; simp [P]
    have hin : (fun t : ℝ ↦ P.h 2 (subsysState (w.x k.castSucc) 2)
        (Function.update (subsysInput (w.u k) 2) 0 t) (w.y k 2)) =
        fun t ↦ t⁻¹ - w.y k 2 := by
      ext t; simp [P]
    have hd1 : deriv (fun y : ℝ ↦ (w.u k ⟨2, 0⟩)⁻¹ - y) (w.y k 2) = -1 := by
      have hd := (hasDerivAt_const (w.y k 2) (w.u k ⟨2, 0⟩)⁻¹).fun_sub
        (hasDerivAt_id' (w.y k 2))
      rw [hd.deriv]; ring
    have hd2 : deriv (fun t : ℝ ↦ t⁻¹ - w.y k 2) (w.u k ⟨2, 0⟩) =
        -((w.u k ⟨2, 0⟩) ^ 2)⁻¹ := by
      have hd := ((hasDerivAt_id' (w.u k ⟨2, 0⟩)).fun_inv huℓ_pos.ne').fun_sub
        (hasDerivAt_const (w.u k ⟨2, 0⟩) (w.y k 2))
      rw [hd.deriv]; ring
    rw [hout, hin, hd1, subsysInput_apply, hd2]; ring
  have h01 : M 0 ⟨2, 0⟩ = 0 := by
    dsimp only [M]
    rw [Matrix.add_apply, P.mul_implicitInputJac_apply]
    simp [P]
  have h00 : M 0 ⟨1, 0⟩ ≠ 0 := by
    dsimp only [M]
    rw [Matrix.add_apply, P.mul_implicitInputJac_apply, h1]
    simp [P, mul_ne_zero hm huv_pos.ne']
  have h11 : M 1 ⟨2, 0⟩ ≠ 0 := by
    dsimp only [M]
    rw [Matrix.add_apply, P.mul_implicitInputJac_apply, h2]
    simp [P, huℓ_pos.ne']
  exact rank_two_of_cols M ⟨1, 0⟩ ⟨2, 0⟩ h01 h00 h11

/-- All three converters in `ecoDrivingOCP` are second-order cone representable
(`IsSOCRepresentableConverter`) whenever `0 ≤ m`, `0 ≤ α₂`, and `0 < u_ℓ_low`. -/
theorem ecoDrivingOCP_isSOCRepresentable {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y : ℝ}
    (hm : 0 ≤ m) (hα₂ : 0 ≤ α₂) (hℓ : 0 < u_ℓ_low) (sub : Fin 3) :
    (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp
      u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y).IsSOCRepresentableConverter sub := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u σ_y
  fin_cases sub
  · exact PowerNetworkOCP.IsSOCRepresentableConverter.of_quadPolyConverter P 0 0 hα₂ α₁ 0
      (fun _ _ _ ↦ rfl)
  · exact PowerNetworkOCP.IsSOCRepresentableConverter.of_quadPolyConverter P 1 0
      (by positivity) 0 0 (fun _ _ _ ↦ rfl)
  · exact PowerNetworkOCP.IsSOCRepresentableConverter.of_hyperbolicConverter P 2 0 0
      (fun _ ↦ by simp [P]; linarith) (fun _ _ _ ↦ rfl)

/-- Terminal time-budget inequality multiplier `λ_T` associated with `x_{ℓ,K} ≤ T_max` in
`ecoDrivingOCP`. -/
def ecoDrivingTimeBudgetMult {K : ℕ} (P : PowerNetworkOCP 3 2 K ecoNx ecoNu)
    (lamIneq : P.RelaxedIneqIdx → ℝ) : ℝ :=
  lamIneq (Sum.inr (Sum.inr (Sum.inl (Fin.last K, ⟨2, 0⟩))))

theorem ecoDrivingTimeBudgetMult_def {K : ℕ} (P : PowerNetworkOCP 3 2 K ecoNx ecoNu)
    (lamIneq : P.RelaxedIneqIdx → ℝ) :
    ecoDrivingTimeBudgetMult P lamIneq =
      lamIneq (Sum.inr (Sum.inr (Sum.inl (Fin.last K, ⟨2, 0⟩)))) := rfl

private lemma ecoDriving_hx_leth_pos {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u : ℝ}
    (hδ : 0 < δ_s) (hℓ : 0 < u_ℓ_low) {w : Trajectory 3 2 K ecoNx ecoNu}
    (hdyn : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).IsDynamicsFeasible w)
    (huℓ_low : ∀ k : Fin K, u_ℓ_low < w.u k ⟨2, 0⟩) :
    ∀ (r : ℕ) (hr : r ≤ K), 0 < r → 0 < w.x ⟨r, Nat.lt_succ_of_le hr⟩ ⟨2, 0⟩ := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
  intro r
  induction r with
  | zero => intro _ h0; omega
  | succ r ih =>
    intro hr _
    have hrK : r < K := hr
    let k : Fin K := ⟨r, hrK⟩
    have hstep := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.2 k) ⟨2, 0⟩
    have hstep' : w.x k.succ ⟨2, 0⟩ = w.x k.castSucc ⟨2, 0⟩ + δ_s * w.u k ⟨2, 0⟩ := by
      rw [hstep]
      simp [P, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_three]
    have hk_x : 0 ≤ w.x k.castSucc ⟨2, 0⟩ := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hx0 := congr_fun ((P.isDynamicsFeasible_iff w).1 hdyn |>.1) ⟨2, 0⟩
        simp [P] at hx0; change 0 ≤ w.x 0 ⟨2, 0⟩; linarith
      · exact (ih hrK.le hrpos).le
    have hu_lt : 0 < w.u k ⟨2, 0⟩ := hℓ.trans (huℓ_low k)
    have hsucc_eq : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (K + 1)) = k.succ := rfl
    rw [hsucc_eq, hstep']
    have hmul : 0 < δ_s * w.u k ⟨2, 0⟩ := mul_pos hδ hu_lt
    linarith

private lemma ecoDriving_dyn_mult_ge {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u : ℝ}
    (hδ : 0 < δ_s) (hℓ : 0 < u_ℓ_low) {w : Trajectory 3 2 K ecoNx ecoNu}
    (hw : w ∈ (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).relaxedFeasibleSet)
    {μEq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedEqIdx → ℝ}
    {lamIneq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedIneqIdx → ℝ}
    (hkkt : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).toRelaxedNLP.IsKKTPoint
      (Trajectory.equivEuclidean w) μEq lamIneq)
    (huℓ_low : ∀ k : Fin K, u_ℓ_low < w.u k ⟨2, 0⟩) (k : Fin K) :
    ecoDrivingTimeBudgetMult (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low
      x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0) lamIneq ≤
      μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨hdyn, _, _⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  have hlam_nn := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
  have hxℓ_pos := ecoDriving_hx_leth_pos hδ hℓ hdyn huℓ_low
  have hxℓ_lower_zero : ∀ k₀ : Fin K,
      lamIneq (Sum.inr (Sum.inl (k₀.succ, ⟨2, 0⟩))) = 0 := fun k₀ ↦ by
    have hcs := hkkt.compl_slackness (Sum.inr (Sum.inl (k₀.succ, ⟨2, 0⟩)))
    simp only [P.toRelaxedNLP_ineqCon_xLower, Trajectory.equivEuclidean_apply_x,
      ecoDrivingOCP_xLower, P] at hcs
    have hpos : 0 < w.x k₀.succ ⟨2, 0⟩ := hxℓ_pos (k₀.val + 1) k₀.isLt (Nat.succ_pos _)
    have hne : w.x k₀.succ ⟨2, 0⟩ - 0 ≠ 0 := by linarith
    exact (mul_eq_zero.1 hcs).resolve_right hne
  have hstep_rel : ∀ k₀ : Fin K,
      -μEq (Sum.inr (Sum.inl (k₀, ⟨2, 0⟩))) +
        (if hk : k₀.val + 1 < K then μEq (Sum.inr (Sum.inl (⟨k₀.val + 1, hk⟩, ⟨2, 0⟩))) else 0) +
        lamIneq (Sum.inr (Sum.inr (Sum.inl (k₀.succ, ⟨2, 0⟩)))) = 0 := fun k₀ ↦ by
    have hst := kkt_x_succ_stationarity_no_conv P hkkt k₀ 2 0 fun k' m' t ↦ by
      fin_cases m' <;> simp [P]
    rw [hxℓ_lower_zero k₀] at hst
    by_cases hk : k₀.val + 1 < K
    · simp only [hk, ↓reduceDIte] at hst ⊢
      have hAsum : (∑ j' : StateIdx ecoNx,
          μEq (Sum.inr (Sum.inl (⟨k₀.val + 1, hk⟩, j'))) * P.A j' ⟨2, 0⟩) =
          μEq (Sum.inr (Sum.inl (⟨k₀.val + 1, hk⟩, ⟨2, 0⟩))) := by
        rw [Fintype.sum_sigma, Fin.sum_univ_three]
        simp [P]
      have hEsum : (P.Eᵀ *ᵥ P.kktNetMult μEq ⟨k₀.val + 1, hk⟩) ⟨2, 0⟩ = 0 := by
        simp [P, Matrix.mulVec, dotProduct]
      rw [hAsum, hEsum, add_zero] at hst; linarith
    · simp only [hk, ↓reduceDIte] at hst ⊢; linarith
  suffices hdesc : ∀ n : ℕ, ∀ k₀ : Fin K, K - 1 - k₀.val = n →
      ecoDrivingTimeBudgetMult P lamIneq ≤ μEq (Sum.inr (Sum.inl (k₀, ⟨2, 0⟩))) from
    hdesc (K - 1 - k.val) k rfl
  intro n
  induction n with
  | zero =>
    intro k₀ hk₀
    have hknot : ¬ k₀.val + 1 < K := by omega
    have hst := hstep_rel k₀
    simp only [hknot, ↓reduceDIte, add_zero] at hst
    have hlast : k₀.succ = Fin.last K := Fin.ext (by dsimp; omega)
    rw [ecoDrivingTimeBudgetMult_def, ← hlast]; linarith
  | succ n ih =>
    intro k₀ hk₀
    have hk_lt : k₀.val + 1 < K := by omega
    have hst := hstep_rel k₀
    simp only [hk_lt, ↓reduceDIte] at hst
    have ih' := ih ⟨k₀.val + 1, hk_lt⟩ (by dsimp; omega)
    have hlam_ge : 0 ≤ lamIneq (Sum.inr (Sum.inr (Sum.inl (k₀.succ, ⟨2, 0⟩)))) :=
      hlam_nn _
    linarith

private lemma ecoDriving_lam1_pos {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u : ℝ}
    (hδ : 0 < δ_s) (hℓ : 0 < u_ℓ_low) (hσ : 0 ≤ σ_u)
    (hdec : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).ReqStrictDecOutput)
    {w : Trajectory 3 2 K ecoNx ecoNu}
    (hw : w ∈ (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).relaxedFeasibleSet)
    {μEq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedEqIdx → ℝ}
    {lamIneq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedIneqIdx → ℝ}
    (hkkt : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).toRelaxedNLP.IsKKTPoint
      (Trajectory.equivEuclidean w) μEq lamIneq)
    (huℓ_low : ∀ k : Fin K, u_ℓ_low < w.u k ⟨2, 0⟩)
    (hact : 0 < σ_u ∨ 0 < ecoDrivingTimeBudgetMult (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁
      f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0)
      lamIneq)
    (k : Fin K) :
    let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
    0 < P.kktNetMult μEq k 1 := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨_, hbox, _⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  have hd2 : DifferentiableAt ℝ (P.hTuple 2)
      (subsysState (w.x k.castSucc) 2, subsysInput (w.u k) 2, w.y k 2) :=
    ((P.reqStrictDecOutput_iff.1 hdec) k 2 _ _ (w.y k 2)
      (P.mem_subsysBox_of_isBoxFeasible hbox k 2)).1
  have hlam_nn := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
  have hdyn_mult_ge := ecoDriving_dyn_mult_ge hδ hℓ hw hkkt huℓ_low
  have huℓ_lower_zero : lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩))))) = 0 := by
    have hcs := hkkt.compl_slackness (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩)))))
    simp only [P.toRelaxedNLP_ineqCon_uLower, Trajectory.equivEuclidean_apply_u,
      ecoDrivingOCP_uLower, P] at hcs
    have hne : w.u k ⟨2, 0⟩ - u_ℓ_low ≠ 0 := by linarith [huℓ_low k]
    exact (mul_eq_zero.1 hcs).resolve_right hne
  have hst_y2 := P.kkt_y_stationarity hdec hw hkkt k 2
  have hμ2_eq_lam1 : P.kktConvMult lamIneq k 2 = P.kktNetMult μEq k 1 := by
    have hout : P.outputPartial 2 (subsysState (w.x k.castSucc) 2)
        (subsysInput (w.u k) 2) (w.y k 2) = -1 := by
      rw [P.outputPartial_apply]
      have heq : (fun y : ℝ ↦ P.h 2 (subsysState (w.x k.castSucc) 2)
          (subsysInput (w.u k) 2) y) = fun y ↦ (w.u k ⟨2, 0⟩)⁻¹ - y := by ext y; simp [P]
      rw [heq]; exact ((hasDerivAt_const (w.y k 2) _).fun_sub (hasDerivAt_id _)).deriv.trans
        (by ring)
    have hG2 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 2 = P.kktNetMult μEq k 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hb2 : P.b 2 = 0 := by simp [P]
    rw [hb2, hG2, hout] at hst_y2; linarith
  have huℓ_pos : 0 < w.u k ⟨2, 0⟩ := hℓ.trans (huℓ_low k)
  have hst_u2 := kkt_u_stationarity P hkkt k 2 0 hd2
  have hB2 : (∑ j' : StateIdx ecoNx, μEq (Sum.inr (Sum.inl (k, j'))) * P.B j' ⟨2, 0⟩) =
      δ_s * μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) := by
    rw [Fintype.sum_sigma, Fin.sum_univ_three]
    simp [P, mul_comm]
  have hF2 : (P.Fᵀ *ᵥ P.kktNetMult μEq k) ⟨2, 0⟩ = 0 := by
    simp [P, Matrix.mulVec, dotProduct]
  have hin2 : P.inputPartial 2 (subsysState (w.x k.castSucc) 2) (subsysInput (w.u k) 2)
      (w.y k 2) 0 = -((w.u k ⟨2, 0⟩) ^ 2)⁻¹ := by
    rw [P.inputPartial_apply]
    have heq : (fun t : ℝ ↦ P.h 2 (subsysState (w.x k.castSucc) 2)
        (Function.update (subsysInput (w.u k) 2) 0 t) (w.y k 2)) =
        fun t ↦ t⁻¹ - w.y k 2 := by ext t; simp [P]
    rw [heq, subsysInput_apply]
    exact (((hasDerivAt_id' (w.u k ⟨2, 0⟩)).inv huℓ_pos.ne').fun_sub
      (hasDerivAt_const (w.u k ⟨2, 0⟩) (w.y k 2))).deriv.trans (by ring)
  have ha2 : P.a ⟨2, 0⟩ = σ_u := by simp [P]
  rw [ha2, hB2, hF2, hin2, huℓ_lower_zero] at hst_u2
  have hlam_T_nn : 0 ≤ ecoDrivingTimeBudgetMult P lamIneq := hlam_nn _
  have hdyn_nn : 0 ≤ μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) := hlam_T_nn.trans (hdyn_mult_ge k)
  have hU2_nn : 0 ≤ lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩)))))) :=
    hlam_nn _
  have hμ2_div_pos : 0 < P.kktConvMult lamIneq k 2 * ((w.u k ⟨2, 0⟩) ^ 2)⁻¹ := by
    have heq : P.kktConvMult lamIneq k 2 * ((w.u k ⟨2, 0⟩) ^ 2)⁻¹ =
        σ_u + δ_s * μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) +
          lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩)))))) := by linarith
    rw [heq]
    rcases hact with hσ_pos | hT
    · have : 0 ≤ δ_s * μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) := mul_nonneg hδ.le hdyn_nn
      linarith
    · have : 0 < δ_s * μEq (Sum.inr (Sum.inl (k, ⟨2, 0⟩))) :=
        mul_pos hδ (hT.trans_le (hdyn_mult_ge k))
      linarith
  have hlam1_pos : 0 < P.kktNetMult μEq k 1 := by
    rw [← hμ2_eq_lam1]
    exact pos_of_mul_pos_left hμ2_div_pos (inv_nonneg.mpr (sq_nonneg _))
  exact hlam1_pos

private lemma ecoDriving_pos_node_mult {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u : ℝ}
    (hm : 0 < m) (hδ : 0 < δ_s) (hb₀ : 0 < b_0) (hv : 0 < u_v_low) (hℓ : 0 < u_ℓ_low)
    (hσ : 0 ≤ σ_u)
    (hdec : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).ReqStrictDecOutput)
    {w : Trajectory 3 2 K ecoNx ecoNu}
    (hw : w ∈ (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).relaxedFeasibleSet)
    {μEq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedEqIdx → ℝ}
    {lamIneq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedIneqIdx → ℝ}
    (hkkt : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).toRelaxedNLP.IsKKTPoint
      (Trajectory.equivEuclidean w) μEq lamIneq)
    (huv_upp : ∀ k : Fin K, w.u k ⟨1, 0⟩ < u_v_upp)
    (huℓ_low : ∀ k : Fin K, u_ℓ_low < w.u k ⟨2, 0⟩)
    (hact : 0 < σ_u ∨ 0 < ecoDrivingTimeBudgetMult (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁
      f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0)
      lamIneq)
    (k : Fin K) (sub : Fin 3) :
    let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
    0 < P.b sub + (P.Gᵀ *ᵥ P.kktNetMult μEq k) sub := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
  have hrel := (P.isRelaxedFeasible_iff w).1 ((P.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨_, hbox, _⟩ := (P.isOmegaFeasible_iff w).1 hrel.1
  have hd1 : DifferentiableAt ℝ (P.hTuple 1)
      (subsysState (w.x k.castSucc) 1, subsysInput (w.u k) 1, w.y k 1) :=
    ((P.reqStrictDecOutput_iff.1 hdec) k 1 _ _ (w.y k 1)
      (P.mem_subsysBox_of_isBoxFeasible hbox k 1)).1
  have hlam_nn := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
  have huv_upper_zero :
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨1, 0⟩)))))) = 0 := by
    have hcs := hkkt.compl_slackness
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨1, 0⟩))))))
    simp only [P.toRelaxedNLP_ineqCon_uUpper, Trajectory.equivEuclidean_apply_u,
      ecoDrivingOCP_uUpper, P] at hcs
    have hne : u_v_upp - w.u k ⟨1, 0⟩ ≠ 0 := by linarith [huv_upp k]
    exact (mul_eq_zero.1 hcs).resolve_right hne
  have hlam1_pos := ecoDriving_lam1_pos hδ hℓ hσ hdec hw hkkt huℓ_low hact k
  have hst_u1 := kkt_u_stationarity P hkkt k 1 0 hd1
  have ha1 : P.a ⟨1, 0⟩ = 0 := by simp [P]
  have hB1 : (∑ j' : StateIdx ecoNx, μEq (Sum.inr (Sum.inl (k, j'))) * P.B j' ⟨1, 0⟩) = 0 := by
    rw [Fintype.sum_sigma, Fin.sum_univ_three]
    simp [P]
  have hF1 : (P.Fᵀ *ᵥ P.kktNetMult μEq k) ⟨1, 0⟩ = -P.kktNetMult μEq k 1 := by
    simp [P, Matrix.mulVec, dotProduct]
  have hin1 : P.inputPartial 1 (subsysState (w.x k.castSucc) 1) (subsysInput (w.u k) 1)
      (w.y k 1) 0 = m * w.u k ⟨1, 0⟩ := by
    rw [P.inputPartial_apply]
    have heq : (fun t : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
        (Function.update (subsysInput (w.u k) 1) 0 t) (w.y k 1)) =
        fun t ↦ (1 / 2) * m * t ^ 2 - w.y k 1 := by ext t; simp [P]
    rw [heq, subsysInput_apply]
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w.u k ⟨1, 0⟩) (w.u k ⟨1, 0⟩) := by
      simpa [pow_one] using (hasDerivAt_id' (w.u k ⟨1, 0⟩)).fun_pow 2
    exact ((hp.const_mul ((1 / 2 : ℝ) * m)).fun_sub
      (hasDerivAt_const (w.u k ⟨1, 0⟩) (w.y k 1))).deriv.trans (by ring)
  rw [ha1, hB1, hF1, hin1, huv_upper_zero] at hst_u1
  have hu1_pos : 0 < w.u k ⟨1, 0⟩ := by
    have hl := (((P.isBoxFeasible_iff w).1 hbox).2 k ⟨1, 0⟩).1
    simp [P] at hl; linarith
  have hL1_nn : 0 ≤ lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨1, 0⟩))))) := hlam_nn _
  have hμ1_pos : 0 < P.kktConvMult lamIneq k 1 := by
    have hmul : 0 < P.kktConvMult lamIneq k 1 * (m * w.u k ⟨1, 0⟩) := by linarith
    exact pos_of_mul_pos_left hmul (mul_nonneg hm.le hu1_pos.le)
  have hst_y1 := P.kkt_y_stationarity hdec hw hkkt k 1
  have hμ1_eq_lam0 : P.kktConvMult lamIneq k 1 = P.kktNetMult μEq k 0 := by
    have hout : P.outputPartial 1 (subsysState (w.x k.castSucc) 1)
        (subsysInput (w.u k) 1) (w.y k 1) = -1 := by
      rw [P.outputPartial_apply]
      have heq : (fun y : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
          (subsysInput (w.u k) 1) y) = fun y ↦ (1 / 2) * m * (w.u k ⟨1, 0⟩) ^ 2 - y := by
        ext y; simp [P]
      rw [heq]; exact ((hasDerivAt_const (w.y k 1) _).fun_sub (hasDerivAt_id' _)).deriv.trans
        (by ring)
    have hG1 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 1 = P.kktNetMult μEq k 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hb1 : P.b 1 = 0 := by simp [P]
    rw [hb1, hG1, hout] at hst_y1; linarith
  have hlam0_pos : 0 < P.kktNetMult μEq k 0 := hμ1_eq_lam0 ▸ hμ1_pos
  rcases sub with ⟨_ | _ | _ | s', hs'⟩
  · change 0 < P.b 0 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 0
    have hG0 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 0 = 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hb0' : P.b 0 = b_0 := by simp [P]
    rw [hb0', hG0, add_zero]; exact hb₀
  · change 0 < P.b 1 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 1
    have hG1 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 1 = P.kktNetMult μEq k 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hb1 : P.b 1 = 0 := by simp [P]
    rw [hb1, hG1, zero_add]; exact hlam0_pos
  · change 0 < P.b 2 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 2
    have hG2 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 2 = P.kktNetMult μEq k 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hb2 : P.b 2 = 0 := by simp [P]
    rw [hb2, hG2, zero_add]; exact hlam1_pos
  · omega

/-- **Exactness of the $K$-stage eco-driving convex relaxation**: with `σ_y = 0`, `0 ≤ σ_u`,
`0 < b_0`, `0 < m`, `0 < δ_s`, `0 ≤ α₂`, `0 < u_v_low`, `0 < u_ℓ_low`, at any relaxed-feasible KKT
point `w` whose lethargy lower bound `u_ℓ_low < u_{ℓ,k}` and velocity upper bound
`u_{v,k} < u_v_upp` are strict, if **either** positive lethargy regularization `0 < σ_u` is applied
**or** the terminal time-budget multiplier `0 < ecoDrivingTimeBudgetMult P lamIneq` is strictly
positive, then `w` satisfies exact equality on all three converters (`w ∈ nonconvexFeasibleSet`),
globally solves the nonconvex eco-driving problem, and establishes `pCR = pNC`. -/
theorem ecoDrivingOCP_exact_of_isKKTPoint {K : ℕ} {m δ_s A_d B_d E_0 T_max α₂ α₁ : ℝ}
    {f_kin : Fin K → ℝ}
    {x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u : ℝ}
    (hm : 0 < m) (hδ : 0 < δ_s) (hb₀ : 0 < b_0) (hα₂ : 0 ≤ α₂)
    (hv : 0 < u_v_low) (hℓ : 0 < u_ℓ_low) (hσ : 0 ≤ σ_u)
    {w : Trajectory 3 2 K ecoNx ecoNu}
    (hw : w ∈ (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).relaxedFeasibleSet)
    {μEq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedEqIdx → ℝ}
    {lamIneq : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp
      u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).RelaxedIneqIdx → ℝ}
    (hkkt : (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).toRelaxedNLP.IsKKTPoint
      (Trajectory.equivEuclidean w) μEq lamIneq)
    (huv_upp : ∀ k : Fin K, w.u k ⟨1, 0⟩ < u_v_upp)
    (huℓ_low : ∀ k : Fin K, u_ℓ_low < w.u k ⟨2, 0⟩)
    (hact : 0 < σ_u ∨ 0 < ecoDrivingTimeBudgetMult (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁
      f_kin x_kin_low x_kin_upp u_kin_low u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0)
      lamIneq) :
    w ∈ (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
      u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).nonconvexFeasibleSet ∧
      IsMinOn (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
        u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).objective
        (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
          u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).nonconvexFeasibleSet w ∧
      (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
        u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).pCR =
        (ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
          u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0).pNC := by
  let P := ecoDrivingOCP K m δ_s A_d B_d E_0 T_max α₂ α₁ f_kin x_kin_low x_kin_upp u_kin_low
    u_kin_upp u_v_low u_v_upp u_ℓ_low u_ℓ_upp b_0 σ_u 0
  have hconv := ecoDrivingOCP_reqConvex (K := K) (m := m) (δ_s := δ_s) (A_d := A_d) (B_d := B_d)
    (E_0 := E_0) (T_max := T_max) (α₂ := α₂) (α₁ := α₁) (f_kin := f_kin)
    (x_kin_low := x_kin_low) (x_kin_upp := x_kin_upp) (u_kin_low := u_kin_low)
    (u_kin_upp := u_kin_upp) (u_v_low := u_v_low) (u_v_upp := u_v_upp) (u_ℓ_low := u_ℓ_low)
    (u_ℓ_upp := u_ℓ_upp) (b_0 := b_0) (σ_u := σ_u) (σ_y := 0) hm.le hα₂ hℓ
  have hdec := ecoDrivingOCP_reqStrictDecOutput (K := K) (m := m) (δ_s := δ_s) (A_d := A_d)
    (B_d := B_d) (E_0 := E_0) (T_max := T_max) (α₂ := α₂) (α₁ := α₁) (f_kin := f_kin)
    (x_kin_low := x_kin_low) (x_kin_upp := x_kin_upp) (u_kin_low := u_kin_low)
    (u_kin_upp := u_kin_upp) (u_v_low := u_v_low) (u_v_upp := u_v_upp) (u_ℓ_low := u_ℓ_low)
    (u_ℓ_upp := u_ℓ_upp) (b_0 := b_0) (σ_u := σ_u) (σ_y := 0) hℓ
  have hpos_all : ∀ (k : Fin K) (sub : Fin 3),
      0 < P.b sub + (P.Gᵀ *ᵥ P.kktNetMult μEq k) sub :=
    ecoDriving_pos_node_mult hm hδ hb₀ hv hℓ hσ hdec hw hkkt huv_upp huℓ_low hact
  exact P.exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint hconv hdec hw hkkt hpos_all

end EcoDrivingOCP

end Papers.arxiv_2405_00447

