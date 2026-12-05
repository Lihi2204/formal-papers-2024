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

public import Papers.arxiv_2405_00447.ConstraintQualification
public import Papers.arxiv_2405_00447.ExactRelaxation
public import Papers.arxiv_2405_00447.SecondOrderCone

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Series-Hybrid Complete Vehicle Energy Management (CVEM) Example

This module formalizes, under standard Lean axioms, Example 2 of
`arXiv:2405.00447v1` (series-hybrid vehicle energy management with fuel converter `f`, battery
storage converter/buffer `s`, and electric machine converter `em`):

1. **Continuous-to-discrete battery energy buffer step**: exact integration of `dE/dt = -P_s`
   over `[t₀, t₀ + δ_T]` under constant input `u_s = -P_s` yields `E(t₀ + δ_T) = E(t₀) + δ_T u_s`.
2. **Canonical `K`-stage `cvemOCP` formulation**: 3 quadratic converters (`0 = f`, `1 = s`,
   `2 = em`), 1 scalar battery state (`cvemNx = ![0, 1, 0]`), and 2 network nodes (dissipative
   drivetrain `y_{f,k} + y_{em,k} + s_{br,k} = v_{p,k}` and conservative electrical bus
   `y_{s,k} + u_{em,k} = 0`), with optional electric-machine output regularization `σ_em`
   (Section III-B).
3. **Structural requirements, SOCP representability, and exactness**: verification of `ReqConvex`,
   `ReqStrictDecOutput`, `ReqNoSelfLoop`, `ReqFullRowRank`, `IsSOCRepresentableConverter`, KKT
   exactness (`w ∈ nonconvexFeasibleSet` and `pCR = pNC`) on the strictly decreasing EM branch
   `2 α₂(em) u_{em,k} + α₁(em) < 0`, and a concrete non-degenerate nonconvex-feasible trajectory
   witness `cvemSampleTraj`.

## Main declarations

- `Papers.arxiv_2405_00447.batteryBuffer_step_eq`.
- `Papers.arxiv_2405_00447.cvemNx`, `Papers.arxiv_2405_00447.cvemNu`,
  `Papers.arxiv_2405_00447.cvemOCP`, `Papers.arxiv_2405_00447.cvemOCP_reqConvex`,
  `Papers.arxiv_2405_00447.cvemOCP_reqStrictDecOutput`,
  `Papers.arxiv_2405_00447.cvemOCP_reqNoSelfLoop`,
  `Papers.arxiv_2405_00447.cvemOCP_reqFullRowRank`,
  `Papers.arxiv_2405_00447.cvemOCP_isSOCRepresentable`,
  `Papers.arxiv_2405_00447.cvemOCP_exact_of_isKKTPoint`,
  `Papers.arxiv_2405_00447.cvemSampleTraj`,
  `Papers.arxiv_2405_00447.cvemSampleTraj_mem_nonconvexFeasibleSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Example 2
(`\label{exmp:EM}`, lines 150–184) and Section III-B (line 363).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

section CVEMHelpers

private lemma cvem_rank_two_of_cols {C : Type*} [Fintype C] (M : Matrix (Fin 2) C ℝ)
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

private lemma cvem_kkt_u_stationarity {M J K : ℕ} {nx nu : Fin M → ℕ}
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

end CVEMHelpers

section BatteryBufferContinuous

/-- Exact continuous-to-discrete battery energy buffer integration: if `E` is continuous on
`[t₀, t₀ + δ_T]` (`0 ≤ δ_T`) and satisfies `dE/dt = -P_s = u_s` on `(t₀, t₀ + δ_T)`, then
`E (t₀ + δ_T) = E t₀ + δ_T * u_s`. -/
theorem batteryBuffer_step_eq {E : ℝ → ℝ} {t₀ δ_T u_s : ℝ} (hδ : 0 ≤ δ_T)
    (hcont : ContinuousOn E (Set.Icc t₀ (t₀ + δ_T)))
    (hderiv : ∀ t ∈ Set.Ioo t₀ (t₀ + δ_T), HasDerivAt E u_s t) :
    E (t₀ + δ_T) = E t₀ + δ_T * u_s := by
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · have hlt : t₀ < t₀ + δ_T := by linarith
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ u_s) hlt hcont hderiv
    have hne : t₀ + δ_T - t₀ ≠ 0 := by linarith
    have hmul : u_s * (t₀ + δ_T - t₀) = E (t₀ + δ_T) - E t₀ := by
      rw [hslope, div_mul_cancel₀ _ hne]
    linarith

end BatteryBufferContinuous

section CVEMOCP

/-- Subsystem state dimensions `![0, 1, 0]` for the series-hybrid CVEM problem (`0 = f`, `1 = s`,
`2 = em`), where only the battery buffer `s` carries a scalar energy state. -/
abbrev cvemNx : Fin 3 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0

/-- Subsystem input dimensions `![1, 1, 1]` for the series-hybrid CVEM problem (`0 = f`, `1 = s`,
`2 = em`). -/
abbrev cvemNu : Fin 3 → ℕ := fun _ ↦ 1

/-- Canonical `K`-stage `PowerNetworkOCP` formulation of the series-hybrid CVEM problem (`M = 3`
converters: `0 = f` fuel, `1 = s` battery, `2 = em` electric machine; `J = 2` nodes: dissipative
drivetrain `y_{f,k} + y_{em,k} + s_{br,k} = v_{p,k}` and conservative electrical bus
`y_{s,k} + u_{em,k} = 0`), with optional EM output regularization `σ_em`. -/
noncomputable def cvemOCP (K : ℕ) (δ_T E_0 : ℝ) (α₂ α₁ α₀ : Fin 3 → ℝ) (v_p : Fin K → ℝ)
    (x_s_low x_s_upp : ℝ) (u_low u_upp : Fin 3 → ℝ) (σ_em : ℝ) :
    PowerNetworkOCP 3 2 K cvemNx cvemNu where
  a _ := 0
  b := ![1, 0, σ_em]
  h sub _ um ym := quadPolyConverter (α₂ sub) (α₁ sub) (α₀ sub) (um 0) ym
  A p q := if p.1 = 1 ∧ q.1 = 1 then 1 else 0
  B p q := if p.1 = 1 ∧ q.1 = 1 then δ_T else 0
  xInit _ := E_0
  f _ _ := 0
  E _ _ := 0
  F j q := if j = 1 ∧ q.1 = 2 then 1 else 0
  G := Matrix.of fun j m ↦
    if j = 0 ∧ (m = 0 ∨ m = 2) then 1 else if j = 1 ∧ m = 1 then 1 else 0
  v k j := if j = 0 then v_p k else 0
  isDissipative := ![true, false]
  xLower _ _ := x_s_low
  xUpper _ _ := x_s_upp
  uLower _ q := u_low q.1
  uUpper _ q := u_upp q.1

section CVEMOCPSimp
variable (K : ℕ) (δ_T E_0 : ℝ) (α₂ α₁ α₀ : Fin 3 → ℝ) (v_p : Fin K → ℝ)
  (x_s_low x_s_upp : ℝ) (u_low u_upp : Fin 3 → ℝ) (σ_em : ℝ)

@[simp] theorem cvemOCP_a (idx : InputIdx cvemNu) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).a idx = 0 := rfl
@[simp] theorem cvemOCP_b :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).b = ![1, 0, σ_em] := rfl
@[simp] theorem cvemOCP_h (sub : Fin 3) (xm : Fin (cvemNx sub) → ℝ) (um : Fin (cvemNu sub) → ℝ)
    (ym : ℝ) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).h sub xm um ym =
      quadPolyConverter (α₂ sub) (α₁ sub) (α₀ sub) (um 0) ym := rfl
@[simp] theorem cvemOCP_A (p q : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).A p q =
      if p.1 = 1 ∧ q.1 = 1 then 1 else 0 := rfl
@[simp] theorem cvemOCP_B (p : StateIdx cvemNx) (q : InputIdx cvemNu) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).B p q =
      if p.1 = 1 ∧ q.1 = 1 then δ_T else 0 := rfl
@[simp] theorem cvemOCP_xInit (p : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).xInit p = E_0 := rfl
@[simp] theorem cvemOCP_f (k : Fin K) (p : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).f k p = 0 := rfl
@[simp] theorem cvemOCP_E (j : Fin 2) (p : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).E j p = 0 := rfl
@[simp] theorem cvemOCP_F (j : Fin 2) (q : InputIdx cvemNu) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).F j q =
      if j = 1 ∧ q.1 = 2 then 1 else 0 := rfl
@[simp] theorem cvemOCP_G :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).G =
      Matrix.of fun j m ↦
        if j = 0 ∧ (m = 0 ∨ m = 2) then 1 else if j = 1 ∧ m = 1 then 1 else 0 := rfl
@[simp] theorem cvemOCP_v (k : Fin K) (j : Fin 2) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).v k j =
      if j = 0 then v_p k else 0 := rfl
@[simp] theorem cvemOCP_isDissipative :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).isDissipative =
      ![true, false] := rfl
@[simp] theorem cvemOCP_xLower (k : Fin (K + 1)) (p : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).xLower k p = x_s_low := rfl
@[simp] theorem cvemOCP_xUpper (k : Fin (K + 1)) (p : StateIdx cvemNx) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).xUpper k p = x_s_upp := rfl
@[simp] theorem cvemOCP_uLower (k : Fin K) (q : InputIdx cvemNu) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).uLower k q = u_low q.1 := rfl
@[simp] theorem cvemOCP_uUpper (k : Fin K) (q : InputIdx cvemNu) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).uUpper k q = u_upp q.1 := rfl
end CVEMOCPSimp

/-- `cvemOCP` satisfies `ReqConvex` whenever `∀ m, 0 ≤ α₂ m`. -/
theorem cvemOCP_reqConvex {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ} {v_p : Fin K → ℝ}
    {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ} (hα₂ : ∀ m : Fin 3, 0 ≤ α₂ m) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).ReqConvex := by
  let P := cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em
  rw [PowerNetworkOCP.reqConvex_iff]; intro k sub
  exact P.convexOn_subsysCyl_of_quadPolyConverter k sub 0 (hα₂ sub) (α₁ sub) (α₀ sub)
    (fun _ _ _ ↦ rfl)

/-- `cvemOCP` satisfies `ReqStrictDecOutput` unconditionally (`∂h_m/∂y = -1 < 0`). -/
theorem cvemOCP_reqStrictDecOutput (K : ℕ) (δ_T E_0 : ℝ) (α₂ α₁ α₀ : Fin 3 → ℝ) (v_p : Fin K → ℝ)
    (x_s_low x_s_upp : ℝ) (u_low u_upp : Fin 3 → ℝ) (σ_em : ℝ) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).ReqStrictDecOutput := by
  let P := cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em
  rw [PowerNetworkOCP.reqStrictDecOutput_iff]; intro k sub xm um ym _
  refine ⟨?_, ?_⟩
  · have hfn : P.hTuple sub = fun z : (Fin (cvemNx sub) → ℝ) × (Fin 1 → ℝ) × ℝ ↦
        quadPolyConverter (α₂ sub) (α₁ sub) (α₀ sub) (z.2.1 0) z.2.2 := rfl
    rw [hfn]; exact differentiableAt_quadPolyConverter (α₂ sub) (α₁ sub) (α₀ sub) (xm, um, ym)
  · have hfn : (fun y ↦ P.h sub xm um y) =
        fun y ↦ quadPolyConverter (α₂ sub) (α₁ sub) (α₀ sub) (um 0) y := rfl
    rw [hfn]; exact deriv_quadPolyConverter_output_neg (α₂ sub) (α₁ sub) (α₀ sub) (um 0) ym

/-- `cvemOCP` satisfies `ReqNoSelfLoop` unconditionally. -/
theorem cvemOCP_reqNoSelfLoop (K : ℕ) (δ_T E_0 : ℝ) (α₂ α₁ α₀ : Fin 3 → ℝ) (v_p : Fin K → ℝ)
    (x_s_low x_s_upp : ℝ) (u_low u_upp : Fin 3 → ℝ) (σ_em : ℝ) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).ReqNoSelfLoop := by
  rw [PowerNetworkOCP.reqNoSelfLoop_iff]; intro j sub hG
  fin_cases j <;> fin_cases sub <;> simp at hG ⊢

private lemma cvem_inputPartial_eq {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ}
    {v_p : Fin K → ℝ} {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ}
    (sub : Fin 3) (xm : Fin (cvemNx sub) → ℝ) (um : Fin (cvemNu sub) → ℝ) (ym : ℝ) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).inputPartial sub xm um ym 0 =
      2 * α₂ sub * um 0 + α₁ sub := by
  rw [PowerNetworkOCP.inputPartial_apply]
  have heq : (fun t : ℝ ↦
      (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).h sub xm
        (Function.update um 0 t) ym) =
      fun t ↦ α₂ sub * t ^ 2 + α₁ sub * t + α₀ sub - ym := by ext t; simp
  rw [heq]
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * um 0) (um 0) := by
    simpa [pow_one] using (hasDerivAt_id' (um 0)).fun_pow 2
  have hd := (((hp.const_mul (α₂ sub)).fun_add ((hasDerivAt_id' (um 0)).const_mul (α₁ sub))).fun_add
    (hasDerivAt_const (um 0) (α₀ sub))).fun_sub (hasDerivAt_const (um 0) ym)
  rw [hd.deriv]; ring

private lemma cvem_outputPartial_eq {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ}
    {v_p : Fin K → ℝ} {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ}
    (sub : Fin 3) (xm : Fin (cvemNx sub) → ℝ) (um : Fin (cvemNu sub) → ℝ) (ym : ℝ) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).outputPartial sub xm um ym =
      -1 := by
  rw [PowerNetworkOCP.outputPartial_apply]
  exact deriv_quadPolyConverter_output (α₂ sub) (α₁ sub) (α₀ sub) (um 0) ym

/-- `cvemOCP` satisfies `ReqFullRowRank` whenever the fuel (`m = 0`) and battery (`m = 1`)
quadratic converters have nonzero slope `2 * α₂ m * u + α₁ m ≠ 0` across their input intervals
`[u_low m, u_upp m]`. -/
theorem cvemOCP_reqFullRowRank {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ} {v_p : Fin K → ℝ}
    {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ}
    (hf_slope : ∀ u : ℝ, u_low 0 ≤ u → u ≤ u_upp 0 → 2 * α₂ 0 * u + α₁ 0 ≠ 0)
    (hs_slope : ∀ u : ℝ, u_low 1 ≤ u → u ≤ u_upp 1 → 2 * α₂ 1 * u + α₁ 1 ≠ 0) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).ReqFullRowRank := by
  let P := cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em
  rw [PowerNetworkOCP.reqFullRowRank_iff]; intro w hw k
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  have huB := ((P.isBoxFeasible_iff w).1 hbox).2
  have h0b : u_low 0 ≤ w.u k ⟨0, 0⟩ ∧ w.u k ⟨0, 0⟩ ≤ u_upp 0 := huB k ⟨0, 0⟩
  have h1b : u_low 1 ≤ w.u k ⟨1, 0⟩ ∧ w.u k ⟨1, 0⟩ ≤ u_upp 1 := huB k ⟨1, 0⟩
  let M := P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)
  have h01 : M 0 ⟨1, 0⟩ = 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply]; simp [P]
  have h00 : M 0 ⟨0, 0⟩ ≠ 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply,
      cvem_outputPartial_eq, cvem_inputPartial_eq]
    simp only [cvemOCP_F, cvemOCP_G, P, Matrix.of_apply, subsysInput_apply]
    norm_num; exact hf_slope _ h0b.1 h0b.2
  have h11 : M 1 ⟨1, 0⟩ ≠ 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply,
      cvem_outputPartial_eq, cvem_inputPartial_eq]
    simp only [cvemOCP_F, cvemOCP_G, P, Matrix.of_apply, subsysInput_apply]
    norm_num; exact hs_slope _ h1b.1 h1b.2
  exact cvem_rank_two_of_cols M ⟨0, 0⟩ ⟨1, 0⟩ h01 h00 h11

/-- All three quadratic converters in `cvemOCP` satisfy `IsSOCRepresentableConverter` whenever
`∀ m, 0 ≤ α₂ m`. -/
theorem cvemOCP_isSOCRepresentable {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ}
    {v_p : Fin K → ℝ} {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ}
    (hα₂ : ∀ m : Fin 3, 0 ≤ α₂ m) (sub : Fin 3) :
    (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).IsSOCRepresentableConverter
      sub :=
  PowerNetworkOCP.IsSOCRepresentableConverter.of_quadPolyConverter _ sub 0 (hα₂ sub) (α₁ sub)
    (α₀ sub) (fun _ _ _ ↦ rfl)

/-- **Exactness of the $K$-stage series-hybrid CVEM convex relaxation**: with `∀ m, 0 ≤ α₂ m`
and positive electric-machine output regularization `0 < σ_em`, at any relaxed-feasible KKT point
`w` whose EM input operates on the strictly decreasing motoring branch
`2 * α₂ 2 * u_{em,k} + α₁ 2 < 0` with strict upper bound `u_{em,k} < u_upp 2`, every converter
holds with equality (`w ∈ nonconvexFeasibleSet`), `w` globally minimizes the nonconvex CVEM
objective, and `pCR = pNC`. -/
theorem cvemOCP_exact_of_isKKTPoint {K : ℕ} {δ_T E_0 : ℝ} {α₂ α₁ α₀ : Fin 3 → ℝ}
    {v_p : Fin K → ℝ} {x_s_low x_s_upp : ℝ} {u_low u_upp : Fin 3 → ℝ} {σ_em : ℝ}
    (hα₂ : ∀ m : Fin 3, 0 ≤ α₂ m) (hσ : 0 < σ_em)
    {w : Trajectory 3 2 K cvemNx cvemNu}
    (hw : w ∈ (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).relaxedFeasibleSet)
    {μEq : (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).RelaxedEqIdx → ℝ}
    {lamIneq :
      (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).RelaxedIneqIdx → ℝ}
    (hkkt :
      (cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em).toRelaxedNLP.IsKKTPoint
        (Trajectory.equivEuclidean w) μEq lamIneq)
    (hem_slope : ∀ k : Fin K, 2 * α₂ 2 * w.u k ⟨2, 0⟩ + α₁ 2 < 0)
    (hem_upp : ∀ k : Fin K, w.u k ⟨2, 0⟩ < u_upp 2) :
    let P := cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em
    w ∈ P.nonconvexFeasibleSet ∧ IsMinOn P.objective P.nonconvexFeasibleSet w ∧
      P.pCR = P.pNC := by
  let P := cvemOCP K δ_T E_0 α₂ α₁ α₀ v_p x_s_low x_s_upp u_low u_upp σ_em
  have hconv : P.ReqConvex := cvemOCP_reqConvex hα₂
  have hdec : P.ReqStrictDecOutput := cvemOCP_reqStrictDecOutput _ _ _ _ _ _ _ _ _ _ _ _
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  have hlam_nn := (Optimization.NonlinearProgram.isKKTPoint_iff _ _ _ _).1 hkkt |>.2.1
  have hpos_all : ∀ (k : Fin K) (sub : Fin 3), 0 < P.b sub + (P.Gᵀ *ᵥ P.kktNetMult μEq k) sub := by
    intro k sub
    have hlam0_nn : 0 ≤ P.kktNetMult μEq k 0 :=
      P.kktNetMult_nonneg_of_isDissipative hkkt k rfl
    have hG0 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 0 = P.kktNetMult μEq k 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hG1 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 1 = P.kktNetMult μEq k 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hG2 : (P.Gᵀ *ᵥ P.kktNetMult μEq k) 2 = P.kktNetMult μEq k 0 := by
      simp [P, Matrix.mulVec, dotProduct]
    have hpos2 : 0 < P.b 2 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 2 := by
      have hb2 : P.b 2 = σ_em := by simp [P]
      rw [hb2, hG2]; linarith
    have hμ2_pos : 0 < P.kktConvMult lamIneq k 2 :=
      (P.kktConvMult_pos_and_evalConverter_eq_zero_of_pos hdec hw hkkt hpos2).1
    have hd2 : DifferentiableAt ℝ (P.hTuple 2)
        (subsysState (w.x k.castSucc) 2, subsysInput (w.u k) 2, w.y k 2) :=
      ((P.reqStrictDecOutput_iff.1 hdec) k 2 _ _ (w.y k 2)
        (P.mem_subsysBox_of_isBoxFeasible hbox k 2)).1
    have hst_u2 := cvem_kkt_u_stationarity P hkkt k 2 0 hd2
    have hB2 : (∑ j' : StateIdx cvemNx, μEq (Sum.inr (Sum.inl (k, j'))) * P.B j' ⟨2, 0⟩) = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [P]
    have hF2 : (P.Fᵀ *ᵥ P.kktNetMult μEq k) ⟨2, 0⟩ = P.kktNetMult μEq k 1 := by
      simp [P, Matrix.mulVec, dotProduct]
    have huU2_zero :
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩)))))) = 0 := by
      have hcs := hkkt.compl_slackness
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩))))))
      simp only [P.toRelaxedNLP_ineqCon_uUpper, Trajectory.equivEuclidean_apply_u,
        cvemOCP_uUpper, P] at hcs
      exact (mul_eq_zero.1 hcs).resolve_right (by linarith [hem_upp k])
    have huL2_nn : 0 ≤ lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, ⟨2, 0⟩))))) := hlam_nn _
    have hin2 : P.inputPartial 2 (subsysState (w.x k.castSucc) 2) (subsysInput (w.u k) 2)
        (w.y k 2) 0 = 2 * α₂ 2 * w.u k ⟨2, 0⟩ + α₁ 2 :=
      cvem_inputPartial_eq 2 _ _ _
    have ha2 : P.a ⟨2, 0⟩ = 0 := rfl
    rw [ha2, hB2, hF2, hin2, huU2_zero] at hst_u2
    have hprod_neg : P.kktConvMult lamIneq k 2 * (2 * α₂ 2 * w.u k ⟨2, 0⟩ + α₁ 2) < 0 :=
      mul_neg_of_pos_of_neg hμ2_pos (hem_slope k)
    have hlam1_pos : 0 < P.kktNetMult μEq k 1 := by linarith
    rcases sub with ⟨_ | _ | _ | s', hs'⟩
    · change 0 < P.b 0 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 0
      have hb0 : P.b 0 = 1 := by simp [P]
      rw [hb0, hG0]; linarith
    · change 0 < P.b 1 + (P.Gᵀ *ᵥ P.kktNetMult μEq k) 1
      have hb1 : P.b 1 = 0 := by simp [P]
      rw [hb1, hG1]; linarith
    · exact hpos2
    · omega
  exact P.exact_nonconvex_and_pCR_eq_pNC_of_isKKTPoint hconv hdec hw hkkt hpos_all

/-- Non-degenerate single-stage nonconvex-feasible trajectory witness for `cvemOCP`:
fuel input `u_f = 1`, discharging battery `u_s = -1` (`y_s = 11/10`), motoring EM
`u_em = -11/10` (`y_em = 1221/1000`), and zero brake slack `s_br = 0` meeting load
`v_p = 2321/1000`. -/
noncomputable def cvemSampleTraj : Trajectory 3 2 1 cvemNx cvemNu where
  x k _ := if k.val = 0 then 10 else 9
  u _ q := ![1, -1, -(11 / 10)] q.1
  y _ := ![11 / 10, 11 / 10, 1221 / 1000]
  s _ _ := 0

/-- Non-vacuity witness: `cvemSampleTraj` belongs to `nonconvexFeasibleSet` of a strictly
quadratic (`α₂ = ![1/10, 1/10, 1/10]`, `α₁ = ![1, -1, -1]`) series-hybrid `cvemOCP` satisfying
`ReqConvex`, `ReqStrictDecOutput`, `ReqNoSelfLoop`, `ReqFullRowRank`, and
`IsSOCRepresentableConverter` with EM operating strictly on the decreasing motoring branch. -/
theorem cvemSampleTraj_mem_nonconvexFeasibleSet (σ_em : ℝ) :
    let P := cvemOCP 1 1 10 ![1 / 10, 1 / 10, 1 / 10] ![1, -1, -1] ![0, 0, 0]
      (fun _ ↦ 2321 / 1000) 0 20 ![0, -2, -2] ![4, 2, 2] σ_em
    cvemSampleTraj ∈ P.nonconvexFeasibleSet ∧ P.ReqConvex ∧ P.ReqStrictDecOutput ∧
      P.ReqNoSelfLoop ∧ P.ReqFullRowRank ∧ (∀ sub : Fin 3, P.IsSOCRepresentableConverter sub) := by
  let P := cvemOCP 1 1 10 ![1 / 10, 1 / 10, 1 / 10] ![1, -1, -1] ![0, 0, 0]
    (fun _ ↦ 2321 / 1000) 0 20 ![0, -2, -2] ![4, 2, 2] σ_em
  have hα₂ : ∀ m : Fin 3, 0 ≤ (![1 / 10, 1 / 10, 1 / 10] : Fin 3 → ℝ) m := fun m ↦ by
    fin_cases m <;> norm_num
  have hstate_sum : ∀ φ : StateIdx cvemNx → ℝ, (∑ q : StateIdx cvemNx, φ q) = φ ⟨1, 0⟩ := by
    intro φ; rw [Fintype.sum_sigma, Fin.sum_univ_three]
    have h0 : (∑ i : Fin (cvemNx 0), φ ⟨0, i⟩) = 0 := Fintype.sum_empty (fun i ↦ φ ⟨0, i⟩)
    have h2 : (∑ i : Fin (cvemNx 2), φ ⟨2, i⟩) = 0 := Fintype.sum_empty (fun i ↦ φ ⟨2, i⟩)
    simp only [h0, h2, zero_add, add_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
  have hinput_sum : ∀ φ : InputIdx cvemNu → ℝ,
      (∑ q : InputIdx cvemNu, φ q) = φ ⟨0, 0⟩ + φ ⟨1, 0⟩ + φ ⟨2, 0⟩ := by
    intro φ; rw [Fintype.sum_sigma, Fin.sum_univ_three]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hmem : cvemSampleTraj ∈ P.nonconvexFeasibleSet := by
    rw [P.mem_nonconvexFeasibleSet_iff, P.isNonconvexFeasible_iff, P.isOmegaFeasible_iff,
      P.isDynamicsFeasible_iff, P.isBoxFeasible_iff, P.isSlackFeasible_iff,
      P.isNetworkFeasible_iff]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩⟩, ?_, ?_⟩
    · ext ⟨m, i⟩; fin_cases m
      · exact Fin.elim0 i
      · fin_cases i; simp [P, cvemSampleTraj]
      · exact Fin.elim0 i
    · intro k; ext ⟨m, i⟩; fin_cases k; fin_cases m
      · exact Fin.elim0 i
      · fin_cases i; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hstate_sum, hinput_sum,
          cvemOCP_A, cvemOCP_B, cvemOCP_f, cvemSampleTraj, P]
        norm_num
      · exact Fin.elim0 i
    · intro k ⟨m, i⟩; fin_cases m
      · exact Fin.elim0 i
      · fin_cases i; fin_cases k <;> simp [P, cvemSampleTraj] <;> norm_num
      · exact Fin.elim0 i
    · intro k ⟨m, i⟩; fin_cases m <;> fin_cases i <;> fin_cases k <;>
        simp [P, cvemSampleTraj] <;> norm_num
    · intro k; ext j; fin_cases k; fin_cases j <;>
        (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hstate_sum, hinput_sum,
          Fin.sum_univ_three, P, cvemSampleTraj, cvemOCP_E, cvemOCP_F, cvemOCP_G, cvemOCP_v];
         norm_num)
    · intro k m; rw [P.evalConverter_apply]; fin_cases k; fin_cases m <;>
        (simp [P, cvemSampleTraj]; norm_num)
  exact ⟨hmem, cvemOCP_reqConvex hα₂,
    cvemOCP_reqStrictDecOutput _ _ _ _ _ _ _ _ _ _ _ _,
    cvemOCP_reqNoSelfLoop _ _ _ _ _ _ _ _ _ _ _ _,
    cvemOCP_reqFullRowRank (fun u hu0 _ ↦ by dsimp at hu0 ⊢; linarith)
      (fun u _ hu1 ↦ by dsimp at hu1 ⊢; linarith),
    fun sub ↦ cvemOCP_isSOCRepresentable hα₂ sub⟩

end CVEMOCP

end Papers.arxiv_2405_00447
