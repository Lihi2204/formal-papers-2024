module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayobami Olajube, Koto Omiloli, Satish
   Vedula, Olugbenga Anubi, "Decentralized Droop-based Finite-Control-Set Model Predictive
   Control of Inverter-based Resources in Islanded AC Microgrid", arXiv:2407.07281,
   https://arxiv.org/abs/2407.07281. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_07281.DroopControl
public import Papers.arxiv_2407_07281.MicrogridModel
public import Papers.arxiv_2407_07281.Switching

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Electromagnetic Energy Passivity, Euler Discretization, FCS-MPC, and Three-IBR Benchmark

This module formalizes the stored-energy passivity dissipation identity, forward-Euler
discretization, closed-loop Lyapunov contraction under dissipative shunt load, one-step finite-
control-set MPC problem, PI voltage-loop reference current, and Section V three-IBR benchmark
from `arXiv:2407.07281`.

## Main declarations

* `MicrogridCircuit.energyMat`, `MicrogridCircuit.posDef_energyMat`,
  `MicrogridCircuit.microgridEnergy`, `MicrogridCircuit.energyMat_mul_stateMat_quadratic`,
  `hasDerivAt_microgridEnergy`, `microgridEnergy_antitone_unforced`: stored-energy Lyapunov
  function and continuous-time passivity dissipation identity.
* `MicrogridCircuit.discA`, `MicrogridCircuit.discB`, `MicrogridCircuit.discE`,
  `MicrogridCircuit.discStep`, `MicrogridCircuit.discTrajectory`, `MicrogridCircuit.discOutput`,
  `microgridEnergy_discA_sub`, `MicrogridCircuit.closedLoopStateMat`,
  `MicrogridCircuit.closedLoopDiscMat`, `exists_small_ts_lyapunov_of_dissipative_load`: forward-
  Euler discretization and discrete-time Lyapunov contraction (`gL > 0`).
* `MicrogridCircuit.fcsMpcStepCost`, `exists_fcsMpc_minimizer`, `fcsMpcControl`,
  `piVoltageRef`, `piVoltageRef_at_zero`, `piVoltageRef_of_eq_ref`: one-step FCS-MPC optimization
  and PI voltage-control loop reference current.
* `threeIbrGraph`, `threeIbrGraph_incidenceMat`, `threeIbrCircuit`,
  `threeIbrCircuit_equal_droop_sharing`, `threeIbr_multiSwitchingVec_quantization`: Section V
  three-IBR, two-line microgrid benchmark and Table 1 parameter verification.

## Source correspondence

Corresponds to `main.tex`:
* Section III & Section II-A (`\eqref{dq0_eqn}`, `\eqref{eqn:V}`): electromagnetic energy
  passivity and discrete-time Lyapunov contraction (`hasDerivAt_microgridEnergy`,
  `microgridEnergy_antitone_unforced`, `exists_small_ts_lyapunov_of_dissipative_load`).
* Section IV-B (`\eqref{ss_disc}`, eqs. (14), (17), (18), lines 282–314): `discA`, `discB`,
  `discE`, `discTrajectory`, `fcsMpcStepCost`, `exists_fcsMpc_minimizer`, `piVoltageRef`.
* Section V (lines 320–354): `threeIbrGraph`, `threeIbrGraph_incidenceMat`, `threeIbrCircuit`,
  `threeIbrCircuit_equal_droop_sharing`, `threeIbr_multiSwitchingVec_quantization`.
-/

@[expose] public section

namespace Papers.arxiv_2407_07281

open PaperLib
open scoped Matrix

private lemma blk2_inv_mulVec {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (h : A * B = 1)
    (v : Fin 2 × Fin k → ℝ) : blk2 A *ᵥ (blk2 B *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_blk2, h, blk2_one, Matrix.one_mulVec]

private lemma blk2_mulVec_jKron_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin 2 × Fin k → ℝ) :
    blk2 A *ᵥ (jKron (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) = jKron A *ᵥ v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_jKron, Matrix.mul_one]

private lemma blk2_inv_mulVec_blk2 {k l : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (C : Matrix (Fin k) (Fin l) ℝ) (h : A * B = 1) (v : Fin 2 × Fin l → ℝ) :
    blk2 A *ᵥ (blk2 (B * C) *ᵥ v) = blk2 C *ᵥ v := by
  rw [Matrix.mulVec_mulVec, blk2_mul_blk2, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-! ### 4. Stored energy and passivity dissipation identity -/

namespace MicrogridCircuit

variable {n m : ℕ} (cfg : MicrogridCircuit n m)

/-- Block-diagonal stored-energy matrix `diag(I₂ ⊗ C_s, I₂ ⊗ L, I₂ ⊗ L_t)`. -/
def energyMat : Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ :=
  Matrix.fromBlocks (blk2 cfg.filterCapMat) 0 0
    (Matrix.fromBlocks (blk2 cfg.filterIndMat) 0 0 (blk2 cfg.lineIndMat))
/-- Definitional characterization of `MicrogridCircuit.energyMat`. -/
theorem energyMat_def :
    cfg.energyMat =
      Matrix.fromBlocks (blk2 cfg.filterCapMat) 0 0
        (Matrix.fromBlocks (blk2 cfg.filterIndMat) 0 0 (blk2 cfg.lineIndMat)) := rfl

private def energyDiagVec : MicrogridIdx n m → ℝ :=
  Sum.elim (fun k ↦ cfg.c k.2) (Sum.elim (fun k ↦ cfg.l k.2) (fun k ↦ cfg.lt k.2))

private lemma energyDiagVec_pos (idx : MicrogridIdx n m) : 0 < cfg.energyDiagVec idx := by
  rcases idx with k | k | k; exacts [cfg.hc k.2, cfg.hl k.2, cfg.hlt k.2]

/-- `MicrogridCircuit.energyMat` is a strictly positive diagonal matrix on `MicrogridIdx n m`. -/
theorem energyMat_eq_diagonal : cfg.energyMat = Matrix.diagonal (Sum.elim (fun k ↦ cfg.c k.2)
    (Sum.elim (fun k ↦ cfg.l k.2) (fun k ↦ cfg.lt k.2))) := by
  rw [energyMat_def]; ext p q
  rcases p with kp | kp | kp <;> rcases q with kq | kq | kq <;>
    simp [Matrix.diagonal_apply, filterCapMat_def, filterIndMat_def, lineIndMat_def]

private lemma energyMat_eq_diagonal_aux : cfg.energyMat = Matrix.diagonal cfg.energyDiagVec :=
  cfg.energyMat_eq_diagonal

/-- `MicrogridCircuit.energyMat` is symmetric. -/
theorem isSymm_energyMat : cfg.energyMat.IsSymm := by
  rw [cfg.energyMat_eq_diagonal]; exact Matrix.isSymm_diagonal _

/-- `MicrogridCircuit.energyMat` is positive definite. -/
theorem posDef_energyMat : cfg.energyMat.PosDef := by
  rw [cfg.energyMat_eq_diagonal_aux]; exact posDef_diagonal_of_pos cfg.energyDiagVec_pos

private lemma energyMat_mulVec_elim (a b : Fin 2 × Fin n → ℝ) (c : Fin 2 × Fin m → ℝ) :
    cfg.energyMat *ᵥ Sum.elim a (Sum.elim b c) =
      Sum.elim (blk2 cfg.filterCapMat *ᵥ a)
        (Sum.elim (blk2 cfg.filterIndMat *ᵥ b) (blk2 cfg.lineIndMat *ᵥ c)) := by
  rw [energyMat_def]
  change Matrix.fromBlocks (blk2 cfg.filterCapMat) 0 0
    (Matrix.fromBlocks (blk2 cfg.filterIndMat) 0 0 (blk2 cfg.lineIndMat)) *ᵥ
      Sum.elim a (Sum.elim b c) = _
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]; simp

/-- Blockwise evaluation of `cfg.energyMat *ᵥ (packState v i it).ofLp`. -/
@[simp, grind =] theorem energyMat_mulVec_packState
    (v i : EuclideanSpace ℝ (Fin 2 × Fin n)) (it : EuclideanSpace ℝ (Fin 2 × Fin m)) :
    cfg.energyMat *ᵥ (packState v i it).ofLp =
      Sum.elim (blk2 cfg.filterCapMat *ᵥ v.ofLp)
        (Sum.elim (blk2 cfg.filterIndMat *ᵥ i.ofLp) (blk2 cfg.lineIndMat *ᵥ it.ofLp)) :=
  cfg.energyMat_mulVec_elim v.ofLp i.ofLp it.ofLp

/-- Quadratic stored energy `V(x) = (1 / 2) * (xᵀ energyMat x)`. -/
noncomputable def microgridEnergy (x : EuclideanSpace ℝ (MicrogridIdx n m)) : ℝ :=
  (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ x.ofLp))
/-- Definitional characterization of `MicrogridCircuit.microgridEnergy`. -/
theorem microgridEnergy_def (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    cfg.microgridEnergy x = (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ x.ofLp)) := rfl

private lemma microgridEnergy_eq_sum (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    cfg.microgridEnergy x =
      (1 / 2 : ℝ) * ∑ idx : MicrogridIdx n m, cfg.energyDiagVec idx * x idx ^ 2 := by
  rw [microgridEnergy_def, cfg.energyMat_eq_diagonal_aux]; congr 1
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun idx _ ↦ by
    change x idx * (cfg.energyDiagVec idx * x idx) = cfg.energyDiagVec idx * x idx ^ 2; ring

/-- `MicrogridCircuit.microgridEnergy` vanishes at zero. -/
@[simp, grind =] theorem microgridEnergy_zero : cfg.microgridEnergy 0 = 0 := by
  simp [microgridEnergy_def]

/-- `MicrogridCircuit.microgridEnergy` is everywhere nonnegative. -/
theorem microgridEnergy_nonneg (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    0 ≤ cfg.microgridEnergy x := by
  rw [cfg.microgridEnergy_eq_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun idx _ ↦
    mul_nonneg (cfg.energyDiagVec_pos idx).le (sq_nonneg _))

/-- `MicrogridCircuit.microgridEnergy` is strictly positive for nonzero states. -/
theorem microgridEnergy_pos {x : EuclideanSpace ℝ (MicrogridIdx n m)} (hx : x ≠ 0) :
    0 < cfg.microgridEnergy x := by
  rw [cfg.microgridEnergy_eq_sum]
  have hne : ∃ idx : MicrogridIdx n m, x idx ≠ 0 := by
    by_contra h; push Not at h; exact hx (by ext idx; exact h idx)
  obtain ⟨idx₀, hidx₀⟩ := hne
  exact mul_pos (by norm_num) (Finset.sum_pos'
    (fun idx _ ↦ mul_nonneg (cfg.energyDiagVec_pos idx).le (sq_nonneg _))
    ⟨idx₀, Finset.mem_univ idx₀, mul_pos (cfg.energyDiagVec_pos idx₀) (sq_pos_of_ne_zero hidx₀)⟩)

/-- Exact cancellation of all `jKron` and Kirchhoff `incidenceMat` coupling terms in
`xᵀ (energyMat * stateMat * x)`: only resistive dissipation remains. -/
theorem energyMat_mul_stateMat_quadratic (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.stateMat *ᵥ x.ofLp)) =
      -((stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp)) -
        ((stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp)) := by
  let v := stateV x; let i := stateI x; let it := stateIt x
  have hx : x = packState v i it := (packState_stateV_stateI_stateIt x).symm
  have h_state : cfg.energyMat *ᵥ (cfg.stateMat *ᵥ x.ofLp) =
      Sum.elim (-(cfg.ωg • jKron cfg.filterCapMat) *ᵥ v.ofLp + i.ofLp +
          blk2 cfg.graph.incidenceMat *ᵥ it.ofLp)
        (Sum.elim (-v.ofLp - (cfg.ωg • jKron cfg.filterIndMat + blk2 cfg.filterResMat) *ᵥ i.ofLp)
          (-blk2 cfg.graph.incidenceMatᵀ *ᵥ v.ofLp -
            (cfg.ωg • jKron cfg.lineIndMat + blk2 cfg.lineResMat) *ᵥ it.ofLp)) := by
    rw [hx, cfg.stateMat_mulVec_packState, cfg.energyMat_mulVec_elim]; congr 1
    · simp only [Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.smul_mulVec]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_mulVec_jKron_one cfg.filterCapMat,
        blk2_inv_mulVec cfg.filterCapMat_mul_filterCapInvMat, blk2_inv_mulVec_blk2 _
          cfg.filterCapMat_mul_filterCapInvMat, neg_smul]
    · congr 1
      · simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.neg_mulVec, Matrix.add_mulVec,
          Matrix.smul_mulVec]
        simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec
          cfg.filterIndMat_mul_filterIndInvMat, blk2_mulVec_jKron_one cfg.filterIndMat,
          blk2_inv_mulVec_blk2 _ cfg.filterIndMat_mul_filterIndInvMat]
      · simp only [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
        simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul, blk2_inv_mulVec_blk2 _
          cfg.lineIndMat_mul_lineIndInvMat, blk2_mulVec_jKron_one cfg.lineIndMat]
  rw [show x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.stateMat *ᵥ x.ofLp)) =
      v.ofLp ⬝ᵥ (-(cfg.ωg • jKron cfg.filterCapMat) *ᵥ v.ofLp + i.ofLp +
        blk2 cfg.graph.incidenceMat *ᵥ it.ofLp) +
      i.ofLp ⬝ᵥ (-v.ofLp - (cfg.ωg • jKron cfg.filterIndMat + blk2 cfg.filterResMat) *ᵥ i.ofLp) +
      it.ofLp ⬝ᵥ (-blk2 cfg.graph.incidenceMatᵀ *ᵥ v.ofLp -
        (cfg.ωg • jKron cfg.lineIndMat + blk2 cfg.lineResMat) *ᵥ it.ofLp) from by
    rw [h_state, hx, packState_def]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact (add_assoc _ _ _).symm]
  have hkirch : v.ofLp ⬝ᵥ (blk2 cfg.graph.incidenceMat *ᵥ it.ofLp) =
      it.ofLp ⬝ᵥ (blk2 cfg.graph.incidenceMatᵀ *ᵥ v.ofLp) := by
    calc v.ofLp ⬝ᵥ (blk2 cfg.graph.incidenceMat *ᵥ it.ofLp)
        = (v.ofLp ᵥ* blk2 cfg.graph.incidenceMat) ⬝ᵥ it.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = ((blk2 cfg.graph.incidenceMat)ᵀ *ᵥ v.ofLp) ⬝ᵥ it.ofLp := by rw [Matrix.mulVec_transpose]
      _ = it.ofLp ⬝ᵥ (blk2 cfg.graph.incidenceMatᵀ *ᵥ v.ofLp) := by
          rw [blk2_transpose, dotProduct_comm]
  simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.add_mulVec, smul_eq_mul,
    dotProduct_jKron_mulVec_self cfg.isSymm_filterCapMat v.ofLp,
    dotProduct_jKron_mulVec_self cfg.isSymm_filterIndMat i.ofLp,
    dotProduct_jKron_mulVec_self cfg.isSymm_lineIndMat it.ofLp, mul_zero, neg_zero, zero_add,
    hkirch, dotProduct_comm i.ofLp v.ofLp]; ring

end MicrogridCircuit

private lemma hasDerivAt_quad_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) {x : ℝ → EuclideanSpace ℝ ι} {dx : EuclideanSpace ℝ ι} {t : ℝ}
    (hx : HasDerivAt x dx t) : HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
      ((x s).ofLp ⬝ᵥ (M *ᵥ (x s).ofLp))) ((x t).ofLp ⬝ᵥ (M *ᵥ dx.ofLp)) t := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (M *ᵥ z.ofLp)
      map_add' := fun a b ↦ by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun c a ↦ by ext p; simp [Matrix.mulVec_smul] }
  have hsym : inner ℝ dx (T (x t)) = inner ℝ (x t) (T dx) := by
    simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    calc (M *ᵥ (x t).ofLp) ⬝ᵥ dx.ofLp = dx.ofLp ⬝ᵥ (M *ᵥ (x t).ofLp) := dotProduct_comm _ _
      _ = (dx.ofLp ᵥ* M) ⬝ᵥ (x t).ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (Mᵀ *ᵥ dx.ofLp) ⬝ᵥ (x t).ofLp := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ dx.ofLp) ⬝ᵥ (x t).ofLp := by rw [hM.eq]
  rw [show (fun s ↦ (1 / 2 : ℝ) * ((x s).ofLp ⬝ᵥ (M *ᵥ (x s).ofLp))) =
      fun s ↦ (1 / 2 : ℝ) * inner ℝ (x s) (T (x s)) from funext fun s ↦ by
        simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    ← show (1 / 2 : ℝ) * (inner ℝ (x t) (T dx) + inner ℝ dx (T (x t))) =
        (x t).ofLp ⬝ᵥ (M *ᵥ dx.ofLp) from by
      rw [hsym]; simp only [T, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [dotProduct_comm]; ring]
  exact (hx.inner ℝ (T.hasFDerivAt.comp_hasDerivAt t hx)).const_mul (1 / 2 : ℝ)

/-- Energy / passivity dissipation identity along any `dq0` microgrid trajectory
(`\eqref{dq0_eqn}`): the derivative of stored energy equals negative resistive dissipation plus
supplied inverter power minus PCC load power. -/
theorem hasDerivAt_microgridEnergy {n m : ℕ} (cfg : MicrogridCircuit n m)
    {v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)} {it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m)}
    {u iL : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)}
    (htraj : IsDqTrajectory cfg v i it u iL) (t : ℝ) :
    HasDerivAt (fun s ↦ cfg.microgridEnergy (packState (v s) (i s) (it s)))
      (-((i t).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (i t).ofLp)) -
        ((it t).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (it t).ofLp)) +
        ((i t).ofLp ⬝ᵥ (u t).ofLp) - ((v t).ofLp ⬝ᵥ (iL t).ofLp)) t := by
  let x : ℝ → EuclideanSpace ℝ (MicrogridIdx n m) := fun s ↦ packState (v s) (i s) (it s)
  let dx : EuclideanSpace ℝ (MicrogridIdx n m) := (WithLp.equiv 2 (MicrogridIdx n m → ℝ)).symm
    (cfg.stateMat *ᵥ (x t).ofLp + cfg.inputMat *ᵥ (u t).ofLp + cfg.disturbMat *ᵥ (iL t).ofLp)
  have hstate : (x t).ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.stateMat *ᵥ (x t).ofLp)) =
      -((i t).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (i t).ofLp)) -
        ((it t).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (it t).ofLp)) := by
    simpa [x] using cfg.energyMat_mul_stateMat_quadratic (x t)
  have hin : (x t).ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.inputMat *ᵥ (u t).ofLp)) =
      (i t).ofLp ⬝ᵥ (u t).ofLp := by
    rw [cfg.inputMat_mulVec, cfg.energyMat_mulVec_elim, Matrix.mulVec_zero, Matrix.mulVec_zero,
      blk2_inv_mulVec cfg.filterIndMat_mul_filterIndInvMat]
    simp only [x, packState_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  have hdist : (x t).ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.disturbMat *ᵥ (iL t).ofLp)) =
      -((v t).ofLp ⬝ᵥ (iL t).ofLp) := by
    rw [cfg.disturbMat_mulVec, cfg.energyMat_mulVec_elim, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.neg_mulVec, Matrix.mulVec_neg, blk2_inv_mulVec cfg.filterCapMat_mul_filterCapInvMat]
    simp only [x, packState_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply,
      mul_neg, Finset.sum_neg_distrib]
  rw [← show (x t).ofLp ⬝ᵥ (cfg.energyMat *ᵥ dx.ofLp) =
      -((i t).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (i t).ofLp)) -
        ((it t).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (it t).ofLp)) +
        ((i t).ofLp ⬝ᵥ (u t).ofLp) - ((v t).ofLp ⬝ᵥ (iL t).ofLp) from by
    change (x t).ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.stateMat *ᵥ (x t).ofLp +
      cfg.inputMat *ᵥ (u t).ofLp + cfg.disturbMat *ᵥ (iL t).ofLp)) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
      hstate, hin, hdist]; ring]
  exact hasDerivAt_quad_of_isSymm cfg.isSymm_energyMat
    ((isDqTrajectory_iff_stateSpace cfg v i it u iL).mp htraj t)

private lemma dotProduct_blk2_diagonal_nonneg {k : ℕ} {d : Fin k → ℝ} (hd : ∀ a, 0 < d a)
    (z : Fin 2 × Fin k → ℝ) : 0 ≤ z ⬝ᵥ (blk2 (Matrix.diagonal d) *ᵥ z) := by
  rw [blk2_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  rw [show z p * (d p.2 * z p) = d p.2 * (z p) ^ 2 by ring]
  exact mul_nonneg (hd p.2).le (sq_nonneg _)

/-- When both the inverter input `u` and PCC load current `iL` vanish identically, the stored
microgrid energy is antitone (nonincreasing) along every trajectory of `\eqref{dq0_eqn}`. -/
theorem microgridEnergy_antitone_unforced {n m : ℕ} (cfg : MicrogridCircuit n m)
    {v i : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)} {it : ℝ → EuclideanSpace ℝ (Fin 2 × Fin m)}
    (htraj : IsDqTrajectory cfg v i it 0 0) :
    Antitone (fun s ↦ cfg.microgridEnergy (packState (v s) (i s) (it s))) := by
  have h := fun t ↦ hasDerivAt_microgridEnergy cfg htraj t
  refine antitone_of_deriv_nonpos (fun t ↦ (h t).differentiableAt) fun t ↦ ?_
  rw [(h t).deriv]
  have hi : 0 ≤ (i t).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (i t).ofLp) := by
    rw [cfg.filterResMat_def]; exact dotProduct_blk2_diagonal_nonneg cfg.hr (i t).ofLp
  have hit : 0 ≤ (it t).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (it t).ofLp) := by
    rw [cfg.lineResMat_def]; exact dotProduct_blk2_diagonal_nonneg cfg.hrt (it t).ofLp
  simp only [Pi.zero_apply, WithLp.ofLp_zero, dotProduct_zero, add_zero, sub_zero]; linarith

/-! ### 5. Euler discretization, closed-loop Lyapunov contraction, FCS-MPC, and PI loop -/

private lemma quad_euler_step_sub {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (τs : ℝ) (x y : ι → ℝ) :
    (1 / 2 : ℝ) * ((x + τs • y) ⬝ᵥ (M *ᵥ (x + τs • y))) - (1 / 2 : ℝ) * (x ⬝ᵥ (M *ᵥ x)) =
      τs * (x ⬝ᵥ (M *ᵥ y)) + (τs ^ 2 / 2) * (y ⬝ᵥ (M *ᵥ y)) := by
  have hsym : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]; ring

namespace MicrogridCircuit

variable {n m : ℕ} (cfg : MicrogridCircuit n m)

/-- Forward-Euler discrete-time state matrix `A_d = I + τ_s A` (`\eqref{ss_disc}`). -/
noncomputable def discA (τs : ℝ) : Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ :=
  1 + τs • cfg.stateMat
/-- Forward-Euler discrete-time input matrix `B_d = τ_s B` (`\eqref{ss_disc}`). -/
noncomputable def discB (τs : ℝ) : Matrix (MicrogridIdx n m) (Fin 2 × Fin n) ℝ :=
  τs • cfg.inputMat
/-- Forward-Euler discrete-time load-disturbance matrix `E_d = τ_s E` (`\eqref{ss_disc}`). -/
noncomputable def discE (τs : ℝ) : Matrix (MicrogridIdx n m) (Fin 2 × Fin n) ℝ :=
  τs • cfg.disturbMat
/-- Definitional characterization of `MicrogridCircuit.discA`. -/
theorem discA_def (τs : ℝ) : cfg.discA τs = 1 + τs • cfg.stateMat := rfl
/-- Definitional characterization of `MicrogridCircuit.discB`. -/
theorem discB_def (τs : ℝ) : cfg.discB τs = τs • cfg.inputMat := rfl
/-- Definitional characterization of `MicrogridCircuit.discE`. -/
theorem discE_def (τs : ℝ) : cfg.discE τs = τs • cfg.disturbMat := rfl

/-- One-step Euler transition `A_d x + B_d u + E_d i_L` (`\eqref{ss_disc}`). -/
noncomputable def discStep (τs : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : EuclideanSpace ℝ (Fin 2 × Fin n)) : EuclideanSpace ℝ (MicrogridIdx n m) :=
  WithLp.toLp 2 (cfg.discA τs *ᵥ x.ofLp + cfg.discB τs *ᵥ u.ofLp + cfg.discE τs *ᵥ iL.ofLp)
/-- Definitional characterization of `MicrogridCircuit.discStep`. -/
theorem discStep_def (τs : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : EuclideanSpace ℝ (Fin 2 × Fin n)) : cfg.discStep τs x u iL =
      WithLp.toLp 2 (cfg.discA τs *ᵥ x.ofLp + cfg.discB τs *ᵥ u.ofLp + cfg.discE τs *ᵥ iL.ofLp) :=
  rfl

/-- Discrete-time microgrid state rollout via `Dynamics.stateRollout` (`\eqref{ss_disc}`). -/
noncomputable def discTrajectory (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) : ℕ → EuclideanSpace ℝ (MicrogridIdx n m) :=
  Dynamics.stateRollout (fun k x v ↦ cfg.discStep τs x v (iL k)) x₀ u
/-- Definitional characterization of `MicrogridCircuit.discTrajectory`. -/
theorem discTrajectory_def (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) : cfg.discTrajectory τs x₀ u iL =
      Dynamics.stateRollout (fun k x v ↦ cfg.discStep τs x v (iL k)) x₀ u := rfl
/-- At step `0`, `MicrogridCircuit.discTrajectory` equals `x₀`. -/
@[simp, grind =] theorem discTrajectory_zero (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) :
    cfg.discTrajectory τs x₀ u iL 0 = x₀ := Dynamics.stateRollout_zero _ x₀ u
/-- One-step recurrence for `MicrogridCircuit.discTrajectory`. -/
@[simp, grind =] theorem discTrajectory_succ (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) (k : ℕ) : cfg.discTrajectory τs x₀ u iL (k + 1) =
      cfg.discStep τs (cfg.discTrajectory τs x₀ u iL k) (u k) (iL k) :=
  Dynamics.stateRollout_succ _ x₀ u k

/-- Rolled-out discrete-time output `y(k) = C x(k)` via `Dynamics.rolledOutOutput`. -/
noncomputable def discOutput (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) :
    ℕ → EuclideanSpace ℝ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)) :=
  Dynamics.rolledOutOutput (fun _ x _ ↦ WithLp.toLp 2 (cfg.outputMat *ᵥ x.ofLp))
    (fun k x v ↦ cfg.discStep τs x v (iL k)) x₀ u
/-- Definitional characterization of `MicrogridCircuit.discOutput`. -/
theorem discOutput_def (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) : cfg.discOutput τs x₀ u iL =
      Dynamics.rolledOutOutput (fun _ x _ ↦ WithLp.toLp 2 (cfg.outputMat *ᵥ x.ofLp))
        (fun k x v ↦ cfg.discStep τs x v (iL k)) x₀ u := rfl
/-- Evaluation of `MicrogridCircuit.discOutput` at step `k`. -/
@[simp, grind =] theorem discOutput_apply (τs : ℝ) (x₀ : EuclideanSpace ℝ (MicrogridIdx n m))
    (u iL : ℕ → EuclideanSpace ℝ (Fin 2 × Fin n)) (k : ℕ) : cfg.discOutput τs x₀ u iL k =
      WithLp.toLp 2 (cfg.outputMat *ᵥ (cfg.discTrajectory τs x₀ u iL k).ofLp) := rfl

/-- Closed-loop continuous-time generator matrix `A_cl` under linear shunt load `i_Ldq = gL • v_dq`.
-/
noncomputable def closedLoopStateMat (gL : ℝ) : Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ :=
  cfg.stateMat + gL • (cfg.disturbMat *
    Matrix.of fun p ↦ Sum.elim ((1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) p) 0)
/-- Closed-loop discrete-time Euler matrix `A_d,cl = I + τ_s A_cl` under linear shunt load `gL`.
-/
noncomputable def closedLoopDiscMat (gL τs : ℝ) :
    Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ := 1 + τs • cfg.closedLoopStateMat gL
/-- Definitional characterization of `MicrogridCircuit.closedLoopStateMat`. -/
theorem closedLoopStateMat_def (gL : ℝ) :
    cfg.closedLoopStateMat gL = cfg.stateMat + gL • (cfg.disturbMat *
      Matrix.of fun p ↦ Sum.elim ((1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) p) 0) := rfl
/-- Definitional characterization of `MicrogridCircuit.closedLoopDiscMat`. -/
theorem closedLoopDiscMat_def (gL τs : ℝ) :
    cfg.closedLoopDiscMat gL τs = 1 + τs • cfg.closedLoopStateMat gL := rfl

/-- Action of `cfg.closedLoopStateMat gL` equals `cfg.stateMat *ᵥ x + cfg.disturbMat *ᵥ (gL • v)`.
-/
theorem closedLoopStateMat_mulVec (gL : ℝ) (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    cfg.closedLoopStateMat gL *ᵥ x.ofLp =
      cfg.stateMat *ᵥ x.ofLp + cfg.disturbMat *ᵥ (gL • (stateV x).ofLp) := by
  rw [closedLoopStateMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_smul, show (Matrix.of fun p ↦ Sum.elim ((1 : Matrix (Fin 2 × Fin n)
      (Fin 2 × Fin n) ℝ) p) (0 : ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin m)) → ℝ)) *ᵥ x.ofLp =
      (stateV x).ofLp from by
    ext k; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]]

/-- `closedLoopDiscMat cfg gL τs` realizes the Euler step `discStep τs x 0 (gL • stateV x)`. -/
theorem closedLoopDiscMat_mulVec_eq_discStep (gL τs : ℝ)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    WithLp.toLp 2 (cfg.closedLoopDiscMat gL τs *ᵥ x.ofLp) =
      cfg.discStep τs x 0 (gL • stateV x) := by
  ext p; rw [closedLoopDiscMat_def, discStep_def, discA_def, discB_def, discE_def]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    cfg.closedLoopStateMat_mulVec]
  simp [smul_add, add_assoc]

/-- One-step FCS-MPC objective `‖y_ref - C (A_d x + B_d u + E_d i_L)‖²` (eq. (17)). -/
noncomputable def fcsMpcStepCost (τs : ℝ)
    (yRef : EuclideanSpace ℝ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)))
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) (iL u : EuclideanSpace ℝ (Fin 2 × Fin n)) : ℝ :=
  ‖yRef - WithLp.toLp 2 (cfg.outputMat *ᵥ (cfg.discStep τs x u iL).ofLp)‖ ^ 2
/-- Definitional characterization of `MicrogridCircuit.fcsMpcStepCost`. -/
theorem fcsMpcStepCost_def (τs : ℝ) (yRef : EuclideanSpace ℝ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)))
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) (iL u : EuclideanSpace ℝ (Fin 2 × Fin n)) :
    cfg.fcsMpcStepCost τs yRef x iL u =
      ‖yRef - WithLp.toLp 2 (cfg.outputMat *ᵥ (cfg.discStep τs x u iL).ofLp)‖ ^ 2 := rfl
/-- `MicrogridCircuit.fcsMpcStepCost` is everywhere nonnegative. -/
theorem fcsMpcStepCost_nonneg (τs : ℝ)
    (yRef : EuclideanSpace ℝ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)))
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) (iL u : EuclideanSpace ℝ (Fin 2 × Fin n)) :
    0 ≤ cfg.fcsMpcStepCost τs yRef x iL u := sq_nonneg _

/-- PI voltage-control loop current reference
`i_dqref(τ) = i_dq(τ) - ω_g (J ⊗ C_s) v_dq(τ) + K_p (v_ref(τ) - v_dq(τ)) + K_i ∫₀^τ (v_ref - v_dq)`
(eq. (18), lines 310–314). -/
noncomputable def piVoltageRef (Kp Ki : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (v i vRef : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin n) :=
  i τ - WithLp.toLp 2 ((cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v τ).ofLp) +
    WithLp.toLp 2 (Kp *ᵥ (vRef τ - v τ).ofLp) +
    WithLp.toLp 2 (Ki *ᵥ (∫ s in (0 : ℝ)..τ, vRef s - v s).ofLp)
/-- Definitional characterization of `MicrogridCircuit.piVoltageRef`. -/
theorem piVoltageRef_def (Kp Ki : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (v i vRef : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) (τ : ℝ) :
    cfg.piVoltageRef Kp Ki v i vRef τ =
      i τ - WithLp.toLp 2 ((cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v τ).ofLp) +
        WithLp.toLp 2 (Kp *ᵥ (vRef τ - v τ).ofLp) +
        WithLp.toLp 2 (Ki *ᵥ (∫ s in (0 : ℝ)..τ, vRef s - v s).ofLp) := rfl

end MicrogridCircuit

/-- Exact discrete-time one-step stored-energy difference under forward-Euler step `discA τs`. -/
theorem microgridEnergy_discA_sub {n m : ℕ} (cfg : MicrogridCircuit n m) (τs : ℝ)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    cfg.microgridEnergy (WithLp.toLp 2 (cfg.discA τs *ᵥ x.ofLp)) - cfg.microgridEnergy x =
      -τs * ((stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp) +
        (stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp)) +
        (τs ^ 2 / 2) * ((cfg.stateMat *ᵥ x.ofLp) ⬝ᵥ
          (cfg.energyMat *ᵥ (cfg.stateMat *ᵥ x.ofLp))) := by
  have hstep : (WithLp.toLp 2 (cfg.discA τs *ᵥ x.ofLp)).ofLp =
      x.ofLp + τs • (cfg.stateMat *ᵥ x.ofLp) := by
    rw [cfg.discA_def]; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [cfg.microgridEnergy_def, cfg.microgridEnergy_def, hstep,
    quad_euler_step_sub cfg.isSymm_energyMat τs x.ofLp (cfg.stateMat *ᵥ x.ofLp),
    cfg.energyMat_mul_stateMat_quadratic x]; ring

private lemma sum_weighted_sq_le {ι : Type*} [Fintype ι] {w : ι → ℝ} {c : ℝ}
    (hw : ∀ idx, w idx ≤ c) (x : EuclideanSpace ℝ ι) :
    ∑ idx : ι, w idx * x idx ^ 2 ≤ c * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hw idx) (sq_nonneg _)

private lemma sum_weighted_sq_ge {ι : Type*} [Fintype ι] {w : ι → ℝ} {c : ℝ}
    (hw : ∀ idx, c ≤ w idx) (x : EuclideanSpace ℝ ι) :
    c * ‖x‖ ^ 2 ≤ ∑ idx : ι, w idx * x idx ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_right (hw idx) (sq_nonneg _)

private lemma microgridEnergy_bounds_of_bounds {n m : ℕ} (cfg : MicrogridCircuit n m)
    {cmin cmax : ℝ} (hcmax_pos : 0 < cmax)
    (hmin : ∀ idx, cmin ≤ cfg.energyDiagVec idx) (hmax : ∀ idx, cfg.energyDiagVec idx ≤ cmax) :
    (∀ x : EuclideanSpace ℝ (MicrogridIdx n m),
      ((1 / 2 : ℝ) * cmin) * ‖x‖ ^ 2 ≤ cfg.microgridEnergy x ∧
        cfg.microgridEnergy x ≤ ((1 / 2 : ℝ) * cmax) * ‖x‖ ^ 2) ∧
    (∀ x y : EuclideanSpace ℝ (MicrogridIdx n m),
      |cfg.microgridEnergy x - cfg.microgridEnergy y| ≤
        ((1 / 2 : ℝ) * cmax) * (‖x‖ + ‖y‖) * ‖x - y‖) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [cfg.microgridEnergy_eq_sum]; constructor
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum_weighted_sq_ge hmin x) (by norm_num)
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum_weighted_sq_le hmax x) (by norm_num)
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MicrogridIdx n m))
      (fun idx ↦ |x idx - y idx|) (fun idx ↦ |x idx + y idx|)
    rw [show ∑ idx : MicrogridIdx n m, |x idx - y idx| ^ 2 = ‖x - y‖ ^ 2 from by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq_abs]; rfl,
      show ∑ idx : MicrogridIdx n m, |x idx + y idx| ^ 2 = ‖x + y‖ ^ 2 from by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq_abs]; rfl, ← mul_pow] at hcs
    have hcs' := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs
    have hdiff : cfg.microgridEnergy x - cfg.microgridEnergy y = (1 / 2 : ℝ) *
        ∑ idx : MicrogridIdx n m, cfg.energyDiagVec idx * (x idx - y idx) * (x idx + y idx) := by
      rw [cfg.microgridEnergy_eq_sum, cfg.microgridEnergy_eq_sum, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun idx _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum_le : |∑ idx : MicrogridIdx n m,
          cfg.energyDiagVec idx * (x idx - y idx) * (x idx + y idx)| ≤
        cmax * (‖x - y‖ * (‖x‖ + ‖y‖)) := by
      have hsub : ∑ idx : MicrogridIdx n m,
            cfg.energyDiagVec idx * (|x idx - y idx| * |x idx + y idx|) ≤
          cmax * ∑ idx : MicrogridIdx n m, |x idx - y idx| * |x idx + y idx| := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun idx _ ↦
          mul_le_mul_of_nonneg_right (hmax idx) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_congr rfl fun idx _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (cfg.energyDiagVec_pos idx), mul_assoc]).le.trans
        (hsub.trans (mul_le_mul_of_nonneg_left (hcs'.trans
          (mul_le_mul_of_nonneg_left (norm_add_le x y) (norm_nonneg _))) hcmax_pos.le)))
    linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma frobenius_quadratic_energy_bound {n m : ℕ} (cfg : MicrogridCircuit n m)
    (A : Matrix (MicrogridIdx n m) (MicrogridIdx n m) ℝ) {cmax : ℝ}
    (hcmax : ∀ idx, cfg.energyDiagVec idx ≤ cmax) (hcmax_nonneg : 0 ≤ cmax)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) : (A *ᵥ x.ofLp) ⬝ᵥ (cfg.energyMat *ᵥ (A *ᵥ x.ofLp)) ≤
      (cmax * ∑ p : MicrogridIdx n m, ∑ q : MicrogridIdx n m, A p q ^ 2) * ‖x‖ ^ 2 := by
  let y := WithLp.toLp 2 (A *ᵥ x.ofLp)
  have h1 : y.ofLp ⬝ᵥ (cfg.energyMat *ᵥ y.ofLp) =
      ∑ p : MicrogridIdx n m, cfg.energyDiagVec p * y p ^ 2 := by
    rw [cfg.energyMat_eq_diagonal_aux]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun p _ ↦ by
      change y p * (cfg.energyDiagVec p * y p) = cfg.energyDiagVec p * y p ^ 2; ring
  have h3 : ‖y‖ ^ 2 ≤ (∑ p : MicrogridIdx n m, ∑ q : MicrogridIdx n m, A p q ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]; refine Finset.sum_le_sum fun p _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MicrogridIdx n m))
      (fun q ↦ A p q) (fun q ↦ x q)
    have hyp : y p = ∑ q : MicrogridIdx n m, A p q * x q := by simp [y, Matrix.mulVec, dotProduct]
    rwa [← hyp, ← EuclideanSpace.real_norm_sq_eq x] at hcs
  rw [h1]; refine (sum_weighted_sq_le hcmax y).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hcmax_nonneg

private lemma energyDiag_extrema {n m : ℕ} (cfg : MicrogridCircuit n m)
    (hne : Nonempty (MicrogridIdx n m)) : ∃ cmin cmax : ℝ, 0 < cmin ∧ 0 < cmax ∧
      (∀ idx, cmin ≤ cfg.energyDiagVec idx) ∧ (∀ idx, cfg.energyDiagVec idx ≤ cmax) := by
  have huniv : (Finset.univ : Finset (MicrogridIdx n m)).Nonempty := Finset.univ_nonempty
  obtain ⟨idx₀⟩ := hne
  refine ⟨Finset.univ.inf' huniv cfg.energyDiagVec, Finset.univ.sup' huniv cfg.energyDiagVec,
    (Finset.lt_inf'_iff huniv).mpr fun idx _ ↦ cfg.energyDiagVec_pos idx,
    (cfg.energyDiagVec_pos idx₀).trans_le (Finset.le_sup' cfg.energyDiagVec (Finset.mem_univ idx₀)),
    fun idx ↦ Finset.inf'_le cfg.energyDiagVec (Finset.mem_univ idx),
    fun idx ↦ Finset.le_sup' cfg.energyDiagVec (Finset.mem_univ idx)⟩

private lemma closedLoop_energy_linear_term {n m : ℕ} (cfg : MicrogridCircuit n m) (gL : ℝ)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) :
    x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.closedLoopStateMat gL *ᵥ x.ofLp)) =
      -(gL * ((stateV x).ofLp ⬝ᵥ (stateV x).ofLp) +
        (stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp) +
        (stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp)) := by
  have hdist_cl : x.ofLp ⬝ᵥ (cfg.energyMat *ᵥ (cfg.disturbMat *ᵥ (gL • (stateV x).ofLp))) =
      -(gL * ((stateV x).ofLp ⬝ᵥ (stateV x).ofLp)) := by
    rw [cfg.disturbMat_mulVec, cfg.energyMat_mulVec_elim, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.neg_mulVec, Matrix.mulVec_neg, blk2_inv_mulVec cfg.filterCapMat_mul_filterCapInvMat,
      ← packState_stateV_stateI_stateIt x, packState_def]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      mul_neg, Finset.sum_neg_distrib]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      change x (Sum.inl k) * (gL * x (Sum.inl k)) = gL * (x (Sum.inl k) * x (Sum.inl k)); ring
  rw [cfg.closedLoopStateMat_mulVec gL x, Matrix.mulVec_add, dotProduct_add,
    cfg.energyMat_mul_stateMat_quadratic x, hdist_cl]; ring

private lemma diss_quad_eq_sum {n m : ℕ} (cfg : MicrogridCircuit n m) (gL : ℝ)
    (x : EuclideanSpace ℝ (MicrogridIdx n m)) : gL * ((stateV x).ofLp ⬝ᵥ (stateV x).ofLp) +
        (stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp) +
        (stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp) =
      ∑ idx : MicrogridIdx n m, Sum.elim (fun _ ↦ gL)
        (Sum.elim (fun k ↦ cfg.r k.2) (fun k ↦ cfg.rt k.2)) idx * x idx ^ 2 := by
  simp only [MicrogridCircuit.filterResMat_def, MicrogridCircuit.lineResMat_def, blk2_diagonal,
    dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum, add_assoc]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by
      change gL * (x (Sum.inl k) * x (Sum.inl k)) = gL * x (Sum.inl k) ^ 2; ring
  · congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        change x (Sum.inr (Sum.inl k)) * (cfg.r k.2 * x (Sum.inr (Sum.inl k))) =
          cfg.r k.2 * x (Sum.inr (Sum.inl k)) ^ 2; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by
        change x (Sum.inr (Sum.inr k)) * (cfg.rt k.2 * x (Sum.inr (Sum.inr k))) =
          cfg.rt k.2 * x (Sum.inr (Sum.inr k)) ^ 2; ring

/-- Quadratic upper and lower energy bounds and Lipschitz difference inequality (`\eqref{eqn:V}`)
for `MicrogridCircuit.microgridEnergy`. -/
theorem microgridEnergy_bounds {n m : ℕ} (cfg : MicrogridCircuit n m) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      (∀ x : EuclideanSpace ℝ (MicrogridIdx n m),
        α₁ * ‖x‖ ^ 2 ≤ cfg.microgridEnergy x ∧ cfg.microgridEnergy x ≤ α₂ * ‖x‖ ^ 2) ∧
      (∀ x y : EuclideanSpace ℝ (MicrogridIdx n m),
        |cfg.microgridEnergy x - cfg.microgridEnergy y| ≤ α₂ * (‖x‖ + ‖y‖) * ‖x - y‖) := by
  by_cases hne : Nonempty (MicrogridIdx n m)
  · obtain ⟨cmin, cmax, _, hcmax_pos, hmin, hmax⟩ := energyDiag_extrema cfg hne
    obtain ⟨hb, hlip⟩ := microgridEnergy_bounds_of_bounds cfg hcmax_pos hmin hmax
    exact ⟨(1 / 2 : ℝ) * cmin, (1 / 2 : ℝ) * cmax, by positivity, by positivity, hb, hlip⟩
  · have : IsEmpty (MicrogridIdx n m) := not_nonempty_iff.mp hne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hx : x = 0 := Subsingleton.elim _ _; simp [hx]
    · have hx : x = 0 := Subsingleton.elim _ _
      have hy : y = 0 := Subsingleton.elim _ _; simp [hx, hy]

/-- Under any strictly positive PCC shunt load conductance `gL > 0` (`i_{Ldq} = gL • v_dq`),
for every sufficiently small Euler sampling step `0 < τ_s < τ_s₀`, the closed-loop discretized
matrix `closedLoopDiscMat cfg gL τs` satisfies all discrete-time quadratic Lyapunov inequalities
with explicit positive constants `α₁, α₂, α₃, α₄ > 0` and `α₃ / α₁ < 2`. -/
theorem exists_small_ts_lyapunov_of_dissipative_load {n m : ℕ} (cfg : MicrogridCircuit n m)
    {gL : ℝ} (hgL : 0 < gL) :
    ∃ τs₀ > 0, ∀ {τs : ℝ}, 0 < τs → τs < τs₀ →
      ∃ α₁ α₂ α₃ α₄ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < α₄ ∧ α₃ / α₁ < 2 ∧
        (∀ x : EuclideanSpace ℝ (MicrogridIdx n m),
          α₁ * ‖x‖ ^ 2 ≤ cfg.microgridEnergy x ∧ cfg.microgridEnergy x ≤ α₂ * ‖x‖ ^ 2) ∧
        (∀ x : EuclideanSpace ℝ (MicrogridIdx n m),
          cfg.microgridEnergy (WithLp.toLp 2 (cfg.closedLoopDiscMat gL τs *ᵥ x.ofLp)) -
            cfg.microgridEnergy x ≤ -α₃ * ‖x‖ ^ 2) ∧
        (∀ x y : EuclideanSpace ℝ (MicrogridIdx n m),
          |cfg.microgridEnergy x - cfg.microgridEnergy y| ≤ α₄ * (‖x‖ + ‖y‖) * ‖x - y‖) := by
  by_cases hne : Nonempty (MicrogridIdx n m)
  · obtain ⟨cmin, cmax, hcmin_pos, hcmax_pos, hmin, hmax⟩ := energyDiag_extrema cfg hne
    have huniv : (Finset.univ : Finset (MicrogridIdx n m)).Nonempty := Finset.univ_nonempty
    let dissVec : MicrogridIdx n m → ℝ :=
      Sum.elim (fun _ ↦ gL) (Sum.elim (fun k ↦ cfg.r k.2) (fun k ↦ cfg.rt k.2))
    let cdiss := Finset.univ.inf' huniv dissVec
    have hcdiss_pos : 0 < cdiss := (Finset.lt_inf'_iff huniv).mpr fun idx _ ↦ by
      rcases idx with k | k | k; exacts [hgL, cfg.hr k.2, cfg.hrt k.2]
    let Acl := cfg.closedLoopStateMat gL
    let Mquad : ℝ := cmax * (∑ p : MicrogridIdx n m, ∑ q : MicrogridIdx n m, Acl p q ^ 2) + 1
    have hMquad_pos : 0 < Mquad := by positivity
    let α₁ : ℝ := (1 / 2 : ℝ) * cmin; let α₂ : ℝ := (1 / 2 : ℝ) * cmax
    have hα₁_pos : 0 < α₁ := by positivity
    have hα₂_pos : 0 < α₂ := by positivity
    refine ⟨min (cdiss / Mquad) (α₁ / cdiss),
      lt_min (div_pos hcdiss_pos hMquad_pos) (div_pos hα₁_pos hcdiss_pos),
      fun {τs} hτs_pos hτs_lt ↦ ?_⟩
    let α₃ : ℝ := τs * (cdiss - (τs / 2) * Mquad)
    have hα₃_pos : 0 < α₃ := mul_pos hτs_pos (by
      have : τs * Mquad < cdiss := (lt_div_iff₀ hMquad_pos).mp (hτs_lt.trans_le (min_le_left _ _))
      nlinarith)
    have hratio : α₃ / α₁ < 2 := by
      have h2 : τs * cdiss < α₁ := (lt_div_iff₀ hcdiss_pos).mp (hτs_lt.trans_le (min_le_right _ _))
      have hle : α₃ ≤ τs * cdiss :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hτs_pos.le
      rw [div_lt_iff₀ hα₁_pos]; linarith
    obtain ⟨hα₁₂, hα_lip⟩ := microgridEnergy_bounds_of_bounds cfg hcmax_pos hmin hmax
    refine ⟨α₁, α₂, α₃, α₂, hα₁_pos, hα₂_pos, hα₃_pos, hα₂_pos, hratio, hα₁₂, fun x ↦ ?_, hα_lip⟩
    have hstep : (WithLp.toLp 2 (cfg.closedLoopDiscMat gL τs *ᵥ x.ofLp)).ofLp =
        x.ofLp + τs • (Acl *ᵥ x.ofLp) := by
      rw [cfg.closedLoopDiscMat_def]; simp [Acl, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hdiss_lb : cdiss * ‖x‖ ^ 2 ≤ gL * ((stateV x).ofLp ⬝ᵥ (stateV x).ofLp) +
        (stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp) +
        (stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp) := by
      rw [diss_quad_eq_sum cfg gL x]
      exact sum_weighted_sq_ge (fun idx ↦ Finset.inf'_le dissVec (Finset.mem_univ idx)) x
    have hupper : (Acl *ᵥ x.ofLp) ⬝ᵥ (cfg.energyMat *ᵥ (Acl *ᵥ x.ofLp)) ≤ Mquad * ‖x‖ ^ 2 :=
      (frobenius_quadratic_energy_bound cfg Acl hmax hcmax_pos.le x).trans
        (mul_le_mul_of_nonneg_right (by dsimp [Mquad]; linarith) (sq_nonneg _))
    rw [cfg.microgridEnergy_def, cfg.microgridEnergy_def, hstep,
      quad_euler_step_sub cfg.isSymm_energyMat τs x.ofLp (Acl *ᵥ x.ofLp),
      closedLoop_energy_linear_term cfg gL x]
    have h_a : τs * (-(gL * ((stateV x).ofLp ⬝ᵥ (stateV x).ofLp) +
        (stateI x).ofLp ⬝ᵥ (blk2 cfg.filterResMat *ᵥ (stateI x).ofLp) +
        (stateIt x).ofLp ⬝ᵥ (blk2 cfg.lineResMat *ᵥ (stateIt x).ofLp))) ≤
        -τs * (cdiss * ‖x‖ ^ 2) := by nlinarith
    linarith [add_le_add h_a (mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ τs ^ 2 / 2)),
      show -τs * (cdiss * ‖x‖ ^ 2) + (τs ^ 2 / 2) * (Mquad * ‖x‖ ^ 2) = -α₃ * ‖x‖ ^ 2 from by
        dsimp [α₃]; ring]
  · have : IsEmpty (MicrogridIdx n m) := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun {τs} _ _ ↦ ⟨1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      zero_lt_one, by norm_num, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
    · have hx : x = 0 := Subsingleton.elim _ _; simp [hx]
    · have hx : x = 0 := Subsingleton.elim _ _
      have hy : WithLp.toLp 2 (cfg.closedLoopDiscMat gL τs *ᵥ x.ofLp) = 0 := Subsingleton.elim _ _
      simp [hx]
    · have hx : x = 0 := Subsingleton.elim _ _
      have hy : y = 0 := Subsingleton.elim _ _; simp [hx, hy]

section
variable {n m : ℕ} (cfg : MicrogridCircuit n m) (τs : ℝ)
  (yRef : EuclideanSpace ℝ ((Fin 2 × Fin n) ⊕ (Fin 2 × Fin n)))
  (x : EuclideanSpace ℝ (MicrogridIdx n m)) (iL : EuclideanSpace ℝ (Fin 2 × Fin n)) (Vdc : ℝ)

/-- Existence of a global minimizer `u* ∈ multiInverterSwitchingSet n Vdc` for the one-step
FCS-MPC optimization problem (eq. (17)). -/
theorem exists_fcsMpc_minimizer :
    ∃ uStar ∈ multiInverterSwitchingSet n Vdc, ∀ u ∈ multiInverterSwitchingSet n Vdc,
      cfg.fcsMpcStepCost τs yRef x iL uStar ≤ cfg.fcsMpcStepCost τs yRef x iL u :=
  (multiInverterSwitchingSet n Vdc).exists_min_image
    (fun u ↦ cfg.fcsMpcStepCost τs yRef x iL u) (multiInverterSwitchingSet_nonempty n Vdc)

/-- Optimal one-step FCS-MPC switching input selected from `multiInverterSwitchingSet`
(eq. (17)). -/
noncomputable def fcsMpcControl : EuclideanSpace ℝ (Fin 2 × Fin n) :=
  Classical.choose (exists_fcsMpc_minimizer cfg τs yRef x iL Vdc)
/-- Specification of `fcsMpcControl`: feasibility and optimality for `fcsMpcStepCost`. -/
theorem fcsMpcControl_spec :
    fcsMpcControl cfg τs yRef x iL Vdc ∈ multiInverterSwitchingSet n Vdc ∧
      ∀ u ∈ multiInverterSwitchingSet n Vdc,
        cfg.fcsMpcStepCost τs yRef x iL (fcsMpcControl cfg τs yRef x iL Vdc) ≤
          cfg.fcsMpcStepCost τs yRef x iL u :=
  Classical.choose_spec (exists_fcsMpc_minimizer cfg τs yRef x iL Vdc)
/-- `fcsMpcControl` always lies in `multiInverterSwitchingSet n Vdc`. -/
theorem fcsMpcControl_mem : fcsMpcControl cfg τs yRef x iL Vdc ∈ multiInverterSwitchingSet n Vdc :=
  (fcsMpcControl_spec cfg τs yRef x iL Vdc).1
/-- `fcsMpcControl` achieves cost at most any candidate in
`multiInverterSwitchingSet n Vdc`. -/
theorem fcsMpcControl_le {u : EuclideanSpace ℝ (Fin 2 × Fin n)}
    (hu : u ∈ multiInverterSwitchingSet n Vdc) :
    cfg.fcsMpcStepCost τs yRef x iL (fcsMpcControl cfg τs yRef x iL Vdc) ≤
      cfg.fcsMpcStepCost τs yRef x iL u :=
  (fcsMpcControl_spec cfg τs yRef x iL Vdc).2 u hu
end

/-- At initial time `τ = 0`, the integral term in `MicrogridCircuit.piVoltageRef` vanishes. -/
theorem piVoltageRef_at_zero {n m : ℕ} (cfg : MicrogridCircuit n m)
    (Kp Ki : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (v i vRef : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) : cfg.piVoltageRef Kp Ki v i vRef 0 =
      i 0 - WithLp.toLp 2 ((cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v 0).ofLp) +
        WithLp.toLp 2 (Kp *ᵥ (vRef 0 - v 0).ofLp) := by
  rw [cfg.piVoltageRef_def, intervalIntegral.integral_same,
    show WithLp.toLp 2 (Ki *ᵥ (0 : EuclideanSpace ℝ (Fin 2 × Fin n)).ofLp) = 0 by ext k; simp,
    add_zero]

/-- Along exact voltage tracking `v = vRef` on `Set.uIcc 0 τ`, both proportional and integral error
terms vanish, leaving the feedforward `i τ - ω_g (J ⊗ C_s) v τ`. -/
theorem piVoltageRef_of_eq_ref {n m : ℕ} (cfg : MicrogridCircuit n m)
    (Kp Ki : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ)
    (v i vRef : ℝ → EuclideanSpace ℝ (Fin 2 × Fin n)) {τ : ℝ}
    (heq : ∀ s ∈ Set.uIcc (0 : ℝ) τ, v s = vRef s) : cfg.piVoltageRef Kp Ki v i vRef τ =
      i τ - WithLp.toLp 2 ((cfg.ωg • jKron cfg.filterCapMat) *ᵥ (v τ).ofLp) := by
  have hτ : v τ = vRef τ := heq τ Set.right_mem_uIcc
  have hint : (∫ s in (0 : ℝ)..τ, vRef s - v s) = 0 := by
    rw [intervalIntegral.integral_congr fun s hs ↦ by rw [heq s hs, sub_self],
      intervalIntegral.integral_zero]
  rw [cfg.piVoltageRef_def, hτ, sub_self, hint,
    show WithLp.toLp 2 (Kp *ᵥ (0 : EuclideanSpace ℝ (Fin 2 × Fin n)).ofLp) = 0 by ext k; simp,
    show WithLp.toLp 2 (Ki *ᵥ (0 : EuclideanSpace ℝ (Fin 2 × Fin n)).ofLp) = 0 by ext k; simp,
    add_zero, add_zero]

/-! ### 6. Concrete 3-IBR, 2-line paper circuit witness (Section 5) -/

/-- Three-IBR, two-line path topology from Section V (`n = 3`, `m = 2`) with line 0 from IBR 0
to IBR 1 and line 1 from IBR 1 to IBR 2. -/
def threeIbrGraph : MicrogridGraph 3 2 where
  src := ![0, 1]; tgt := ![1, 2]; src_ne_tgt e := by fin_cases e <;> decide

/-- Verification that `threeIbrGraph.incidenceMat` matches the Section V matrix
`[[1, 0], [-1, 1], [0, -1]]`. -/
theorem threeIbrGraph_incidenceMat :
    threeIbrGraph.incidenceMat 0 0 = 1 ∧ threeIbrGraph.incidenceMat 0 1 = 0 ∧
    threeIbrGraph.incidenceMat 1 0 = -1 ∧ threeIbrGraph.incidenceMat 1 1 = 1 ∧
    threeIbrGraph.incidenceMat 2 0 = 0 ∧ threeIbrGraph.incidenceMat 2 1 = -1 := by
  simp [threeIbrGraph, MicrogridGraph.incidenceMat_apply]

/-- Concrete 3-IBR, 2-line microgrid circuit with Table 1 parameters (`r = 0.2 Ω`, `l = 3.5 mH`,
`c = 50 μF`, `r_t = 0.2 Ω`, `l_t = 0.3 mH`, `ω_g = 100π rad/s`). -/
noncomputable def threeIbrCircuit : MicrogridCircuit 3 2 where
  graph := threeIbrGraph
  r := fun _ ↦ 0.2; l := fun _ ↦ 0.0035; c := fun _ ↦ 0.00005
  rt := fun _ ↦ 0.2; lt := fun _ ↦ 0.0003; ωg := 100 * Real.pi
  hr := fun _ ↦ (by norm_num); hl := fun _ ↦ (by norm_num); hc := fun _ ↦ (by norm_num)
  hrt := fun _ ↦ (by norm_num); hlt := fun _ ↦ (by norm_num)

/-- Equal active power sharing `P i = Ptot / 3` on the Section V three-IBR benchmark with Table 1
droop gains `m_{p1} = m_{p2} = m_{p3} = 6 × 10⁻⁵ rad/s/W` under steady-state frequency
synchronization. -/
theorem threeIbrCircuit_equal_droop_sharing {P : Fin 3 → ℝ} {Ptot : ℝ}
    (hsync : ∀ i j : Fin 3,
      droopFrequency threeIbrCircuit.ωg (6e-5) (P i) =
        droopFrequency threeIbrCircuit.ωg (6e-5) (P j))
    (hsum : ∑ i : Fin 3, P i = Ptot) (i : Fin 3) :
    P i = Ptot / 3 := by
  have h := activePower_eq_of_equal_droop (n := 3) (mp := fun _ : Fin 3 ↦ (6e-5 : ℝ))
    (by norm_num : (0 : ℝ) < 6e-5) (fun _ ↦ rfl)
    (fun a b ↦ droop_mul_activePower_eq_of_freq_sync threeIbrCircuit.ωg
      (fun _ : Fin 3 ↦ (6e-5 : ℝ)) P (hsync a b))
    hsum (by simp) i
  norm_num at h
  exact h

/-- Three-IBR switching quantization bound for Table 1 DC source voltage `V_{dc} = 600 V`: every
reference vector `u : EuclideanSpace ℝ (Fin 2 × Fin 3)` whose per-inverter slices lie inside the
inscribed disk `‖inverterSlice u i‖ ≤ 600 / √3` admits a discrete switching vector in
`multiInverterSwitchingSet 3 600` within Euclidean distance `400`. -/
theorem threeIbr_multiSwitchingVec_quantization
    {u : EuclideanSpace ℝ (Fin 2 × Fin 3)}
    (hu : ∀ i : Fin 3, ‖inverterSlice u i‖ ≤ 600 / Real.sqrt 3) :
    ∃ ui ∈ multiInverterSwitchingSet 3 600, ‖u - ui‖ ≤ 400 := by
  obtain ⟨ui, hui, hle⟩ :=
    exists_multiSwitchingVec_dist_le_of_slice_norm_le (by norm_num : (0 : ℝ) ≤ 600) u hu
  refine ⟨ui, hui, hle.trans_eq ?_⟩
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  push_cast
  field_simp [hpos.ne']
  ring

end Papers.arxiv_2407_07281
