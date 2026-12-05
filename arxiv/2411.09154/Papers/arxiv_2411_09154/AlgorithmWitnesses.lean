module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.PassiveAlgorithmWitnesses
public import TauCeti.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rank-Two Passive SROCR and Two-Stage Alternating Step Witnesses (`Algorithm 3`)

Concrete non-degenerate multi-antenna ($N = 2$), multi-element ($M = 2$), multi-user ($K = 2$),
clutter-scatterer ($I = 1$) witnesses verifying a passive SROCR transition (`Alg2Step`) starting
from a genuinely rank-2 self-feasible semidefinite iterate (`witnessAlg2StateRelaxed`), an outer
two-stage alternating transition (`TwoStageStep`) strictly increasing sensing SINR
($\omega = 288 < 1360 + 960\sqrt{2}$), its stationary step at `witnessTwoStageState1`, and an
explicit non-vacuous infinite trajectory witness for the outer two-stage convergence theorems
(`twoStage_tendsto_ciSup`, `twoStage_rankOne_tendsto_ciSup`, `exists_nat_twoStageConverged`) for
`arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.witnessAlg2StateRelaxed`,
  `Papers.arxiv_2411_09154.witness_alg2Step_from_rankTwo`: concrete passive SROCR transition
  (`Alg2Step`) from a genuinely rank-2 SDP iterate in `pb2SubproblemSet` recovering the optimal
  rank-1 STAR-RIS state `witnessAlg2State1`.
- `Papers.arxiv_2411_09154.witnessTwoStageState0`,
  `Papers.arxiv_2411_09154.witnessTwoStageState1`,
  `Papers.arxiv_2411_09154.witness_twoStageStep`,
  `Papers.arxiv_2411_09154.witness_twoStageStep_sinr`,
  `Papers.arxiv_2411_09154.witness_twoStageStep_self`,
  `Papers.arxiv_2411_09154.witness_twoStage_seq_converges`: concrete two-stage alternating step
  (`TwoStageStep`) strictly increasing sensing SINR ($\omega = 288 < 1360 + 960\sqrt{2}$),
  stationary self-transition at `witnessTwoStageState1`, and infinite trajectory witness
  instantiating global monotone convergence, rank-one precoder lifting, and finite-step
  $\varepsilon$-termination.

## Source correspondence

- Algorithms 2–3 (`\label{alg:pa2}`,
  `TCCN-double_column.tex:1312-1346, 1369-1386`) and Section III-D convergence analysis
  `(38)`–`(39)` (`TCCN-double_column.tex:1444-1483`): `witnessAlg2StateRelaxed`,
  `witness_alg2Step_from_rankTwo`, `witnessTwoStageState0`, `witnessTwoStageState1`,
  `witness_twoStageStep`, `witness_twoStageStep_sinr`, `witness_twoStageStep_self`,
  `witness_twoStage_seq_converges`.

## Source notes

None in this module (Section III-D monotonicity reversal is isolated in `PassiveErrata.lean`).
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section AlgorithmWitnesses

private lemma sum_fin21 {α : Type*} [AddCommMonoid α] (f : Fin (2 + 1) → α) :
    (∑ i, f i) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma vecMulVec_star_mulVec {n : Type*} [Fintype n] (a b c : n → ℂ) :
    Matrix.vecMulVec a (star b) *ᵥ c = (star b ⬝ᵥ c) • a := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private noncomputable def witnessPhiA : StarRisElements 2 where
  betaT := ![0, 0]
  betaR := ![1, 1]
  thetaT := ![0, 0]
  thetaR := ![0, 0]

private lemma witnessPhiA_energyConserving : witnessPhiA.EnergyConserving := by
  rw [StarRisElements.energyConserving_iff]
  intro m
  fin_cases m <;>
    refine ⟨by norm_num [witnessPhiA], by norm_num [witnessPhiA], by norm_num [witnessPhiA],
      by norm_num [witnessPhiA], by positivity, by norm_num [witnessPhiA], by positivity⟩

private lemma witnessPhiA_effGt0 :
    effectiveGtChannel witnessNetwork witnessPhiA 0 =
      ![1 + (Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)] := by
  ext n; fin_cases n <;>
    simp [witnessNetwork_def, witnessPhiA, Matrix.mulVec, dotProduct]

private lemma witnessPhiA_effGt1 :
    effectiveGtChannel witnessNetwork witnessPhiA 1 =
      ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] := by
  ext n; fin_cases n <;>
    simp [witnessNetwork_def, witnessPhiA, Matrix.mulVec, dotProduct]

private lemma witnessPhiA_feasiblePA :
    FeasiblePA witnessNetwork witnessPhiA witnessOptPrec := by
  rw [feasiblePA_iff, sum_le_minCommonRate_iff]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by fin_cases k <;> norm_num [witnessOptPrec_def],
    witnessPhiA_energyConserving⟩
  · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
    simp [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two]
    norm_num
  · fin_cases k
    · dsimp
      have hs_ge : (3 : ℝ) ≤ 1 + 2 * Real.sqrt 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [commonRate_apply, witnessPhiA_effGt0]
      dsimp only
      have hdotC : Complex.normSq
          (star ![1 + (Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.wC) =
          (121 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 := by
        simp only [witnessOptPrec_def, dotProduct, Pi.star_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
          map_add, map_one]
        have hre : ((1 + (Real.sqrt 2 : ℂ)) * (11 / 5 : ℂ) +
            (Real.sqrt 2 : ℂ) * (11 / 5 : ℂ)) =
            (((11 / 5 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hre, Complex.normSq_ofReal]
        ring
      have hdotP : (∑ i : Fin 2, Complex.normSq
          (star ![1 + (Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.wP i)) =
          (4 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 := by
        simp only [witnessOptPrec_def, dotProduct, Pi.star_apply, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
          map_add, map_one]
        have h0 : ((1 + (Real.sqrt 2 : ℂ)) * (6 / 25 : ℂ) +
            (Real.sqrt 2 : ℂ) * (6 / 25 : ℂ)) =
            (((6 / 25 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
          push_cast; ring
        have h1 : ((1 + (Real.sqrt 2 : ℂ)) * (8 / 25 : ℂ) +
            (Real.sqrt 2 : ℂ) * (8 / 25 : ℂ)) =
            (((8 / 25 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h0, h1, Complex.normSq_ofReal, Complex.normSq_ofReal]
        ring
      have h0_eq : star ![1 + (Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.w0 = 0 := by
        simp [witnessOptPrec_def]
      rw [hdotC, hdotP, h0_eq]
      simp only [witnessOptPrec_def, witnessNetwork_def, Complex.normSq_zero, add_zero,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      nth_rw 1 [show (1 : ℝ) = Real.logb 2 2 by simp]
      refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
      have hden_pos : 0 < (4 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 + 1 := by positivity
      rw [show (2 : ℝ) ≤ 1 + (121 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 /
          ((4 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 + 1) ↔
          1 ≤ (121 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 /
            ((4 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 + 1) by constructor <;> intro h <;> linarith]
      rw [one_le_div hden_pos]
      nlinarith
    · dsimp
      rw [show (∑ j : Fin 2, witnessOptPrec.c j) = 1 by
        simp [witnessOptPrec_def, Fin.sum_univ_two]; norm_num]
      exact witnessOptPrec_commonRate_sqrt2 witnessPhiA_effGt1
  · have hpr : 0 ≤ privateRate witnessNetwork witnessPhiA witnessOptPrec k :=
      privateRate_nonneg witnessNetwork witnessPhiA witnessOptPrec k
        (by fin_cases k <;> norm_num [witnessNetwork_def])
    fin_cases k <;> simp only [witnessOptPrec_def, witnessNetwork_def] at hpr ⊢ <;>
      norm_num at hpr ⊢ <;> linarith

/-- Non-degenerate rank-2 relaxed SDP state (`τ = 0, δ = 0`) formed as the midpoint convex
combination of the feasible rank-one STAR-RIS configurations `witnessOptPhi` and
`witnessPhiA`. -/
noncomputable def witnessAlg2StateRelaxed :
    Alg2State witnessNetwork witnessOptPrec.toSdrPrecoders where
  Vt := (1 / 2 : ℝ) • starRisTransMat witnessOptPhi +
    (1 / 2 : ℝ) • starRisTransMat witnessPhiA
  Vr := (1 / 2 : ℝ) • starRisReflMat witnessOptPhi +
    (1 / 2 : ℝ) • starRisReflMat witnessPhiA
  vt_posSemidef := ((posSemidef_starRisTransMat witnessOptPhi).smul (by norm_num)).add
    ((posSemidef_starRisTransMat witnessPhiA).smul (by norm_num))
  vr_posSemidef := ((posSemidef_starRisReflMat witnessOptPhi).smul (by norm_num)).add
    ((posSemidef_starRisReflMat witnessPhiA).smul (by norm_num))
  vt_last := by
    simp only [Matrix.add_apply, Matrix.smul_apply, starRisTransMat_apply,
      starRisTransVec_last, star_one, mul_one, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    norm_num
  vr_last := by
    simp only [Matrix.add_apply, Matrix.smul_apply, starRisReflMat_apply,
      starRisReflVec_last, star_one, mul_one, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    norm_num
  tauT := 0
  tauR := 0
  deltaT := 0
  deltaR := 0

private lemma witnessAlg2StateRelaxed_def :
    witnessAlg2StateRelaxed.Vt =
        (1 / 2 : ℝ) • starRisTransMat witnessOptPhi +
          (1 / 2 : ℝ) • starRisTransMat witnessPhiA ∧
      witnessAlg2StateRelaxed.Vr =
        (1 / 2 : ℝ) • starRisReflMat witnessOptPhi +
          (1 / 2 : ℝ) • starRisReflMat witnessPhiA ∧
      witnessAlg2StateRelaxed.tauT = 0 ∧
      witnessAlg2StateRelaxed.tauR = 0 ∧
      witnessAlg2StateRelaxed.deltaT = 0 ∧
      witnessAlg2StateRelaxed.deltaR = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma trace_re_midpoint {n : Type*} [Fintype n] (A V1 V2 : Matrix n n ℂ) :
    ((A * ((1 / 2 : ℝ) • V1 + (1 / 2 : ℝ) • V2)).trace).re =
      (1 / 2 : ℝ) * (A * V1).trace.re + (1 / 2 : ℝ) * (A * V2).trace.re := by
  have h1 : (1 / 2 : ℝ) • V1 = (1 / 2 : ℂ) • V1 := by
    ext i j; simp [Complex.real_smul]
  have h2 : (1 / 2 : ℝ) • V2 = (1 / 2 : ℂ) • V2 := by
    ext i j; simp [Complex.real_smul]
  rw [h1, h2, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private lemma witnessAlg2StateRelaxed_vt_rank : witnessAlg2StateRelaxed.Vt.rank = 2 := by
  have hle : witnessAlg2StateRelaxed.Vt.rank ≤ 2 := by
    rw [witnessAlg2StateRelaxed_def.1]
    have ha := Matrix.rank_add_le ((1 / 2 : ℝ) • starRisTransMat witnessOptPhi)
      ((1 / 2 : ℝ) • starRisTransMat witnessPhiA)
    have hsm1 : (1 / 2 : ℝ) • starRisTransMat witnessOptPhi =
        (1 / 2 : ℂ) • starRisTransMat witnessOptPhi := by
      ext i j; simp [Complex.real_smul]
    have hsm2 : (1 / 2 : ℝ) • starRisTransMat witnessPhiA =
        (1 / 2 : ℂ) • starRisTransMat witnessPhiA := by
      ext i j; simp [Complex.real_smul]
    have h1 : ((1 / 2 : ℝ) • starRisTransMat witnessOptPhi).rank = 1 := by
      rw [hsm1]
      exact (Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num))).trans (rank_starRisTransMat witnessOptPhi)
    have h2 : ((1 / 2 : ℝ) • starRisTransMat witnessPhiA).rank = 1 := by
      rw [hsm2]
      exact (Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num))).trans (rank_starRisTransMat witnessPhiA)
    omega
  have hge : 2 ≤ witnessAlg2StateRelaxed.Vt.rank := by
    let r : Fin 2 → Fin 3 := ![0, 2]
    have hsub := Matrix.rank_submatrix_le witnessAlg2StateRelaxed.Vt r r
    have hdet : (witnessAlg2StateRelaxed.Vt.submatrix r r).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, r, Matrix.cons_val_zero, Matrix.cons_val_one,
        witnessAlg2StateRelaxed_def.1, Matrix.add_apply, Matrix.smul_apply, starRisTransMat_apply,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      simp only [show (0 : Fin 3) = Fin.castSucc 0 from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl, starRisTransVec_castSucc, starRisTransVec_last,
        StarRisElements.transDiag_apply, witnessOptPhi_def, witnessPhiA]
      norm_num
    have hunit : IsUnit (witnessAlg2StateRelaxed.Vt.submatrix r r) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    have hrk := Matrix.rank_of_isUnit _ hunit
    simp only [Fintype.card_fin] at hrk
    omega
  omega

private lemma witnessAlg2StateRelaxed_vr_rank : witnessAlg2StateRelaxed.Vr.rank = 2 := by
  have hle : witnessAlg2StateRelaxed.Vr.rank ≤ 2 := by
    rw [witnessAlg2StateRelaxed_def.2.1]
    have ha := Matrix.rank_add_le ((1 / 2 : ℝ) • starRisReflMat witnessOptPhi)
      ((1 / 2 : ℝ) • starRisReflMat witnessPhiA)
    have hsm1 : (1 / 2 : ℝ) • starRisReflMat witnessOptPhi =
        (1 / 2 : ℂ) • starRisReflMat witnessOptPhi := by
      ext i j; simp [Complex.real_smul]
    have hsm2 : (1 / 2 : ℝ) • starRisReflMat witnessPhiA =
        (1 / 2 : ℂ) • starRisReflMat witnessPhiA := by
      ext i j; simp [Complex.real_smul]
    have h1 : ((1 / 2 : ℝ) • starRisReflMat witnessOptPhi).rank = 1 := by
      rw [hsm1]
      exact (Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num))).trans (rank_starRisReflMat witnessOptPhi)
    have h2 : ((1 / 2 : ℝ) • starRisReflMat witnessPhiA).rank = 1 := by
      rw [hsm2]
      exact (Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num))).trans (rank_starRisReflMat witnessPhiA)
    omega
  have hge : 2 ≤ witnessAlg2StateRelaxed.Vr.rank := by
    let r : Fin 2 → Fin 3 := ![0, 1]
    have hsub := Matrix.rank_submatrix_le witnessAlg2StateRelaxed.Vr r r
    have hdet : (witnessAlg2StateRelaxed.Vr.submatrix r r).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, r, Matrix.cons_val_zero, Matrix.cons_val_one,
        witnessAlg2StateRelaxed_def.2.1, Matrix.add_apply, Matrix.smul_apply, starRisReflMat_apply,
        Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      simp only [show (0 : Fin 3) = Fin.castSucc 0 from rfl,
        show (1 : Fin 3) = Fin.castSucc 1 from rfl, starRisReflVec_castSucc,
        StarRisElements.reflDiag_apply, witnessOptPhi_def, witnessPhiA]
      norm_num
    have hunit : IsUnit (witnessAlg2StateRelaxed.Vr.submatrix r r) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet)
    have hrk := Matrix.rank_of_isUnit _ hunit
    simp only [Fintype.card_fin] at hrk
    omega
  omega

private lemma witnessOptPhi_transMat_quad :
    (star ![(Real.sqrt 2 : ℂ), 0, 1] ⬝ᵥ
        (starRisTransMat witnessOptPhi *ᵥ ![(Real.sqrt 2 : ℂ), 0, 1])).re =
      3 + 2 * Real.sqrt 2 := by
  rw [starRisTransMat_def, vecMulVec_star_mulVec, dotProduct_smul, smul_eq_mul]
  set uC : Fin 3 → ℂ := ![(Real.sqrt 2 : ℂ), 0, 1]
  have hu0 : uC 0 = (Real.sqrt 2 : ℂ) := rfl
  have hu1 : uC 1 = 0 := rfl
  have hu2 : uC 2 = 1 := rfl
  have hd1 : star uC ⬝ᵥ starRisTransVec witnessOptPhi = ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
    simp only [dotProduct, sum_fin21, Pi.star_apply, hu0, hu1, hu2]
    rw [show (0 : Fin (2 + 1)) = Fin.castSucc 0 from rfl,
      show (1 : Fin (2 + 1)) = Fin.castSucc 1 from rfl,
      show (2 : Fin (2 + 1)) = Fin.last 2 from rfl]
    simp only [starRisTransVec_castSucc, starRisTransVec_last, StarRisElements.transDiag_apply,
      witnessOptPhi_def, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, Complex.star_def, Complex.conj_ofReal, map_zero,
      map_one]
    push_cast
    norm_num [add_comm]
  have hd2 : star (starRisTransVec witnessOptPhi) ⬝ᵥ uC =
      ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hd1
    simp only [dotProduct, sum_fin21, Pi.star_apply, Complex.star_def,
      map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_ofReal] at hc ⊢
    rw [← hc]
    ring
  change (star (starRisTransVec witnessOptPhi) ⬝ᵥ uC *
    (star uC ⬝ᵥ starRisTransVec witnessOptPhi)).re = 3 + 2 * Real.sqrt 2
  rw [hd1, hd2, ← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Concrete non-degenerate passive SROCR step (`Alg2Step`) starting from a genuinely rank-2
self-feasible SDP iterate (`witnessAlg2StateRelaxed`) and recovering the optimal rank-1 STAR-RIS
state `witnessAlg2State1`. -/
theorem witness_alg2Step_from_rankTwo :
    witnessAlg2StateRelaxed.Vt.rank = 2 ∧
      witnessAlg2StateRelaxed.Vr.rank = 2 ∧
      (witnessAlg2StateRelaxed.Vt, witnessAlg2StateRelaxed.Vr) ∈
        pb2SubproblemSet witnessNetwork witnessOptPrec.toSdrPrecoders witnessAlg2StateRelaxed ∧
      Alg2Step witnessNetwork witnessOptPrec.toSdrPrecoders
        (sensingSinrCov witnessNetwork witnessStarRis witnessOptPrec.toSdrPrecoders.transmitCov)
        witnessAlg2StateRelaxed witnessAlg2State1 := by
  have hσk : ∀ k : Fin 2, 0 < witnessNetwork.sigmaSq k := fun k ↦ by
    fin_cases k <;> norm_num [witnessNetwork_def]
  have hsdr1 : FeasiblePB1Sdr witnessNetwork witnessOptPhi witnessOptPrec.toSdrPrecoders :=
    (feasiblePB1RankLeOne_iff.mp ((feasiblePB1RankLeOne_toSdrPrecoders_iff witnessNetwork
      witnessOptPhi_energyConserving witnessOptPrec).mp witnessOptPhi_feasiblePA)).1
  have hsdr2 : FeasiblePB1Sdr witnessNetwork witnessPhiA witnessOptPrec.toSdrPrecoders :=
    (feasiblePB1RankLeOne_iff.mp ((feasiblePB1RankLeOne_toSdrPrecoders_iff witnessNetwork
      witnessPhiA_energyConserving witnessOptPrec).mp witnessPhiA_feasiblePA)).1
  have hw0 : witnessOptPrec.toSdrPrecoders.w0 = 0 := witnessOptPrec_toSdrPrecoders_w0
  have hpb1 := feasiblePB2_self witnessNetwork hσk witnessOptPhi_energyConserving hsdr1 hw0
  have hpb2 := feasiblePB2_self witnessNetwork hσk witnessPhiA_energyConserving hsdr2 hw0
  rw [feasiblePB2_iff] at hpb1 hpb2
  have hmem : (witnessAlg2StateRelaxed.Vt, witnessAlg2StateRelaxed.Vr) ∈
      pb2SubproblemSet witnessNetwork witnessOptPrec.toSdrPrecoders witnessAlg2StateRelaxed := by
    rw [mem_pb2SubproblemSet_iff, feasiblePB2_iff]
    refine ⟨witnessAlg2StateRelaxed.vt_posSemidef, witnessAlg2StateRelaxed.vr_posSemidef,
      fun k ↦ ?_, fun m ↦ ?_, witnessAlg2StateRelaxed.vr_last, witnessAlg2StateRelaxed.vt_last,
      ?_, ?_⟩
    · have hr1 := hpb1.2.2.1 k
      have hr2 := hpb2.2.2.1 k
      dsimp only at hr1 hr2 ⊢
      rw [witnessAlg2StateRelaxed_def.2.1, trace_re_midpoint, trace_re_midpoint, trace_re_midpoint]
      constructor <;> linarith
    · have hd1 := hpb1.2.2.2.1 m
      have hd2 := hpb2.2.2.2.1 m
      rw [witnessAlg2StateRelaxed_def.1, witnessAlg2StateRelaxed_def.2.1]
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rw [srocrConstraint_iff, witnessAlg2StateRelaxed_def.2.2.1, zero_mul]
      exact witnessAlg2StateRelaxed.vt_posSemidef.re_dotProduct_nonneg _
    · rw [srocrConstraint_iff, witnessAlg2StateRelaxed_def.2.2.2.1, zero_mul]
      exact witnessAlg2StateRelaxed.vr_posSemidef.re_dotProduct_nonneg _
  have hstep : Alg2Step witnessNetwork witnessOptPrec.toSdrPrecoders
      (sensingSinrCov witnessNetwork witnessStarRis witnessOptPrec.toSdrPrecoders.transmitCov)
      witnessAlg2StateRelaxed witnessAlg2State1 := by
    refine witnessAlg2Step_helper _ witnessAlg2StateRelaxed_def.2.2.1
      witnessAlg2StateRelaxed_def.2.2.2.1 witnessAlg2StateRelaxed_def.2.2.2.2.1
      witnessAlg2StateRelaxed_def.2.2.2.2.2 ?_
    rw [witnessAlg2StateRelaxed_def.1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re,
      Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hopt_re := witnessOptPhi_transMat_quad
    have hphiA_nonneg : 0 ≤ (star ![(Real.sqrt 2 : ℂ), 0, 1] ⬝ᵥ
        (starRisTransMat witnessPhiA *ᵥ ![(Real.sqrt 2 : ℂ), 0, 1])).re :=
      (posSemidef_starRisTransMat witnessPhiA).re_dotProduct_nonneg _
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨witnessAlg2StateRelaxed_vt_rank, witnessAlg2StateRelaxed_vr_rank, hmem, hstep⟩

/-- Initial valid outer iterate (`TwoStageState witnessNetwork`) with sensing SINR
$\omega^{(0)} = 288$. -/
noncomputable def witnessTwoStageState0 : TwoStageState witnessNetwork where
  Φ := witnessStarRis
  sdr := witnessAlg1Prec0.toSdrPrecoders
  energyConserving := witnessStarRis_energyConserving
  feasibleSdr := witnessAlg1Prec0_feasiblePB1Sdr
  w0_eq_zero := by simpa [witnessAlg1State0_sdr] using witnessAlg1State0.w0_eq_zero

/-- Updated valid outer iterate (`TwoStageState witnessNetwork`) with sensing SINR
$\omega^{(1)} = 1360 + 960\sqrt{2}$. -/
noncomputable def witnessTwoStageState1 : TwoStageState witnessNetwork where
  Φ := witnessOptPhi
  sdr := witnessOptPrec.toSdrPrecoders
  energyConserving := witnessOptPhi_energyConserving
  feasibleSdr := (feasiblePB1RankLeOne_iff.mp ((feasiblePB1RankLeOne_toSdrPrecoders_iff
    witnessNetwork witnessOptPhi_energyConserving witnessOptPrec).mp
    witnessOptPhi_feasiblePA)).1
  w0_eq_zero := witnessOptPrec_toSdrPrecoders_w0

/-- `witnessTwoStageState0 → witnessTwoStageState1` is a valid two-stage alternating step
(`TwoStageStep witnessNetwork witnessTwoStageState0 witnessTwoStageState1`). -/
theorem witness_twoStageStep :
    TwoStageStep witnessNetwork witnessTwoStageState0 witnessTwoStageState1 := by
  have hσk : ∀ k : Fin 2, 0 < witnessNetwork.sigmaSq k := fun k ↦ by
    fin_cases k <;> norm_num [witnessNetwork_def]
  exact twoStageStep_of_single_step hσk
    (witnessAlg1State0_eq witnessTwoStageState0.w0_eq_zero
      witnessTwoStageState0.feasibleSdr_isPsd ▸ witness_alg1Step)
    witnessAlg1State1_sdr (witnessAlg2State0_eq ▸ witness_alg2Step)
    witnessAlg2State1_Vt witnessAlg2State1_Vr

private lemma witness_clutter_optPhi_trace (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ((clutterSensingMatrix witnessNetwork witnessOptPhi Q + 1).trace).re = 2 := by
  rw [clutterSensingMatrix_def, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
    Complex.re_sum, Fin.sum_univ_one]
  dsimp only
  rw [witnessOptPhi_effScatter]
  have hzero : Matrix.vecMulVec (![0, 0] : Fin 2 → ℂ) (star ![0, 0]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  simp [hzero]

private lemma witness_target_optPhi_eq (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ((targetSensingMatrix witnessNetwork witnessOptPhi Q).trace).re =
      (6 + 4 * Real.sqrt 2) *
        (star (![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) ⬝ᵥ
          (Q *ᵥ ![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)])).re := by
  have hsq_opt : Matrix.vecMulVec (![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] :
      Fin 2 → ℂ) (star ![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)]) *
      Matrix.vecMulVec (![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ)
        (star ![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)]) =
      ((6 + 4 * Real.sqrt 2 : ℝ) : ℂ) •
        Matrix.vecMulVec (![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ)
          (star ![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)]) := by
    set u : Fin 2 → ℂ := ![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)]
    have hdot : star u ⬝ᵥ u = ((6 + 4 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [u, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_add, map_one, Complex.conj_ofReal]
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num)
      push_cast
      linear_combination 2 * h2
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      ← hdot, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hA0 : targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0 =
      Matrix.of (fun _ _ ↦ (1 : ℂ)) := by
    ext i j
    simp [ulaSteering_apply, witnessNetwork_def]
  have hA0h :
      (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0)ᴴ *ᵥ
        (![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) =
        ![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)] := by
    rw [hA0]
    ext n
    fin_cases n <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
      ring
  rw [targetSensingMatrix_def]
  dsimp only
  rw [witnessOptPhi_effTarget, hsq_opt, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    trace_vecMulVec_mul, star_dotProduct_conj_mulVec,
    show (1 / witnessNetwork.sigmaSqr : ℝ) = 1 by norm_num [witnessNetwork_def], one_mul, hA0h]

private lemma witness_target_optPhi_le {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosSemidef)
    (hp : (Q.trace).re ≤ 10) :
    ((targetSensingMatrix witnessNetwork witnessOptPhi Q).trace).re ≤
      2720 + 1920 * Real.sqrt 2 := by
  rw [witness_target_optPhi_eq]
  set v : Fin 2 → ℂ := ![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)]
  have hray := re_dotProduct_mulVec_le_trace_mul_normSq hQ v
  have hnorm : (∑ n : Fin 2, Complex.normSq (v n)) = 24 + 16 * Real.sqrt 2 := by
    rw [Fin.sum_univ_two]
    have hv0 : v 0 = (((2 + 2 * Real.sqrt 2 : ℝ) : ℂ)) := by
      simp only [v, Matrix.cons_val_zero]
      push_cast
      rfl
    have hv1 : v 1 = (((2 + 2 * Real.sqrt 2 : ℝ) : ℂ)) := by
      simp only [v, Matrix.cons_val_one]
      push_cast
      rfl
    simp only [hv0, hv1, Complex.normSq_ofReal]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnorm] at hray
  have h24 : 0 ≤ 24 + 16 * Real.sqrt 2 := by positivity
  have hquad_le : (star v ⬝ᵥ (Q *ᵥ v)).re ≤ 240 + 160 * Real.sqrt 2 := by nlinarith
  have h6 : 0 ≤ 6 + 4 * Real.sqrt 2 := by positivity
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma witness_target_optPhi_opt :
    ((targetSensingMatrix witnessNetwork witnessOptPhi witnessOptPrec.transmitCov).trace).re =
      2720 + 1920 * Real.sqrt 2 := by
  rw [witness_target_optPhi_eq, witnessOptPrec_transmitCov_eq]
  have hQquad :
      (star (![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) ⬝ᵥ
        (((5 : ℂ) • Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1])) *ᵥ
          ![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)])).re =
        240 + 160 * Real.sqrt 2 := by
    rw [Matrix.smul_mulVec, vecMulVec_star_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    have hd : (star (![1, 1] : Fin 2 → ℂ) ⬝ᵥ
        ![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)]) =
        ((4 + 4 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_one, one_mul]
      push_cast
      ring
    have hds : (star (![2 + 2 * (Real.sqrt 2 : ℂ), 2 + 2 * (Real.sqrt 2 : ℂ)] : Fin 2 → ℂ) ⬝ᵥ
        (![1, 1] : Fin 2 → ℂ)) = ((4 + 4 * Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_add, map_mul, map_ofNat,
        Complex.conj_ofReal, mul_one]
      push_cast
      ring
    rw [hd, hds, show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hQquad]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact sensing SINR improvement of `witness_twoStageStep`
($288 < 1360 + 960\sqrt{2}$). -/
theorem witness_twoStageStep_sinr :
    witnessTwoStageState0.omega = 288 ∧
      witnessTwoStageState1.omega = 1360 + 960 * Real.sqrt 2 ∧
      witnessTwoStageState0.omega < witnessTwoStageState1.omega := by
  have hom0 : witnessTwoStageState0.omega = 288 := by
    rw [TwoStageState.omega_apply]
    simpa [witnessTwoStageState0, witnessAlg1State0_sdr] using witness_alg1Step_sinr.1
  have hden1 : ((clutterSensingMatrix witnessNetwork witnessOptPhi
      witnessTwoStageState1.sdr.transmitCov + 1).trace).re = 2 :=
    witness_clutter_optPhi_trace witnessTwoStageState1.sdr.transmitCov
  have hnum1 : ((targetSensingMatrix witnessNetwork witnessOptPhi
      witnessTwoStageState1.sdr.transmitCov).trace).re = 2720 + 1920 * Real.sqrt 2 := by
    rw [show witnessTwoStageState1.sdr = witnessOptPrec.toSdrPrecoders from rfl,
      RsmaPrecoders.toSdrPrecoders_transmitCov]
    exact witness_target_optPhi_opt
  have hom1 : witnessTwoStageState1.omega = 1360 + 960 * Real.sqrt 2 := by
    rw [TwoStageState.omega_apply]
    change sensingSinrCov witnessNetwork witnessOptPhi
      witnessTwoStageState1.sdr.transmitCov = 1360 + 960 * Real.sqrt 2
    rw [sensingSinrCov_eq_trace_div witnessNetwork witnessOptPhi
      witnessTwoStageState1.sdr.transmitCov (by norm_num [witnessNetwork_def]),
      hden1, hnum1]
    ring
  refine ⟨hom0, hom1, ?_⟩
  rw [hom0, hom1]
  linarith [Real.sqrt_nonneg 2]

/-- `witnessTwoStageState1 → witnessTwoStageState1` is a valid stationary two-stage alternating
step (`TwoStageStep witnessNetwork witnessTwoStageState1 witnessTwoStageState1`). -/
theorem witness_twoStageStep_self :
    TwoStageStep witnessNetwork witnessTwoStageState1 witnessTwoStageState1 := by
  have hσk : ∀ k : Fin 2, 0 < witnessNetwork.sigmaSq k := fun k ↦ by
    fin_cases k <;> norm_num [witnessNetwork_def]
  have hvC1 : witnessOptPrec.wC ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num [witnessOptPrec_def] at this
  have hvP : ∀ k : Fin 2, witnessOptPrec.wP k ≠ 0 := fun k h ↦ by
    fin_cases k
    · have := congrFun h 0; norm_num [witnessOptPrec_def] at this
    · have := congrFun h 1; norm_num [witnessOptPrec_def] at this
  set st1_0 : Alg1State witnessNetwork witnessOptPhi :=
    Alg1State.init witnessNetwork witnessOptPhi witnessTwoStageState1.sdr
      witnessTwoStageState1.w0_eq_zero witnessTwoStageState1.feasibleSdr_isPsd
  have hself1 : st1_0.sdr ∈ pb1SubproblemSet witnessNetwork witnessOptPhi st1_0 :=
    Alg1State.init_mem_pb1SubproblemSet witnessNetwork witnessOptPhi hσk
      witnessTwoStageState1.feasibleSdr witnessTwoStageState1.w0_eq_zero
  obtain ⟨a1, b1, hsub1⟩ :=
    (mem_pb1SubproblemSet_iff witnessNetwork witnessOptPhi st1_0 st1_0.sdr).mp hself1
  have hsdr1_0 : st1_0.sdr = witnessTwoStageState1.sdr :=
    Alg1State.init_sdr witnessNetwork witnessOptPhi witnessTwoStageState1.sdr
      witnessTwoStageState1.w0_eq_zero witnessTwoStageState1.feasibleSdr_isPsd
  let st1 : Alg1State witnessNetwork witnessOptPhi := {
    sdr := witnessTwoStageState1.sdr
    a := a1
    b := b1
    tauC := 1
    tauP := fun _ ↦ 1
    deltaC := 0
    deltaP := fun _ ↦ 0
    w0_eq_zero := witnessTwoStageState1.w0_eq_zero
    isPsd := witnessTwoStageState1.feasibleSdr_isPsd
  }
  have halg1 : Alg1Step witnessNetwork witnessOptPhi st1_0 st1 := by
    rw [alg1Step_iff]
    refine ⟨Or.inl ⟨?_, ?_, (Alg1State.init_deltaC _ _ _ _ _).symm, ?_⟩, ?_, ?_⟩
    · change FeasiblePB1Subproblem witnessNetwork witnessOptPhi st1_0.sdr st1_0.a st1_0.b
        (srocrMaxEigvec st1_0.sdr.wC (SdrPrecoders.isPsd_iff.mp st1_0.isPsd).1.isHermitian)
        (fun k ↦ srocrMaxEigvec (st1_0.sdr.wP k)
          ((SdrPrecoders.isPsd_iff.mp st1_0.isPsd).2.1 k).isHermitian)
        st1_0.tauC st1_0.tauP witnessTwoStageState1.sdr a1 b1
      rw [← hsdr1_0]
      exact hsub1
    · intro s hs
      rw [mem_pb1SubproblemSet_iff] at hs
      rcases hs with ⟨a', b', hs'⟩
      rw [feasiblePB1Subproblem_def] at hs'
      rcases hs' with ⟨_, hp, hpsd, _⟩
      have hpQ : (s.transmitCov.trace).re ≤ 10 := by
        simpa [SdrPrecoders.totalPower_def, witnessNetwork_def] using hp
      have hle := witness_target_optPhi_le hpsd.posSemidef_transmitCov hpQ
      rw [Set.mem_ofPred_eq]
      dsimp only
      rw [dinkelbachObj_def, dinkelbachObj_def, witness_clutter_optPhi_trace,
        witness_clutter_optPhi_trace,
        show st1.sdr = witnessOptPrec.toSdrPrecoders from rfl,
        RsmaPrecoders.toSdrPrecoders_transmitCov, witness_target_optPhi_opt]
      linarith
    · funext k
      exact (Alg1State.init_deltaP _ _ _ _ _ k).symm
    · exact (srocrRatioUpdate_eq_one_of_eq_vecMulVec _ hvC1
        (RsmaPrecoders.toSdrPrecoders_wC witnessOptPrec)).symm
    · intro k
      exact (srocrRatioUpdate_eq_one_of_eq_vecMulVec _ (hvP k)
        (RsmaPrecoders.toSdrPrecoders_wP witnessOptPrec k)).symm
  have halg2 : Alg2Step witnessNetwork witnessTwoStageState1.sdr
      (sensingSinrCov witnessNetwork witnessOptPhi witnessTwoStageState1.sdr.transmitCov)
      (Alg2State.init witnessOptPhi) witnessAlg2State1 := by
    refine witnessAlg2Step_helper _ (by simp only [Alg2State.init_tauT])
      (by simp only [Alg2State.init_tauR]) (by simp only [Alg2State.init_deltaT])
      (by simp only [Alg2State.init_deltaR]) ?_
    rw [Alg2State.init_Vt, witnessOptPhi_transMat_quad]
    positivity
  exact twoStageStep_of_single_step hσk halg1 rfl halg2
    witnessAlg2State1_Vt witnessAlg2State1_Vr

/-- Explicit non-vacuous infinite trajectory witness on `witnessNetwork`
($N = M = K = 2, I = 1$) for the outer two-stage convergence theorems (`twoStage_tendsto_ciSup`,
`twoStage_rankOne_tendsto_ciSup`, and `exists_nat_twoStageConverged`). -/
theorem witness_twoStage_seq_converges :
    let seq : ℕ → TwoStageState witnessNetwork :=
      fun n ↦ if n = 0 then witnessTwoStageState0 else witnessTwoStageState1
    (∀ n : ℕ, TwoStageStep witnessNetwork (seq n) (seq (n + 1))) ∧
      0 < (seq 0).omega ∧
      (∀ n : ℕ, (seq n).sdr.IsRankLeOne) ∧
      (∃ prec : ℕ → RsmaPrecoders 2 2,
        (∀ n, FeasiblePA witnessNetwork (seq n).Φ (prec n)) ∧
        (∀ n, sensingSinr witnessNetwork (seq n).Φ (prec n) = (seq n).omega) ∧
        Monotone (fun n ↦ sensingSinr witnessNetwork (seq n).Φ (prec n)) ∧
        BddAbove (Set.range (fun n ↦ sensingSinr witnessNetwork (seq n).Φ (prec n))) ∧
        Filter.Tendsto (fun n ↦ sensingSinr witnessNetwork (seq n).Φ (prec n)) Filter.atTop
          (nhds (⨆ n : ℕ, sensingSinr witnessNetwork (seq n).Φ (prec n)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, twoStageConverged ε (seq n) (seq (n + 1))) := by
  intro seq
  have hσ : 0 < witnessNetwork.sigmaSqr := by norm_num [witnessNetwork_def]
  have hs0 : seq 0 = witnessTwoStageState0 := ite_eq_left rfl
  have hs_succ (m : ℕ) : seq (m + 1) = witnessTwoStageState1 :=
    ite_eq_right (Nat.succ_ne_zero m)
  have hseq : ∀ n : ℕ, TwoStageStep witnessNetwork (seq n) (seq (n + 1)) := by
    intro n
    cases n with
    | zero =>
      rw [hs0, hs_succ 0]
      exact witness_twoStageStep
    | succ m =>
      rw [hs_succ m, hs_succ (m + 1)]
      exact witness_twoStageStep_self
  have hpos0 : 0 < (seq 0).omega := by
    rw [hs0, witness_twoStageStep_sinr.1]
    norm_num
  have hrank : ∀ n : ℕ, (seq n).sdr.IsRankLeOne := by
    intro n
    cases n with
    | zero =>
      rw [hs0]
      exact witnessAlg1Prec0.toSdrPrecoders_isRankLeOne
    | succ m =>
      rw [hs_succ m]
      exact witnessOptPrec.toSdrPrecoders_isRankLeOne
  refine ⟨hseq, hpos0, hrank, twoStage_rankOne_tendsto_ciSup hσ seq hseq hrank, fun _ hε ↦ ?_⟩
  exact exists_nat_twoStageConverged hσ seq hseq hpos0 hε

end AlgorithmWitnesses

end Papers.arxiv_2411_09154
