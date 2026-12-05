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

public import Papers.arxiv_2411_09154.ActiveAlgorithmWitnesses

/-!
# Non-Degenerate Passive STAR-RIS SROCR Step Witness (`Algorithm 2`)

Concrete non-degenerate multi-antenna ($N = 2$), multi-element ($M = 2$), multi-user ($K = 2$),
clutter-scatterer ($I = 1$) witnesses verifying a solvable passive STAR-RIS SROCR transition
(`Alg2Step`) from `witnessStarRis` to the optimal configuration `witnessOptPhi` globally
minimizing `passiveMmObj` over `pb2SubproblemSet` ($\omega = 1280 < 1360 + 960\sqrt{2}$) for
`arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.witnessOptPhi`,
  `Papers.arxiv_2411_09154.witnessOptPhi_energyConserving`,
  `Papers.arxiv_2411_09154.witnessOptPhi_feasiblePA`: optimal energy-conserving STAR-RIS
  configuration and joint feasibility witness on `witnessNetwork` at `witnessOptPrec`.
- `Papers.arxiv_2411_09154.witnessAlg2State0`,
  `Papers.arxiv_2411_09154.witnessAlg2State1`,
  `Papers.arxiv_2411_09154.witness_alg2Step`: concrete solvable-subproblem passive SROCR
  transition (`Alg2Step`) globally minimizing `passiveMmObj` over `pb2SubproblemSet`.

## Source correspondence

- Algorithm 2 (`\label{alg:pa2}`, `TCCN-double_column.tex:1312-1346`): `witnessOptPhi`,
  `witnessAlg2State0`, `witnessAlg2State1`, `witness_alg2Step`.

## Source notes

None in this module.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section PassiveAlgorithmWitnesses

/-- Optimal energy-conserving STAR-RIS configuration ($\beta_0^{\mathrm{t}} = 1,
\beta_1^{\mathrm{r}} = 1$, zero phases) for `witnessNetwork` at `witnessOptPrec`. -/
noncomputable def witnessOptPhi : StarRisElements 2 where
  betaT := ![1, 0]
  betaR := ![0, 1]
  thetaT := ![0, 0]
  thetaR := ![0, 0]

lemma witnessOptPhi_def :
    witnessOptPhi = {
      betaT := ![1, 0]
      betaR := ![0, 1]
      thetaT := ![0, 0]
      thetaR := ![0, 0]
    } := by
  rfl

/-- `witnessOptPhi` satisfies energy conservation (`EnergyConserving`). -/
theorem witnessOptPhi_energyConserving : witnessOptPhi.EnergyConserving := by
  rw [StarRisElements.energyConserving_iff]
  intro m
  fin_cases m <;>
    refine ⟨by norm_num [witnessOptPhi_def], by norm_num [witnessOptPhi_def],
      by norm_num [witnessOptPhi_def], by norm_num [witnessOptPhi_def], by positivity,
      by norm_num [witnessOptPhi_def], by positivity⟩

private lemma witnessOptPhi_effGt0 :
    effectiveGtChannel witnessNetwork witnessOptPhi 0 = ![1, 0] := by
  ext n; fin_cases n <;> simp [witnessNetwork_def, witnessOptPhi_def, Matrix.mulVec, dotProduct]

private lemma witnessOptPhi_effGt1 :
    effectiveGtChannel witnessNetwork witnessOptPhi 1 =
      ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] := by
  ext n; fin_cases n <;>
    simp [witnessNetwork_def, witnessOptPhi_def, Matrix.mulVec, dotProduct]

lemma witnessOptPhi_effTarget :
    effectiveTargetChannel witnessNetwork witnessOptPhi =
      ![1 + (Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] := by
  ext n; fin_cases n <;>
    simp [witnessNetwork_def, witnessOptPhi_def, Matrix.mulVec, dotProduct]

lemma witnessOptPhi_effScatter :
    effectiveScatterChannel witnessNetwork witnessOptPhi 0 = ![0, 0] := by
  ext n; fin_cases n <;> simp [witnessNetwork_def, witnessOptPhi_def, Matrix.mulVec, dotProduct]

lemma witnessOptPrec_commonRate_sqrt2 {Φ : StarRisElements 2}
    (heff : effectiveGtChannel witnessNetwork Φ 1 =
      ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)]) :
    (1 : ℝ) ≤ commonRate witnessNetwork Φ witnessOptPrec 1 := by
  have hs_ge : (3 : ℝ) ≤ 1 + 2 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [commonRate_apply, heff]
  dsimp only
  have hdotC : Complex.normSq
      (star ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.wC) =
      (121 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 := by
    simp only [witnessOptPrec_def, dotProduct, Pi.star_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      map_add, map_one]
    have hre : ((Real.sqrt 2 : ℂ) * (11 / 5 : ℂ) +
        (1 + (Real.sqrt 2 : ℂ)) * (11 / 5 : ℂ)) =
        (((11 / 5 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hre, Complex.normSq_ofReal]
    ring
  have hdotP : (∑ i : Fin 2, Complex.normSq
      (star ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.wP i)) =
      (4 / 25) * (1 + 2 * Real.sqrt 2) ^ 2 := by
    simp only [witnessOptPrec_def, dotProduct, Pi.star_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      map_add, map_one]
    have h0 : ((Real.sqrt 2 : ℂ) * (6 / 25 : ℂ) +
        (1 + (Real.sqrt 2 : ℂ)) * (6 / 25 : ℂ)) =
        (((6 / 25 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    have h1 : ((Real.sqrt 2 : ℂ) * (8 / 25 : ℂ) +
        (1 + (Real.sqrt 2 : ℂ)) * (8 / 25 : ℂ)) =
        (((8 / 25 : ℝ) * (1 + 2 * Real.sqrt 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h0, h1, Complex.normSq_ofReal, Complex.normSq_ofReal]
    ring
  have h0_eq : star ![(Real.sqrt 2 : ℂ), 1 + (Real.sqrt 2 : ℂ)] ⬝ᵥ witnessOptPrec.w0 = 0 := by
    simp [witnessOptPrec_def]
  rw [hdotC, hdotP, h0_eq]
  simp only [witnessNetwork_def, Complex.normSq_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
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

/-- `(witnessOptPhi, witnessOptPrec)` is jointly feasible (`FeasiblePA`) on `witnessNetwork`. -/
theorem witnessOptPhi_feasiblePA :
    FeasiblePA witnessNetwork witnessOptPhi witnessOptPrec := by
  rw [feasiblePA_iff, sum_le_minCommonRate_iff]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by fin_cases k <;> norm_num [witnessOptPrec_def],
    witnessOptPhi_energyConserving⟩
  · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
    simp [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two]
    norm_num
  · fin_cases k
    · dsimp
      rw [commonRate_apply, witnessOptPhi_effGt0]
      simp only [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      rw [show (1 : ℝ) = Real.logb 2 2 by simp]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    · dsimp
      rw [show (∑ j : Fin 2, witnessOptPrec.c j) = 1 by
        simp [witnessOptPrec_def, Fin.sum_univ_two]; norm_num]
      exact witnessOptPrec_commonRate_sqrt2 witnessOptPhi_effGt1
  · have hpr : 0 ≤ privateRate witnessNetwork witnessOptPhi witnessOptPrec k :=
      privateRate_nonneg witnessNetwork witnessOptPhi witnessOptPrec k
        (by fin_cases k <;> norm_num [witnessNetwork_def])
    fin_cases k <;> simp only [witnessOptPrec_def, witnessNetwork_def] at hpr ⊢ <;>
      norm_num at hpr ⊢ <;> linarith

private lemma witness_channelLiftTarget_eq :
    channelLiftMatrix witnessNetwork.Hbr witnessNetwork.hRt witnessNetwork.hBt =
      Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) ![(Real.sqrt 2 : ℂ), 0, 1] := by
  ext i j
  fin_cases i <;> induction j using Fin.lastCases with
  | last =>
    rw [channelLiftMatrix_last]
    simp [witnessNetwork_def]
  | cast m =>
    rw [channelLiftMatrix_castSucc]
    fin_cases m <;> simp [witnessNetwork_def]

private lemma witness_passiveA1_eq :
    passiveA1 witnessNetwork =
      (2 : ℂ) • Matrix.vecMulVec ![(Real.sqrt 2 : ℂ), 0, 1]
        (star ![(Real.sqrt 2 : ℂ), 0, 1]) := by
  rw [passiveA1_def, witness_channelLiftTarget_eq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.star_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal] <;> ring_nf

private lemma witness_passiveB1_eq :
    passiveB1 witnessNetwork witnessOptPrec.toSdrPrecoders.transmitCov =
      (80 : ℂ) • Matrix.vecMulVec ![(Real.sqrt 2 : ℂ), 0, 1]
        (star ![(Real.sqrt 2 : ℂ), 0, 1]) := by
  rw [passiveB1_def, RsmaPrecoders.toSdrPrecoders_transmitCov, witnessOptPrec_transmitCov_eq,
    witness_channelLiftTarget_eq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.star_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [ulaSteering_apply, witnessNetwork_def, Complex.conj_ofReal] <;>
    ring_nf

private lemma witness_passiveClutterUnvec_eq (ω : ℝ) (Vt : Matrix (Fin 3) (Fin 3) ℂ) :
    passiveClutterUnvecMatrix witnessNetwork ω
      witnessOptPrec.toSdrPrecoders.transmitCov Vt = 0 := by
  rw [passiveClutterUnvecMatrix_def, Fin.sum_univ_one]
  have hAi0 : passiveAi1 witnessNetwork 0 = 0 := by
    rw [passiveAi1_def]
    ext i j
    have hch : channelLiftMatrix witnessNetwork.Hbr (witnessNetwork.hRi 0)
        (witnessNetwork.hBi 0) = 0 := by
      ext a b
      fin_cases a <;> induction b using Fin.lastCases with
      | last =>
        rw [channelLiftMatrix_last]
        simp [witnessNetwork_def]
      | cast m =>
        rw [channelLiftMatrix_castSucc]
        fin_cases m <;> simp [witnessNetwork_def]
    rw [hch]
    simp
  rw [hAi0, Matrix.mul_zero, smul_zero]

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

private lemma witness_isMinOn_passiveMmObj (ω : ℝ)
    {stPrev : Alg2State witnessNetwork witnessOptPrec.toSdrPrecoders}
    (hc0 : 0 < (star ![(Real.sqrt 2 : ℂ), 0, 1] ⬝ᵥ
      (stPrev.Vt *ᵥ ![(Real.sqrt 2 : ℂ), 0, 1])).re) :
    IsMinOn (fun p ↦ passiveMmObj witnessNetwork ω
        witnessOptPrec.toSdrPrecoders.transmitCov stPrev.Vt p.1)
      (pb2SubproblemSet witnessNetwork witnessOptPrec.toSdrPrecoders stPrev)
      (starRisTransMat witnessOptPhi, starRisReflMat witnessOptPhi) := by
  intro p hp
  change p ∈ pb2SubproblemSet witnessNetwork witnessOptPrec.toSdrPrecoders stPrev at hp
  dsimp only at hp ⊢
  rw [mem_pb2SubproblemSet_iff, feasiblePB2_iff] at hp
  rcases hp with ⟨hVtPsd, _, _, hdiag, _, hVtLast, _, _⟩
  set uC : Fin 3 → ℂ := ![(Real.sqrt 2 : ℂ), 0, 1]
  have hc0_eq : star uC ⬝ᵥ (stPrev.Vt *ᵥ uC) =
      (((star uC ⬝ᵥ (stPrev.Vt *ᵥ uC)).re : ℝ) : ℂ) := by
    have him := (Complex.nonneg_iff.mp (stPrev.vt_posSemidef.dotProduct_mulVec_nonneg uC)).2
    exact Complex.ext rfl him.symm
  have hBVA : ∀ Vt : Matrix (Fin 3) (Fin 3) ℂ,
      ((Vt * (passiveB1 witnessNetwork witnessOptPrec.toSdrPrecoders.transmitCov * stPrev.Vt *
        passiveA1 witnessNetwork)).trace).re =
      160 * (star uC ⬝ᵥ (stPrev.Vt *ᵥ uC)).re * (star uC ⬝ᵥ (Vt *ᵥ uC)).re := fun Vt ↦ by
    rw [witness_passiveB1_eq, witness_passiveA1_eq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, show (2 : ℂ) * 80 = 160 by norm_num]
    have hmul : Matrix.vecMulVec uC (star uC) * stPrev.Vt * Matrix.vecMulVec uC (star uC) =
        (star uC ⬝ᵥ (stPrev.Vt *ᵥ uC)) • Matrix.vecMulVec uC (star uC) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hmul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, hc0_eq, Matrix.trace_mul_comm Vt (Matrix.vecMulVec uC (star uC)),
      trace_vecMulVec_mul, show (160 : ℂ) = ((160 : ℝ) : ℂ) by norm_num, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hobj_eq : ∀ Vt : Matrix (Fin 3) (Fin 3) ℂ,
      passiveMmObj witnessNetwork ω witnessOptPrec.toSdrPrecoders.transmitCov stPrev.Vt Vt =
        -2 * (160 * (star uC ⬝ᵥ (stPrev.Vt *ᵥ uC)).re * (star uC ⬝ᵥ (Vt *ᵥ uC)).re) +
          ((stPrev.Vt * (passiveB1 witnessNetwork witnessOptPrec.toSdrPrecoders.transmitCov *
            stPrev.Vt * passiveA1 witnessNetwork)).trace).re := fun Vt ↦ by
    rw [passiveMmObj_def, witness_passiveClutterUnvec_eq, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, zero_sub, hBVA Vt,
      show witnessNetwork.sigmaSqr = 1 by norm_num [witnessNetwork_def]]
    ring
  have hVt_herm := hVtPsd.isHermitian
  have hVt20_re : (p.1 2 0).re = (p.1 0 2).re := by
    have h := congrFun (congrFun hVt_herm.eq 2) 0
    simpa [Matrix.conjTranspose_apply, Complex.conj_re] using congrArg Complex.re h.symm
  have hVt02_le : (p.1 0 2).re ≤ 1 := by
    let v : Fin 3 → ℂ := ![1, 0, (-(p.1 0 2).re : ℂ)]
    have hv0 : v 0 = 1 := rfl
    have hv1 : v 1 = 0 := rfl
    have hv2 : v 2 = (((-(p.1 0 2).re : ℝ) : ℂ)) := by simp [v]
    have hnonneg : 0 ≤ (star v ⬝ᵥ (p.1 *ᵥ v)).re := hVtPsd.re_dotProduct_nonneg v
    have hexp : (star v ⬝ᵥ (p.1 *ᵥ v)).re =
        (p.1 0 0).re - ((p.1 0 2).re) * ((p.1 0 2).re + (p.1 2 0).re) +
          ((p.1 0 2).re) ^ 2 * (p.1 2 2).re := by
      simp only [dotProduct, Matrix.mulVec, sum_fin21, Pi.star_apply,
        hv0, hv1, hv2, Complex.star_def, map_one, map_zero, Complex.conj_ofReal,
        zero_mul, mul_zero, add_zero, one_mul, mul_one, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp, hVt20_re, show p.1 2 2 = p.1 (Fin.last 2) (Fin.last 2) from rfl, hVtLast,
      Complex.one_re] at hnonneg
    have h00_le : (p.1 0 0).re ≤ 1 := (hdiag 0).2.2.2.2
    nlinarith
  have hquad_p : (star uC ⬝ᵥ (p.1 *ᵥ uC)).re ≤ 3 + 2 * Real.sqrt 2 := by
    have hu0 : uC 0 = (Real.sqrt 2 : ℂ) := rfl
    have hu1 : uC 1 = 0 := rfl
    have hu2 : uC 2 = 1 := rfl
    have hexp : (star uC ⬝ᵥ (p.1 *ᵥ uC)).re =
        2 * (p.1 0 0).re + Real.sqrt 2 * ((p.1 0 2).re + (p.1 2 0).re) + (p.1 2 2).re := by
      simp only [dotProduct, Matrix.mulVec, sum_fin21, Pi.star_apply,
        hu0, hu1, hu2, Complex.star_def, Complex.conj_ofReal, map_one, map_zero, zero_mul,
        mul_zero, add_zero, mul_one, Complex.add_re, Complex.mul_re, Complex.one_re,
        Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (p.1 0 0).re * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hexp, hVt20_re, show p.1 2 2 = p.1 (Fin.last 2) (Fin.last 2) from rfl, hVtLast,
      Complex.one_re]
    have h00_le : (p.1 0 0).re ≤ 1 := (hdiag 0).2.2.2.2
    nlinarith [Real.sqrt_nonneg 2]
  have hquad_opt : (star uC ⬝ᵥ (starRisTransMat witnessOptPhi *ᵥ uC)).re =
      3 + 2 * Real.sqrt 2 := by
    rw [starRisTransMat_def, vecMulVec_star_mulVec, dotProduct_smul, smul_eq_mul]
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
    have hd2 : star (starRisTransVec witnessOptPhi) ⬝ᵥ uC = ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
      have hc := congrArg (starRingEnd ℂ) hd1
      simp only [dotProduct, sum_fin21, Pi.star_apply, Complex.star_def,
        map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal] at hc ⊢
      rw [← hc]
      ring
    rw [hd1, hd2, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change passiveMmObj witnessNetwork ω witnessOptPrec.toSdrPrecoders.transmitCov stPrev.Vt
      (starRisTransMat witnessOptPhi) ≤
    passiveMmObj witnessNetwork ω witnessOptPrec.toSdrPrecoders.transmitCov stPrev.Vt p.1
  rw [hobj_eq, hobj_eq, hquad_opt]
  nlinarith

/-- Initial passive STAR-RIS SROCR state (`Alg2State.init witnessStarRis`) at
`witnessOptPrec.toSdrPrecoders`. -/
noncomputable def witnessAlg2State0 :
    Alg2State witnessNetwork witnessOptPrec.toSdrPrecoders :=
  Alg2State.init witnessStarRis

/-- Optimal rank-one passive STAR-RIS SROCR state (`witnessOptPhi`) at
`witnessOptPrec.toSdrPrecoders`. -/
noncomputable def witnessAlg2State1 :
    Alg2State witnessNetwork witnessOptPrec.toSdrPrecoders :=
  Alg2State.ofStarRis witnessOptPhi 1 1 0 0

lemma witnessAlg2State0_eq : witnessAlg2State0 = Alg2State.init witnessStarRis := by rfl

@[simp] lemma witnessAlg2State1_Vt : witnessAlg2State1.Vt = starRisTransMat witnessOptPhi := by
  simp [witnessAlg2State1]

@[simp] lemma witnessAlg2State1_Vr : witnessAlg2State1.Vr = starRisReflMat witnessOptPhi := by
  simp [witnessAlg2State1]

lemma witnessAlg2Step_helper (ω : ℝ)
    {stPrev : Alg2State witnessNetwork witnessOptPrec.toSdrPrecoders}
    (htauT : stPrev.tauT = 0) (htauR : stPrev.tauR = 0)
    (hdeltaT : stPrev.deltaT = 0) (hdeltaR : stPrev.deltaR = 0)
    (hc0 : 0 < (star ![(Real.sqrt 2 : ℂ), 0, 1] ⬝ᵥ
      (stPrev.Vt *ᵥ ![(Real.sqrt 2 : ℂ), 0, 1])).re) :
    Alg2Step witnessNetwork witnessOptPrec.toSdrPrecoders ω stPrev witnessAlg2State1 := by
  rw [alg2Step_iff]
  have hpb1 := (feasiblePB1RankLeOne_toSdrPrecoders_iff witnessNetwork
    witnessOptPhi_energyConserving witnessOptPrec).mp witnessOptPhi_feasiblePA
  have hself := feasiblePB2_self witnessNetwork
    (fun k ↦ by fin_cases k <;> norm_num [witnessNetwork_def])
    witnessOptPhi_energyConserving (feasiblePB1RankLeOne_iff.mp hpb1).1
    witnessOptPrec_toSdrPrecoders_w0
  rw [feasiblePB2_iff] at hself
  rcases hself with ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, _, _⟩
  have hpb2 : FeasiblePB2 witnessNetwork witnessOptPrec.toSdrPrecoders
      (srocrMaxEigvec stPrev.Vt stPrev.vt_posSemidef.isHermitian)
      (srocrMaxEigvec stPrev.Vr stPrev.vr_posSemidef.isHermitian)
      stPrev.tauT stPrev.tauR witnessAlg2State1.Vt witnessAlg2State1.Vr := by
    rw [feasiblePB2_iff]
    simp only [witnessAlg2State1, Alg2State.ofStarRis_Vt, Alg2State.ofStarRis_Vr]
    refine ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, ?_, ?_⟩
    · rw [srocrConstraint_iff, htauT, zero_mul]
      exact hVtPsd.re_dotProduct_nonneg _
    · rw [srocrConstraint_iff, htauR, zero_mul]
      exact hVrPsd.re_dotProduct_nonneg _
  have hVt_ne : starRisTransVec witnessOptPhi ≠ 0 := fun h ↦ by
    have := congrFun h (Fin.last 2)
    rw [starRisTransVec_last] at this
    exact one_ne_zero this
  have hVr_ne : starRisReflVec witnessOptPhi ≠ 0 := fun h ↦ by
    have := congrFun h (Fin.last 2)
    rw [starRisReflVec_last] at this
    exact one_ne_zero this
  have hτT : srocrRatioUpdate (srocrMaxEigval (starRisTransMat witnessOptPhi)
        (posSemidef_starRisTransMat witnessOptPhi).isHermitian)
      ((starRisTransMat witnessOptPhi).trace).re 0 = 1 :=
    srocrRatioUpdate_eq_one_of_eq_vecMulVec _ hVt_ne (starRisTransMat_def witnessOptPhi)
  have hτR : srocrRatioUpdate (srocrMaxEigval (starRisReflMat witnessOptPhi)
        (posSemidef_starRisReflMat witnessOptPhi).isHermitian)
      ((starRisReflMat witnessOptPhi).trace).re 0 = 1 :=
    srocrRatioUpdate_eq_one_of_eq_vecMulVec _ hVr_ne (starRisReflMat_def witnessOptPhi)
  refine ⟨Or.inl ⟨hpb2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [witnessAlg2State1] using witness_isMinOn_passiveMmObj ω hc0
  · simp [witnessAlg2State1, Alg2State.ofStarRis_deltaT, hdeltaT]
  · simp [witnessAlg2State1, Alg2State.ofStarRis_deltaR, hdeltaR]
  · simpa [witnessAlg2State1] using hτT.symm
  · simpa [witnessAlg2State1] using hτR.symm

/-- `witnessAlg2State0 → witnessAlg2State1` is a valid solvable-subproblem step (`Alg2Step`)
achieving the global minimum of `passiveMmObj` over `pb2SubproblemSet`. -/
theorem witness_alg2Step :
    Alg2Step witnessNetwork witnessOptPrec.toSdrPrecoders
      (sensingSinrCov witnessNetwork witnessStarRis witnessOptPrec.toSdrPrecoders.transmitCov)
      witnessAlg2State0 witnessAlg2State1 := by
  refine witnessAlg2Step_helper _ (by simp [witnessAlg2State0]) (by simp [witnessAlg2State0])
    (by simp [witnessAlg2State0]) (by simp [witnessAlg2State0]) ?_
  rw [witnessAlg2State0, Alg2State.init_Vt, starRisTransMat_def, vecMulVec_star_mulVec,
    dotProduct_smul, smul_eq_mul]
  have hsq : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
  set uC : Fin 3 → ℂ := ![(Real.sqrt 2 : ℂ), 0, 1]
  have hu0 : uC 0 = (Real.sqrt 2 : ℂ) := rfl
  have hu1 : uC 1 = 0 := rfl
  have hu2 : uC 2 = 1 := rfl
  have hdot_re : star uC ⬝ᵥ starRisTransVec witnessStarRis = (2 : ℂ) := by
    simp only [dotProduct, sum_fin21, Pi.star_apply, hu0, hu1, hu2]
    rw [show (0 : Fin (2 + 1)) = Fin.castSucc 0 from rfl,
      show (1 : Fin (2 + 1)) = Fin.castSucc 1 from rfl,
      show (2 : Fin (2 + 1)) = Fin.last 2 from rfl]
    simp only [starRisTransVec_castSucc, starRisTransVec_last, StarRisElements.transDiag_apply,
      witnessStarRis_def, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one, Complex.star_def, Complex.conj_ofReal, map_one,
      map_zero]
    rw [← Complex.ofReal_mul, hsq]
    norm_num
  have hdot' : star (starRisTransVec witnessStarRis) ⬝ᵥ uC = (2 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hdot_re
    simp only [dotProduct, sum_fin21, Pi.star_apply, Complex.star_def,
      map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, map_ofNat] at hc ⊢
    rw [← hc]
    ring
  change 0 < (star (starRisTransVec witnessStarRis) ⬝ᵥ uC *
    (star uC ⬝ᵥ starRisTransVec witnessStarRis)).re
  rw [hdot', hdot_re]
  norm_num

end PassiveAlgorithmWitnesses

end Papers.arxiv_2411_09154
