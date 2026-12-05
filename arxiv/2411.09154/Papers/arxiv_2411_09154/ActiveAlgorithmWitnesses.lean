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

public import Papers.arxiv_2411_09154.Witnesses

/-!
# Non-Degenerate Active Beamforming SROCR Step Witness (`Algorithm 1`)

Concrete non-degenerate multi-antenna ($N = 2$), multi-element ($M = 2$), multi-user ($K = 2$),
clutter-scatterer ($I = 1$) witnesses verifying a solvable active SROCR transition (`Alg1Step`)
with strictly increasing sensing SINR ($\omega = 288 < 1280$) achieving the global power-budget
optimum on `witnessNetwork` and `witnessStarRis` for `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.srocrRatioUpdate_eq_one_of_eq_vecMulVec`: exact rank-one SROCR ratio
  update identity for non-zero outer-product matrices.
- `Papers.arxiv_2411_09154.witnessAlg1Prec0`,
  `Papers.arxiv_2411_09154.witnessOptPrec`,
  `Papers.arxiv_2411_09154.witnessAlg1Prec0_feasiblePB1Sdr`,
  `Papers.arxiv_2411_09154.witnessAlg1State0`,
  `Papers.arxiv_2411_09154.witnessAlg1State1`: initial and power-saturating optimal RSMA
  active precoders and SROCR states on `witnessNetwork`.
- `Papers.arxiv_2411_09154.witness_alg1Step`,
  `Papers.arxiv_2411_09154.witness_alg1Step_sinr`: concrete solvable-subproblem active SROCR
  transition (`Alg1Step`) achieving the global minimum of `dinkelbachObj` over `pb1SubproblemSet`
  ($\omega = 288 < 1280$).

## Source correspondence

- Algorithm 1 (`\label{alg:pa1}`, `TCCN-double_column.tex:1047-1082`): `witnessAlg1State0`,
  `witnessAlg1State1`, `witness_alg1Step`, `witness_alg1Step_sinr`.

## Source notes

None in this module.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section ActiveAlgorithmWitnesses

lemma srocrRatioUpdate_eq_one_of_eq_vecMulVec {N : ℕ} [NeZero N]
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) {v : Fin N → ℂ} (hv : v ≠ 0)
    (h_eq : W = Matrix.vecMulVec v (star v)) :
    srocrRatioUpdate (srocrMaxEigval W hW) (W.trace).re 0 = 1 := by
  subst h_eq
  obtain ⟨htr_pos, _⟩ :=
    trace_pos_and_maxEigval_pos_of_ne_zero (Matrix.posSemidef_vecMulVec_self_star v) (by
      intro hW0
      apply hv
      ext i
      have hii := congrFun (congrFun hW0 i) i
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, RCLike.star_def,
        Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero] at hii
      exact hii)
  rw [srocrRatioUpdate_def, srocrMaxEigval_def,
    PaperLib.Matrix.eigenvalues₀_zero_vecMulVec_self_star_eq_re_trace, RCLike.re_to_complex,
    div_self htr_pos.ne', add_zero, min_self]

private lemma witness_vecMulVec_two_two_sq :
    Matrix.vecMulVec (![2, 2] : Fin 2 → ℂ) (star ![2, 2]) *
        Matrix.vecMulVec (![2, 2] : Fin 2 → ℂ) (star ![2, 2]) =
      (8 : ℂ) • Matrix.vecMulVec (![2, 2] : Fin 2 → ℂ) (star ![2, 2]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

/-- Initial feasible RSMA precoder configuration (`ω = 288`) on `witnessNetwork`. -/
noncomputable def witnessAlg1Prec0 : RsmaPrecoders 2 2 where
  wC := ![1, 1]
  wP := ![ ![1 / 4, 1 / 4], ![1 / 4, 1 / 4] ]
  w0 := ![0, 0]
  c := ![1 / 2, 1 / 2]

lemma witnessAlg1Prec0_def :
    witnessAlg1Prec0 = {
      wC := ![1, 1]
      wP := ![ ![1 / 4, 1 / 4], ![1 / 4, 1 / 4] ]
      w0 := ![0, 0]
      c := ![1 / 2, 1 / 2]
    } := by
  rfl

/-- Power-saturating optimal RSMA precoder configuration ($\mathbf{Q} = 5\mathbf{1}\mathbf{1}^T$,
$\mathrm{Tr}(\mathbf{Q}) = 10 = P_{\max}$) on `witnessNetwork` and `witnessStarRis`. -/
noncomputable def witnessOptPrec : RsmaPrecoders 2 2 where
  wC := ![11 / 5, 11 / 5]
  wP := ![ ![6 / 25, 6 / 25], ![8 / 25, 8 / 25] ]
  w0 := ![0, 0]
  c := ![1 / 2, 1 / 2]

lemma witnessOptPrec_def :
    witnessOptPrec = {
      wC := ![11 / 5, 11 / 5]
      wP := ![ ![6 / 25, 6 / 25], ![8 / 25, 8 / 25] ]
      w0 := ![0, 0]
      c := ![1 / 2, 1 / 2]
    } := by
  rfl

private lemma witnessAlg1Prec0_feasiblePA :
    FeasiblePA witnessNetwork witnessStarRis witnessAlg1Prec0 := by
  rw [feasiblePA_iff, sum_le_minCommonRate_iff]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by fin_cases k <;> norm_num [witnessAlg1Prec0_def],
    witnessStarRis_energyConserving⟩
  · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
    simp [witnessAlg1Prec0_def, witnessNetwork_def, Fin.sum_univ_two]
    norm_num
  · have hlog : (1 : ℝ) ≤ Real.logb 2 (89 / 17) := by
      rw [show (1 : ℝ) = Real.logb 2 2 by simp]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    fin_cases k <;> dsimp <;> rw [commonRate_apply]
    · rw [witness_effGt0]
      simp only [witnessAlg1Prec0_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      exact hlog
    · rw [witness_effGt1]
      simp only [witnessAlg1Prec0_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      exact hlog
  · have hpr : 0 ≤ privateRate witnessNetwork witnessStarRis witnessAlg1Prec0 k :=
      privateRate_nonneg witnessNetwork witnessStarRis witnessAlg1Prec0 k
        (by fin_cases k <;> norm_num [witnessNetwork_def])
    fin_cases k <;> simp only [witnessAlg1Prec0_def, witnessNetwork_def] at hpr ⊢ <;>
      norm_num at hpr ⊢ <;> linarith

/-- `witnessAlg1Prec0.toSdrPrecoders` satisfies `FeasiblePB1Sdr` at `witnessStarRis`. -/
theorem witnessAlg1Prec0_feasiblePB1Sdr :
    FeasiblePB1Sdr witnessNetwork witnessStarRis witnessAlg1Prec0.toSdrPrecoders :=
  (feasiblePB1RankLeOne_iff.mp ((feasiblePB1RankLeOne_toSdrPrecoders_iff witnessNetwork
    witnessStarRis_energyConserving witnessAlg1Prec0).mp witnessAlg1Prec0_feasiblePA)).1

private lemma witnessOptPrec_feasiblePA_starRis :
    FeasiblePA witnessNetwork witnessStarRis witnessOptPrec := by
  rw [feasiblePA_iff, sum_le_minCommonRate_iff]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by fin_cases k <;> norm_num [witnessOptPrec_def],
    witnessStarRis_energyConserving⟩
  · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
    simp [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two]
    norm_num
  · have hlog : (1 : ℝ) ≤ Real.logb 2 (1150 / 61) := by
      rw [show (1 : ℝ) = Real.logb 2 2 by simp]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    fin_cases k <;> dsimp <;> rw [commonRate_apply]
    · rw [witness_effGt0]
      simp only [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      exact hlog
    · rw [witness_effGt1]
      simp only [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      exact hlog
  · have hpr : 0 ≤ privateRate witnessNetwork witnessStarRis witnessOptPrec k :=
      privateRate_nonneg witnessNetwork witnessStarRis witnessOptPrec k
        (by fin_cases k <;> norm_num [witnessNetwork_def])
    fin_cases k <;> simp only [witnessOptPrec_def, witnessNetwork_def] at hpr ⊢ <;>
      norm_num at hpr ⊢ <;> linarith

/-- Initial canonical active SROCR state (`Alg1State.init`) at `witnessAlg1Prec0.toSdrPrecoders`. -/
noncomputable def witnessAlg1State0 : Alg1State witnessNetwork witnessStarRis :=
  Alg1State.init witnessNetwork witnessStarRis witnessAlg1Prec0.toSdrPrecoders (by
    rw [RsmaPrecoders.toSdrPrecoders_w0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAlg1Prec0_def])
    witnessAlg1Prec0.toSdrPrecoders_isPsd

/-- Optimal updated active SROCR state (`Alg1State witnessNetwork witnessStarRis`) at
`witnessOptPrec.toSdrPrecoders`. -/
noncomputable def witnessAlg1State1 : Alg1State witnessNetwork witnessStarRis where
  sdr := witnessOptPrec.toSdrPrecoders
  a := witnessAlg1State0.a
  b := witnessAlg1State0.b
  tauC := 1
  tauP := ![1, 1]
  deltaC := 0
  deltaP := ![0, 0]
  w0_eq_zero := by
    rw [RsmaPrecoders.toSdrPrecoders_w0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessOptPrec_def]
  isPsd := witnessOptPrec.toSdrPrecoders_isPsd

@[simp] lemma witnessAlg1State0_sdr : witnessAlg1State0.sdr = witnessAlg1Prec0.toSdrPrecoders := by
  simp [witnessAlg1State0]

lemma witnessAlg1State0_eq (hw0 : witnessAlg1Prec0.toSdrPrecoders.w0 = 0)
    (hpsd : witnessAlg1Prec0.toSdrPrecoders.IsPsd) :
    witnessAlg1State0 =
      Alg1State.init witnessNetwork witnessStarRis witnessAlg1Prec0.toSdrPrecoders hw0 hpsd := by
  rfl

@[simp] lemma witnessAlg1State1_sdr : witnessAlg1State1.sdr = witnessOptPrec.toSdrPrecoders := by
  rfl

lemma witnessOptPrec_toSdrPrecoders_w0 : witnessOptPrec.toSdrPrecoders.w0 = 0 := by
  exact witnessAlg1State1.w0_eq_zero

private lemma witnessAlg1State0_a_eq (k : Fin 2) :
    witnessAlg1State0.a k = Real.logb 2 (89 / 8) := by
  rw [witnessAlg1State0, Alg1State.init_a]
  dsimp only
  rw [gtChannelOuter_def]
  fin_cases k <;>
    [erw [witness_effGt0]; erw [witness_effGt1]] <;>
    · simp only [RsmaPrecoders.toSdrPrecoders_wC, RsmaPrecoders.toSdrPrecoders_wP,
        witnessAlg1Prec0_def, witnessNetwork_def, trace_vecMulVec_mul, Fin.sum_univ_two,
        Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

private lemma witnessAlg1State0_b_eq (k : Fin 2) :
    witnessAlg1State0.b k = Real.logb 2 (17 / 8) := by
  rw [witnessAlg1State0, Alg1State.init_b]
  dsimp only
  rw [gtChannelOuter_def]
  fin_cases k <;> dsimp
  · erw [witness_effGt0]
    have her : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ((Matrix.vecMulVec (![2, 1] : Fin 2 → ℂ) (star ![2, 1]) *
          witnessAlg1Prec0.toSdrPrecoders.wP j).trace).re) = 9 / 16 := by
      rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
      simp only [RsmaPrecoders.toSdrPrecoders_wP, witnessAlg1Prec0_def, trace_vecMulVec_mul,
        Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [her]
    simp only [RsmaPrecoders.toSdrPrecoders_wP, witnessAlg1Prec0_def, witnessNetwork_def,
      trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · erw [witness_effGt1]
    have her : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
        ((Matrix.vecMulVec (![1, 2] : Fin 2 → ℂ) (star ![1, 2]) *
          witnessAlg1Prec0.toSdrPrecoders.wP j).trace).re) = 9 / 16 := by
      rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
      simp only [RsmaPrecoders.toSdrPrecoders_wP, witnessAlg1Prec0_def, trace_vecMulVec_mul,
        Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [her]
    simp only [RsmaPrecoders.toSdrPrecoders_wP, witnessAlg1Prec0_def, witnessNetwork_def,
      trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

private lemma witness_clutter_starRis_trace (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ((clutterSensingMatrix witnessNetwork witnessStarRis Q + 1).trace).re = 2 := by
  rw [clutterSensingMatrix_def, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
    Complex.re_sum, Fin.sum_univ_one]
  dsimp only
  rw [witness_effScatter]
  have hzero : Matrix.vecMulVec (![0, 0] : Fin 2 → ℂ) (star ![0, 0]) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  simp [hzero]

private lemma witness_target_starRis_eq (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    ((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re =
      8 * (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ (Q *ᵥ (![4, 4] : Fin 2 → ℂ))).re := by
  have hA0h :
      (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0)ᴴ *ᵥ
        (![2, 2] : Fin 2 → ℂ) = ![4, 4] := by
    ext n
    fin_cases n <;>
      simp [targetResponse_def, ulaSteering_apply, witnessNetwork_def, Matrix.mulVec,
        Matrix.vecMulVec_apply, dotProduct] <;>
      ring
  rw [targetSensingMatrix_def]
  dsimp only
  rw [witness_effTarget, witness_vecMulVec_two_two_sq, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, trace_vecMulVec_mul,
    star_dotProduct_conj_mulVec, hA0h,
    show (1 / witnessNetwork.sigmaSqr : ℝ) = 1 by norm_num [witnessNetwork_def], one_mul]
  simp [Complex.mul_re]

private lemma witness_target_starRis_le {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosSemidef)
    (hp : (Q.trace).re ≤ 10) :
    ((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re ≤ 2560 := by
  rw [witness_target_starRis_eq]
  have hray := re_dotProduct_mulVec_le_trace_mul_normSq hQ (![4, 4] : Fin 2 → ℂ)
  have hnorm : (∑ n : Fin 2, Complex.normSq ((![4, 4] : Fin 2 → ℂ) n)) = 32 := by
    simp [Fin.sum_univ_two]
    norm_num
  rw [hnorm] at hray
  nlinarith

lemma witnessOptPrec_transmitCov_eq :
    witnessOptPrec.transmitCov =
      (5 : ℂ) • Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) := by
  rw [RsmaPrecoders.transmitCov_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessOptPrec_def] <;> norm_num

private lemma witnessAlg1Prec0_transmitCov_eq :
    witnessAlg1Prec0.transmitCov =
      (9 / 8 : ℂ) • Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) := by
  rw [RsmaPrecoders.transmitCov_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessAlg1Prec0_def] <;> norm_num

/-- `witnessAlg1State0 → witnessAlg1State1` is a valid solvable-subproblem step (`Alg1Step`)
achieving the global minimum of `dinkelbachObj` over `pb1SubproblemSet`. -/
theorem witness_alg1Step :
    Alg1Step witnessNetwork witnessStarRis witnessAlg1State0 witnessAlg1State1 := by
  rw [alg1Step_iff]
  have hvC1 : witnessOptPrec.wC ≠ 0 := fun h ↦ by
    have := congrFun h 0; norm_num [witnessOptPrec_def] at this
  have hvP : ∀ k : Fin 2, witnessOptPrec.wP k ≠ 0 := fun k h ↦ by
    fin_cases k
    · have := congrFun h 0; norm_num [witnessOptPrec_def] at this
    · have := congrFun h 1; norm_num [witnessOptPrec_def] at this
  have hAt0 : ((targetSensingMatrix witnessNetwork witnessStarRis
      witnessAlg1State0.sdr.transmitCov).trace).re = 576 := by
    rw [witness_target_starRis_eq,
      show witnessAlg1State0.sdr = witnessAlg1Prec0.toSdrPrecoders from by
        simp [witnessAlg1State0],
      RsmaPrecoders.toSdrPrecoders_transmitCov, witnessAlg1Prec0_transmitCov_eq,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((9 / 8 : ℂ) * (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ
        (Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) *ᵥ ![4, 4]))).re = 72 by
        simp [dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec, Fin.sum_univ_two]
        norm_num]
    norm_num
  have hAt1 : ((targetSensingMatrix witnessNetwork witnessStarRis
      witnessAlg1State1.sdr.transmitCov).trace).re = 2560 := by
    rw [witness_target_starRis_eq, show witnessAlg1State1.sdr = witnessOptPrec.toSdrPrecoders
      from rfl, RsmaPrecoders.toSdrPrecoders_transmitCov, witnessOptPrec_transmitCov_eq,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((5 : ℂ) * (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ
        (Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) *ᵥ ![4, 4]))).re = 320 by
        simp [dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec, Fin.sum_univ_two]
        norm_num]
    norm_num
  have hsub : FeasiblePB1Subproblem witnessNetwork witnessStarRis witnessAlg1State0.sdr
      witnessAlg1State0.a witnessAlg1State0.b
      (srocrMaxEigvec witnessAlg1State0.sdr.wC
        (SdrPrecoders.isPsd_iff.mp witnessAlg1State0.isPsd).1.isHermitian)
      (fun k ↦ srocrMaxEigvec (witnessAlg1State0.sdr.wP k)
        ((SdrPrecoders.isPsd_iff.mp witnessAlg1State0.isPsd).2.1 k).isHermitian)
      witnessAlg1State0.tauC witnessAlg1State0.tauP
      witnessAlg1State1.sdr witnessAlg1State1.a witnessAlg1State1.b := by
    rw [feasiblePB1Subproblem_def]
    have hc1 : ∀ k : Fin 2, 0 ≤ witnessAlg1State1.sdr.c k := fun k ↦ by
      fin_cases k <;> norm_num [witnessAlg1State1, witnessOptPrec_def]
    have hpow1 : witnessAlg1State1.sdr.totalPower ≤ witnessNetwork.pMax := by
      rw [show witnessAlg1State1.sdr = witnessOptPrec.toSdrPrecoders from rfl,
        RsmaPrecoders.toSdrPrecoders_totalPower, RsmaPrecoders.totalPower_eq_sum_normSq]
      simp [witnessOptPrec_def, witnessNetwork_def, Fin.sum_univ_two]
      norm_num
    have hpow_a : ∀ k : Fin 2, (2 : ℝ) ^ witnessAlg1State0.a k = 89 / 8 := fun k ↦ by
      rw [witnessAlg1State0_a_eq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    have hpow_b : ∀ k : Fin 2, (2 : ℝ) ^ witnessAlg1State0.b k = 17 / 8 := fun k ↦ by
      rw [witnessAlg1State0_b_eq, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    have hsumc : (∑ j : Fin 2, witnessAlg1State1.sdr.c j) = 1 := by
      simp [witnessAlg1State1, witnessOptPrec_def, Fin.sum_univ_two]
      norm_num
    have hsumc0 : (∑ j : Fin 2, witnessAlg1State0.sdr.c j) = 1 := by
      simp [witnessAlg1State0, Alg1State.init_sdr, witnessAlg1Prec0_def, Fin.sum_univ_two]
      norm_num
    have hr1 : ∀ k : Fin 2,
        let Hk := gtChannelOuter witnessNetwork witnessStarRis k
        let Tc := ((Hk * witnessAlg1State1.sdr.wC).trace).re
        let Tp := ∑ i : Fin 2, ((Hk * witnessAlg1State1.sdr.wP i).trace).re
        let Tpk := ((Hk * witnessAlg1State1.sdr.wP k).trace).re
        let TpNotk := ∑ j ∈ Finset.univ.erase k, ((Hk * witnessAlg1State1.sdr.wP j).trace).re
        let ρk := 1 / witnessNetwork.sigmaSq k
        slackCommonNumCond ρk Tc Tp (witnessAlg1State1.a k) ∧
          taylorCommonDenCond ρk Tp (∑ j : Fin 2, witnessAlg1State1.sdr.c j)
            (witnessAlg1State1.a k) (witnessAlg1State0.a k)
            (∑ j : Fin 2, witnessAlg1State0.sdr.c j) ∧
          slackPrivateNumCond ρk Tpk TpNotk (witnessAlg1State1.b k) ∧
          taylorPrivateDenCond ρk TpNotk (witnessNetwork.rateTh k)
            (witnessAlg1State1.sdr.c k) (witnessAlg1State1.b k)
            (witnessAlg1State0.b k) (witnessAlg1State0.sdr.c k) := by
      intro k
      dsimp only
      have ha_eq : witnessAlg1State1.a k = witnessAlg1State0.a k := rfl
      have hb_eq : witnessAlg1State1.b k = witnessAlg1State0.b k := rfl
      have hc_eq : witnessAlg1State1.sdr.c k = witnessAlg1State0.sdr.c k := by
        fin_cases k <;> simp [witnessAlg1State1, witnessAlg1State0, Alg1State.init_sdr,
          witnessOptPrec_def, witnessAlg1Prec0_def]
      rw [slackCommonNumCond_iff, taylorCommonDenCond_iff, slackPrivateNumCond_iff,
        taylorPrivateDenCond_iff, ha_eq, hb_eq, hc_eq, hsumc, hsumc0, hpow_a k]
      have hpow_bc : (2 : ℝ) ^ (witnessAlg1State0.b k + witnessAlg1State0.sdr.c k -
          witnessNetwork.rateTh k) = 17 / 8 := by
        have hcr : witnessAlg1State0.sdr.c k - witnessNetwork.rateTh k = 0 := by
          fin_cases k <;> norm_num [witnessAlg1State0, Alg1State.init_sdr, witnessAlg1Prec0_def,
            witnessNetwork_def]
        rw [show witnessAlg1State0.b k + witnessAlg1State0.sdr.c k - witnessNetwork.rateTh k =
          witnessAlg1State0.b k + (witnessAlg1State0.sdr.c k - witnessNetwork.rateTh k) by ring,
          hcr, add_zero, hpow_b k]
      have hpow_ac : (2 : ℝ) ^ (witnessAlg1State0.a k - (1 : ℝ)) = 89 / 16 := by
        rw [Real.rpow_sub (by norm_num), hpow_a k]
        norm_num
      rw [hpow_ac, hpow_bc, hpow_b k]
      fin_cases k <;> dsimp <;> rw [gtChannelOuter_def]
      · erw [witness_effGt0]
        have her : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
            ((Matrix.vecMulVec (![2, 1] : Fin 2 → ℂ) (star ![2, 1]) *
              witnessAlg1State1.sdr.wP j).trace).re) = 576 / 625 := by
          rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
          simp only [witnessAlg1State1, RsmaPrecoders.toSdrPrecoders_wP, witnessOptPrec_def,
            trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        rw [her]
        simp only [witnessAlg1State1, RsmaPrecoders.toSdrPrecoders_wC,
          RsmaPrecoders.toSdrPrecoders_wP, witnessOptPrec_def, witnessNetwork_def,
          trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      · erw [witness_effGt1]
        have her : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
            ((Matrix.vecMulVec (![1, 2] : Fin 2 → ℂ) (star ![1, 2]) *
              witnessAlg1State1.sdr.wP j).trace).re) = 324 / 625 := by
          rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
          simp only [witnessAlg1State1, RsmaPrecoders.toSdrPrecoders_wP, witnessOptPrec_def,
            trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
        rw [her]
        simp only [witnessAlg1State1, RsmaPrecoders.toSdrPrecoders_wC,
          RsmaPrecoders.toSdrPrecoders_wP, witnessOptPrec_def, witnessNetwork_def,
          trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
    have hsC : srocrConstraint
        (srocrMaxEigvec witnessAlg1State0.sdr.wC
          (SdrPrecoders.isPsd_iff.mp witnessAlg1State0.isPsd).1.isHermitian)
        witnessAlg1State0.tauC witnessAlg1State1.sdr.wC := by
      rw [srocrConstraint_iff]
      simp only [witnessAlg1State0, Alg1State.init_tauC, zero_mul]
      exact (SdrPrecoders.isPsd_iff.mp witnessAlg1State1.isPsd).1.re_dotProduct_nonneg _
    have hsP : ∀ k : Fin 2, srocrConstraint
        (srocrMaxEigvec (witnessAlg1State0.sdr.wP k)
          ((SdrPrecoders.isPsd_iff.mp witnessAlg1State0.isPsd).2.1 k).isHermitian)
        (witnessAlg1State0.tauP k) (witnessAlg1State1.sdr.wP k) := fun k ↦ by
      rw [srocrConstraint_iff]
      simp only [witnessAlg1State0, Alg1State.init_tauP, zero_mul]
      exact ((SdrPrecoders.isPsd_iff.mp witnessAlg1State1.isPsd).2.1 k).re_dotProduct_nonneg _
    exact ⟨witnessAlg1State1.w0_eq_zero, hpow1, witnessAlg1State1.isPsd, hc1, hr1, hsC, hsP⟩
  refine ⟨Or.inl ⟨hsub, ?_, by simp [witnessAlg1State1, witnessAlg1State0],
      by ext k; fin_cases k <;> simp [witnessAlg1State1, witnessAlg1State0]⟩, ?_, ?_⟩
  · intro s hs
    rw [mem_pb1SubproblemSet_iff] at hs
    rcases hs with ⟨a', b', hs'⟩
    rw [feasiblePB1Subproblem_def] at hs'
    rcases hs' with ⟨_, hp, hpsd, _⟩
    have hpQ : (s.transmitCov.trace).re ≤ 10 := by
      simpa [SdrPrecoders.totalPower_def, witnessNetwork_def] using hp
    have hle := witness_target_starRis_le hpsd.posSemidef_transmitCov hpQ
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [dinkelbachObj_def, dinkelbachObj_def, witness_clutter_starRis_trace,
      witness_clutter_starRis_trace, hAt1]
    linarith
  · exact (srocrRatioUpdate_eq_one_of_eq_vecMulVec _ hvC1
      (RsmaPrecoders.toSdrPrecoders_wC witnessOptPrec)).symm
  · intro k
    have htau : witnessAlg1State1.tauP k = 1 := by fin_cases k <;> rfl
    have hdel : witnessAlg1State1.deltaP k = 0 := by fin_cases k <;> rfl
    rw [htau, hdel]
    exact (srocrRatioUpdate_eq_one_of_eq_vecMulVec _ (hvP k)
      (RsmaPrecoders.toSdrPrecoders_wP witnessOptPrec k)).symm

/-- Exact sensing SINR improvement of `witness_alg1Step` (`288 < 1280`). -/
theorem witness_alg1Step_sinr :
    sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State0.sdr.transmitCov = 288 ∧
      sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State1.sdr.transmitCov = 1280 ∧
      witnessAlg1State0.sdr ≠ witnessAlg1State1.sdr := by
  have hAt0 : ((targetSensingMatrix witnessNetwork witnessStarRis
      witnessAlg1State0.sdr.transmitCov).trace).re = 576 := by
    rw [witness_target_starRis_eq,
      show witnessAlg1State0.sdr = witnessAlg1Prec0.toSdrPrecoders from by
        simp [witnessAlg1State0],
      RsmaPrecoders.toSdrPrecoders_transmitCov, witnessAlg1Prec0_transmitCov_eq,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((9 / 8 : ℂ) * (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ
        (Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) *ᵥ ![4, 4]))).re = 72 by
        simp [dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec, Fin.sum_univ_two]
        norm_num]
    norm_num
  have hAt1 : ((targetSensingMatrix witnessNetwork witnessStarRis
      witnessAlg1State1.sdr.transmitCov).trace).re = 2560 := by
    rw [witness_target_starRis_eq, show witnessAlg1State1.sdr = witnessOptPrec.toSdrPrecoders
      from rfl, RsmaPrecoders.toSdrPrecoders_transmitCov, witnessOptPrec_transmitCov_eq,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      show ((5 : ℂ) * (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ
        (Matrix.vecMulVec (![1, 1] : Fin 2 → ℂ) (star ![1, 1]) *ᵥ ![4, 4]))).re = 320 by
        simp [dotProduct, Matrix.vecMulVec_apply, Matrix.mulVec, Fin.sum_univ_two]
        norm_num]
    norm_num
  have hom0 :
      sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State0.sdr.transmitCov = 288 := by
    rw [sensingSinrCov_eq_trace_div _ _ _ (by norm_num [witnessNetwork_def]),
      witness_clutter_starRis_trace, hAt0]
    norm_num
  have hom1 :
      sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State1.sdr.transmitCov = 1280 := by
    rw [sensingSinrCov_eq_trace_div _ _ _ (by norm_num [witnessNetwork_def]),
      witness_clutter_starRis_trace, hAt1]
    norm_num
  refine ⟨hom0, hom1, fun h ↦ ?_⟩
  have hne : sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State0.sdr.transmitCov ≠
      sensingSinrCov witnessNetwork witnessStarRis witnessAlg1State1.sdr.transmitCov := by
    rw [hom0, hom1]; norm_num
  exact hne (by rw [h])

end ActiveAlgorithmWitnesses

end Papers.arxiv_2411_09154
