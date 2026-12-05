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

public import Papers.arxiv_2411_09154.Benchmarks

/-!
# Non-Degenerate Intended-Domain Joint Feasibility and Benchmark Witnesses

Concrete non-degenerate multi-antenna ($N = 2$), multi-element ($M = 2$), multi-user ($K = 2$),
clutter-scatterer ($I = 1$) intended-domain witnesses establishing joint satisfiability of
`IsacNetwork.WellPosed`, `StarRisElements.EnergyConserving`, `FeasiblePA`, strictly positive radar
output sensing SINR (`0 < sensingSinr`), and all six Section IV-B benchmark schemes for
`arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.witnessNetwork`,
  `Papers.arxiv_2411_09154.witnessStarRis`,
  `Papers.arxiv_2411_09154.witnessPrecoders`: concrete $N = M = K = 2, I = 1$ system, STAR-RIS,
  and RSMA precoder parameters.
- `Papers.arxiv_2411_09154.witnessNetwork_wellPosed`,
  `Papers.arxiv_2411_09154.witnessStarRis_energyConserving`,
  `Papers.arxiv_2411_09154.witness_feasiblePA`,
  `Papers.arxiv_2411_09154.witness_sensingSinr_pos`,
  `Papers.arxiv_2411_09154.witness_benchmarks_nonempty`: joint non-vacuity and positive sensing
  SINR witnesses for $\mathbf{P_A}$ and all Section IV-B benchmark predicates.

## Source correspondence

- Joint optimization problem $\mathbf{P_A}$ (`TCCN-double_column.tex:702-717`) and Section IV-B
  benchmarks (`TCCN-double_column.tex:1574-1648`): `witnessNetwork_wellPosed`,
  `witnessStarRis_energyConserving`, `witness_feasiblePA`, `witness_sensingSinr_pos`,
  `witness_benchmarks_nonempty`.

## Source notes

None in this module.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section Witness

/-- Concrete well-posed multi-antenna ($N=2$), multi-element ($M=2$), multi-user ($K=2$)
STAR-RIS ISAC network with clutter scatterer ($I=1$), power budget $P_{\max} = 10$, and rate
thresholds $R_k^{\mathrm{th}} = 1/2$. -/
noncomputable def witnessNetwork : IsacNetwork 2 2 2 1 where
  hBk := ![ ![1, 0], ![0, 1] ]
  hRk := ![ ![1, 0], ![0, 1] ]
  Hbr := Matrix.of fun _ _ ↦ (Real.sqrt 2 : ℂ)
  hBt := ![1, 1]
  hRt := ![1, 0]
  hBi := ![ ![0, 0] ]
  hRi := ![ ![0, 0] ]
  theta0 := 0
  beta0 := 1
  thetaI := ![1]
  betaI := ![1]
  sigmaSq := ![1, 1]
  sigmaSqr := 1
  pMax := 10
  rateTh := ![1 / 2, 1 / 2]

lemma witnessNetwork_def :
    witnessNetwork = {
      hBk := ![ ![1, 0], ![0, 1] ]
      hRk := ![ ![1, 0], ![0, 1] ]
      Hbr := Matrix.of fun _ _ ↦ (Real.sqrt 2 : ℂ)
      hBt := ![1, 1]
      hRt := ![1, 0]
      hBi := ![ ![0, 0] ]
      hRi := ![ ![0, 0] ]
      theta0 := 0
      beta0 := 1
      thetaI := ![1]
      betaI := ![1]
      sigmaSq := ![1, 1]
      sigmaSqr := 1
      pMax := 10
      rateTh := ![1 / 2, 1 / 2]
    } := by
  rfl

/-- Concrete energy-conserving STAR-RIS configuration ($\beta_m^{\mathrm{t}} =
\beta_m^{\mathrm{r}} = 1/2$, zero phases) for `witnessNetwork`. -/
noncomputable def witnessStarRis : StarRisElements 2 where
  betaT := ![1 / 2, 1 / 2]
  betaR := ![1 / 2, 1 / 2]
  thetaT := ![0, 0]
  thetaR := ![0, 0]

lemma witnessStarRis_def :
    witnessStarRis = {
      betaT := ![1 / 2, 1 / 2]
      betaR := ![1 / 2, 1 / 2]
      thetaT := ![0, 0]
      thetaR := ![0, 0]
    } := by
  rfl

/-- Concrete active RSMA precoders ($\bm{\varpi}_c = [1,1]^T$, $\bm{\varpi}_{\mathrm{p},1} =
[1,0]^T$, $\bm{\varpi}_{\mathrm{p},2} = [0,1]^T$, $\bm{\varpi}_0 = 0$, $c_1 = c_2 = 1/2$) for
`witnessNetwork`. -/
noncomputable def witnessPrecoders : RsmaPrecoders 2 2 where
  wC := ![1, 1]
  wP := ![ ![1, 0], ![0, 1] ]
  w0 := ![0, 0]
  c := ![1 / 2, 1 / 2]

lemma witnessPrecoders_def :
    witnessPrecoders = {
      wC := ![1, 1]
      wP := ![ ![1, 0], ![0, 1] ]
      w0 := ![0, 0]
      c := ![1 / 2, 1 / 2]
    } := by
  rfl

/-- Effective BS-to-user communication channel for user `0` on `witnessNetwork` and
`witnessStarRis`. -/
lemma witness_effGt0 :
    effectiveGtChannel witnessNetwork witnessStarRis 0 = ![2, 1] := by
  ext n
  fin_cases n <;>
    simp [witnessNetwork_def, witnessStarRis_def, Matrix.mulVec, dotProduct]
  ring

/-- Effective BS-to-user communication channel for user `1` on `witnessNetwork` and
`witnessStarRis`. -/
lemma witness_effGt1 :
    effectiveGtChannel witnessNetwork witnessStarRis 1 = ![1, 2] := by
  ext n
  fin_cases n <;>
    simp [witnessNetwork_def, witnessStarRis_def, Matrix.mulVec, dotProduct]
  ring

/-- Effective BS-to-target sensing channel on `witnessNetwork` and `witnessStarRis`. -/
lemma witness_effTarget :
    effectiveTargetChannel witnessNetwork witnessStarRis = ![2, 2] := by
  ext n
  fin_cases n <;>
    simp [witnessNetwork_def, witnessStarRis_def, Matrix.mulVec, dotProduct] <;>
    ring

/-- Effective BS-to-clutter scatterer channel on `witnessNetwork` and `witnessStarRis`. -/
lemma witness_effScatter :
    effectiveScatterChannel witnessNetwork witnessStarRis 0 = ![0, 0] := by
  ext n
  fin_cases n <;>
    simp [witnessNetwork_def, witnessStarRis_def, Matrix.mulVec, dotProduct]

/-- `witnessNetwork` satisfies all physical well-posedness conditions (`WellPosed`). -/
theorem witnessNetwork_wellPosed : witnessNetwork.WellPosed := by
  rw [IsacNetwork.wellPosed_iff]
  refine ⟨fun k ↦ ?_, by norm_num [witnessNetwork_def], by norm_num [witnessNetwork_def],
    fun i ↦ ?_⟩
  · fin_cases k <;> norm_num [witnessNetwork_def]
  · fin_cases i; norm_num [witnessNetwork_def]

/-- `witnessStarRis` satisfies energy conservation (`EnergyConserving`). -/
theorem witnessStarRis_energyConserving : witnessStarRis.EnergyConserving := by
  rw [StarRisElements.energyConserving_iff]
  intro m
  fin_cases m <;>
    refine ⟨by norm_num [witnessStarRis_def], by norm_num [witnessStarRis_def],
      by norm_num [witnessStarRis_def], by norm_num [witnessStarRis_def], by positivity,
      by norm_num [witnessStarRis_def], by positivity⟩

/-- `(witnessStarRis, witnessPrecoders)` is jointly feasible (`FeasiblePA`) on `witnessNetwork`. -/
theorem witness_feasiblePA : FeasiblePA witnessNetwork witnessStarRis witnessPrecoders := by
  rw [feasiblePA_iff, sum_le_minCommonRate_iff]
  refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, witnessStarRis_energyConserving⟩
  · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
    simp [witnessPrecoders_def, witnessNetwork_def, Fin.sum_univ_two]
    norm_num
  · fin_cases k <;> dsimp
    · rw [commonRate_apply, witness_effGt0]
      simp only [witnessPrecoders_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      rw [show (1 : ℝ) = Real.logb 2 2 by simp]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    · rw [commonRate_apply, witness_effGt1]
      simp only [witnessPrecoders_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      rw [show (1 : ℝ) = Real.logb 2 2 by simp]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  · fin_cases k <;> dsimp
    · rw [privateRate_apply, witness_effGt0]
      dsimp only
      have hsum_er : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
          Complex.normSq (star (![2, 1] : Fin 2 → ℂ) ⬝ᵥ witnessPrecoders.wP j)) = 1 := by
        rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
        simp [witnessPrecoders_def, Fin.sum_univ_two, dotProduct, Pi.star_apply]
      rw [hsum_er]
      simp only [witnessPrecoders_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      have hlog : (1 : ℝ) ≤ Real.logb 2 3 := by
        rw [show (1 : ℝ) = Real.logb 2 2 by simp]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      linarith
    · rw [privateRate_apply, witness_effGt1]
      dsimp only
      have hsum_er : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
          Complex.normSq (star (![1, 2] : Fin 2 → ℂ) ⬝ᵥ witnessPrecoders.wP j)) = 1 := by
        rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
        simp [witnessPrecoders_def, Fin.sum_univ_two, dotProduct, Pi.star_apply]
      rw [hsum_er]
      simp only [witnessPrecoders_def, witnessNetwork_def, Fin.sum_univ_two, dotProduct,
        Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      have hlog : (1 : ℝ) ≤ Real.logb 2 3 := by
        rw [show (1 : ℝ) = Real.logb 2 2 by simp]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      linarith
  · fin_cases k <;> norm_num [witnessPrecoders_def]

/-- `(witnessStarRis, witnessPrecoders)` achieves strictly positive radar output sensing SINR
(`0 < sensingSinr witnessNetwork witnessStarRis witnessPrecoders`). -/
theorem witness_sensingSinr_pos :
    0 < sensingSinr witnessNetwork witnessStarRis witnessPrecoders := by
  rw [sensingSinr_def, sensingSinrCov_def]
  dsimp only
  have hden :
      ((∑ i : Fin 1,
          let hI := effectiveScatterChannel witnessNetwork witnessStarRis i
          let Ai := targetResponse 2 (witnessNetwork.betaI i) (witnessNetwork.thetaI i)
          (Matrix.vecMulVec hI (star hI) * (Ai * witnessPrecoders.transmitCov * Aiᴴ)).trace *
            ((∑ n : Fin 2, Complex.normSq (hI n) : ℝ) : ℂ)) +
        (witnessNetwork.sigmaSqr : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 2 := by
    rw [Fin.sum_univ_one]
    dsimp only
    rw [witness_effScatter]
    simp [witnessNetwork_def]
  have hnum :
      (∑ n : Fin 2, Complex.normSq (effectiveTargetChannel witnessNetwork witnessStarRis n)) *
        ((Matrix.vecMulVec (effectiveTargetChannel witnessNetwork witnessStarRis)
            (star (effectiveTargetChannel witnessNetwork witnessStarRis)) *
            (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0 *
              witnessPrecoders.transmitCov *
              (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0)ᴴ)).trace).re = 768 := by
    rw [witness_effTarget, trace_vecMulVec_mul, star_dotProduct_conj_mulVec]
    have hA0h :
        (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0)ᴴ *ᵥ
          (![2, 2] : Fin 2 → ℂ) = ![4, 4] := by
      ext n
      fin_cases n <;>
        simp [targetResponse_def, ulaSteering_apply, witnessNetwork_def, Matrix.mulVec,
          Matrix.vecMulVec_apply, dotProduct] <;>
        ring
    rw [hA0h]
    have hQquad :
        (star (![4, 4] : Fin 2 → ℂ) ⬝ᵥ
          (witnessPrecoders.transmitCov *ᵥ (![4, 4] : Fin 2 → ℂ))).re = 96 := by
      rw [RsmaPrecoders.transmitCov_def]
      simp only [Matrix.add_mulVec, dotProduct_add, Fin.sum_univ_two, witnessPrecoders_def]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hQquad]
    simp [Fin.sum_univ_two]
    norm_num
  rw [hnum, hden]
  norm_num

/-- Concrete non-degenerate benchmark witnesses on `witnessNetwork` ($N = M = K = 2, I = 1$):
`FeasibleRsmaNoSensing`, `FeasibleSdma`, `FeasibleNoma`, `StarRisElements.IsTraditionalRis`,
`FeasibleRandomRis`, and `StarRisElements.IsNonRis` are all jointly satisfiable on well-posed
intended-domain carriers. -/
theorem witness_benchmarks_nonempty :
    FeasibleRsmaNoSensing witnessNetwork witnessStarRis witnessPrecoders ∧
      (∃ prec : RsmaPrecoders 2 2, FeasibleSdma witnessNetwork witnessStarRis prec) ∧
      (∃ wP : Fin 2 → Fin 2 → ℂ, ∃ w0 : Fin 2 → ℂ, ∃ π : Equiv.Perm (Fin 2),
        FeasibleNoma witnessNetwork witnessStarRis wP w0 π) ∧
      (∃ ΦTrad : StarRisElements 2, ΦTrad.IsTraditionalRis 2) ∧
      FeasibleRandomRis witnessNetwork witnessStarRis witnessStarRis witnessPrecoders ∧
      (∃ ΦNon : StarRisElements 2, ΦNon.IsNonRis) := by
  have hlog23 : (1 : ℝ) ≤ Real.logb 2 3 := by
    rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hrsma : FeasibleRsmaNoSensing witnessNetwork witnessStarRis witnessPrecoders := by
    rw [feasibleRsmaNoSensing_iff]
    refine ⟨witness_feasiblePA, ?_⟩
    ext i
    fin_cases i <;> simp [witnessPrecoders_def]
  have hsdma : ∃ prec : RsmaPrecoders 2 2, FeasibleSdma witnessNetwork witnessStarRis prec := by
    let precSdma : RsmaPrecoders 2 2 :=
      { wC := 0, wP := ![ ![1, 0], ![0, 1] ], w0 := 0, c := ![0, 0] }
    refine ⟨precSdma, (feasibleSdma_iff _ _ _).mpr ⟨?_, rfl, fun k ↦ by fin_cases k <;> rfl⟩⟩
    rw [feasiblePA_iff, sum_le_minCommonRate_iff]
    refine ⟨?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ by fin_cases k <;> rfl,
      witnessStarRis_energyConserving⟩
    · rw [RsmaPrecoders.totalPower_eq_sum_normSq]
      simp [precSdma, witnessNetwork_def, Fin.sum_univ_two]
      norm_num
    · have hsumc : (∑ j : Fin 2, precSdma.c j) = 0 := by simp [precSdma]
      rw [hsumc, commonRate_apply]
      dsimp only
      have hc0 : star (effectiveGtChannel witnessNetwork witnessStarRis k) ⬝ᵥ precSdma.wC = 0 := by
        simp [precSdma]
      rw [hc0]
      simp [Real.logb_one]
    · fin_cases k <;> dsimp
      · rw [privateRate_apply, witness_effGt0]
        dsimp only
        have her : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
            Complex.normSq (star (![2, 1] : Fin 2 → ℂ) ⬝ᵥ precSdma.wP j)) = 1 := by
          rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
          simp [precSdma, Fin.sum_univ_two, dotProduct, Pi.star_apply]
        rw [her]
        simp only [precSdma, witnessNetwork_def, Fin.sum_univ_two, dotProduct, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        linarith
      · rw [privateRate_apply, witness_effGt1]
        dsimp only
        have her : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
            Complex.normSq (star (![1, 2] : Fin 2 → ℂ) ⬝ᵥ precSdma.wP j)) = 1 := by
          rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
          simp [precSdma, Fin.sum_univ_two, dotProduct, Pi.star_apply]
        rw [her]
        simp only [precSdma, witnessNetwork_def, Fin.sum_univ_two, dotProduct, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        linarith
  have hnoma : ∃ wP : Fin 2 → Fin 2 → ℂ, ∃ w0 : Fin 2 → ℂ, ∃ π : Equiv.Perm (Fin 2),
      FeasibleNoma witnessNetwork witnessStarRis wP w0 π := by
    let wPNoma : Fin 2 → Fin 2 → ℂ := ![ ![2, 0], ![0, 1 / 2] ]
    have hgain0 : (∑ n : Fin 2,
        Complex.normSq (effectiveGtChannel witnessNetwork witnessStarRis 0 n)) = 5 := by
      rw [witness_effGt0, Fin.sum_univ_two]
      norm_num
    have hgain1 : (∑ n : Fin 2,
        Complex.normSq (effectiveGtChannel witnessNetwork witnessStarRis 1 n)) = 5 := by
      rw [witness_effGt1, Fin.sum_univ_two]
      norm_num
    refine ⟨wPNoma, 0, Equiv.refl (Fin 2), ?_⟩
    rw [feasibleNoma_iff, isChannelGainSICOrder_iff]
    refine ⟨witnessStarRis_energyConserving, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Equiv.refl_apply, Equiv.refl_apply]
      fin_cases i <;> fin_cases j <;> dsimp
      · exact le_rfl
      · erw [hgain0, hgain1]
      · exact absurd hij (by decide)
      · exact le_rfl
    · simp only [wPNoma, witnessNetwork_def, Fin.sum_univ_two, Pi.zero_apply,
        Complex.normSq_zero, Finset.sum_const_zero, add_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp
      · rw [nomaDecodeRate_apply, Equiv.refl_apply, witness_effGt0]
        have hf' : Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} := by decide
        rw [hf', Finset.sum_singleton, Equiv.refl_apply]
        simp only [wPNoma, Pi.zero_apply, witnessNetwork_def, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        have hlog : (1 : ℝ) ≤ Real.logb 2 (69 / 5) := by
          rw [show (1 : ℝ) = Real.logb 2 2 by simp]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        linarith
      · rw [nomaDecodeRate_apply, Equiv.refl_apply, witness_effGt1]
        have hf' : Finset.univ.filter (fun m : Fin 2 ↦ (0 : Fin 2) < m) = {1} := by decide
        rw [hf', Finset.sum_singleton, Equiv.refl_apply]
        simp only [wPNoma, Pi.zero_apply, witnessNetwork_def, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        linarith
      · exact absurd hij (by decide)
      · rw [nomaDecodeRate_apply, Equiv.refl_apply, witness_effGt1]
        have hf' : Finset.univ.filter (fun m : Fin 2 ↦ (1 : Fin 2) < m) = ∅ := by decide
        rw [hf', Finset.sum_empty]
        simp only [wPNoma, Pi.zero_apply, witnessNetwork_def, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
  have htrad : ∃ ΦTrad : StarRisElements 2, ΦTrad.IsTraditionalRis 2 := by
    let ΦTrad : StarRisElements 2 :=
      { betaT := ![1, 0], betaR := ![0, 1], thetaT := ![0, 0], thetaR := ![0, 0] }
    refine ⟨ΦTrad, (StarRisElements.isTraditionalRis_iff 2 ΦTrad).mpr ⟨fun m ↦ ?_, fun m ↦ ?_⟩⟩
    · fin_cases m <;> simp [ΦTrad]
    · fin_cases m <;> refine ⟨le_rfl, mul_pos two_pos Real.pi_pos, le_rfl,
        mul_pos two_pos Real.pi_pos⟩
  have hrand : FeasibleRandomRis witnessNetwork witnessStarRis witnessStarRis witnessPrecoders :=
    (feasibleRandomRis_iff _ _ _ _).mpr ⟨rfl, witness_feasiblePA⟩
  have hnon : ∃ ΦNon : StarRisElements 2, ΦNon.IsNonRis := by
    let ΦNon : StarRisElements 2 :=
      { betaT := ![0, 0], betaR := ![0, 0], thetaT := ![0, 0], thetaR := ![0, 0] }
    exact ⟨ΦNon, (StarRisElements.isNonRis_iff ΦNon).mpr fun m ↦ by fin_cases m <;> simp [ΦNon]⟩
  exact ⟨hrsma, hsdma, hnoma, htrad, hrand, hnon⟩

end Witness

end Papers.arxiv_2411_09154
