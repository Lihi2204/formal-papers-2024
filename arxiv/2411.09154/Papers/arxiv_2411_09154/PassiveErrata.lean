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

public import Papers.arxiv_2411_09154.ActiveErrata
public import Papers.arxiv_2411_09154.AlgorithmWitnesses

/-!
# Passive Subproblem, MM Surrogate, and Convergence Monotonicity Counterexamples

Compiling counterexamples on genuine well-posed `IsacNetwork` and energy-conserving
`StarRisElements` carriers verifying the four passive-beamforming and convergence statement
discrepancies documented under `## Formalization Notes` in `README.md` for `arXiv:2411.09154v1`:

1. **Passive sensing Gram matrices**: omitting the radar target/scatterer response matrices
   $\mathbf{A}(\theta_0), \mathbf{A}(\theta_0)^H$ in $\mathbf{B}_1$ yields `192` instead of the
   true target sensing power `768` on `witnessNetwork`.
2. **Un-augmented first-order expansion of indefinite Kronecker form**: the un-augmented
   first-order expansion `passiveTaylorLit` of $\widehat{\boldsymbol{\nu}}_t^H \mathbf{F}
   \widehat{\boldsymbol{\nu}}_t$ is neither a global upper bound (MM majorizer) nor a global lower
   bound on the well-posed network `erratumMmNetwork`.
3. **Unit diagonal coordinate index in passive subproblem**: indexing the auxiliary unit diagonal
   constraint at $M$ (`Fin.castSucc ⟨M - 1, ...⟩`) simultaneously with element-wise energy
   conservation over $1 \le m \le M$ produces $1 + 1 = 1$.
4. **Reversed monotonicity in convergence analysis**: valid outer steps of the two-stage
   alternating algorithm strictly increase sensing SINR
   ($\omega^{(0)} = 288 < 1360 + 960\sqrt{2} = \omega^{(1)}$), confirming monotone non-decreasing
   convergence bounded above rather than non-increasing convergence bounded below.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.passiveB1Lit`,
  `Papers.arxiv_2411_09154.erratum_eq25_passiveB1Lit_ne`: counterexample for the literal passive
  sensing matrix omitting $\mathbf{A}(\theta_0)$.
- `Papers.arxiv_2411_09154.passiveTaylorLit`,
  `Papers.arxiv_2411_09154.erratumMmNetwork`,
  `Papers.arxiv_2411_09154.erratumMmNetwork_wellPosed`,
  `Papers.arxiv_2411_09154.erratumMmPhis_energyConserving`,
  `Papers.arxiv_2411_09154.erratum_eq27_neither_upper_nor_lower_bound`: counterexample showing
  that the un-augmented first-order expansion is neither an upper nor a lower bound.
- `Papers.arxiv_2411_09154.erratum_pb2_literal_infeasible`: infeasibility proof for placing the
  unit homogeneous entry at index $M$ instead of $M + 1$.
- `Papers.arxiv_2411_09154.erratum_sec3d_strictly_increasing`: strict increase witness for outer
  iterations of the two-stage alternating algorithm.

## Source correspondence

- Passive sensing Gram matrices (`\label{A1B1}`, `TCCN-double_column.tex:1118-1146`):
  `passiveB1Lit`, `erratum_eq25_passiveB1Lit_ne`.
- Un-augmented first-order expansion (`\label{objectvie_sense_first_order}`,
  `TCCN-double_column.tex:1170-1179`): `passiveTaylorLit`, `erratumMmNetwork`,
  `erratum_eq27_neither_upper_nor_lower_bound`.
- Unit diagonal constraints in $\mathbf{P_{B2}}$ (`TCCN-double_column.tex:1296-1300`):
  `erratum_pb2_literal_infeasible`.
- Section III-D monotonicity inequalities `(38)`–`(39)` (`TCCN-double_column.tex:1454-1482`):
  `witnessTwoStageState0`, `witnessTwoStageState1`, `erratum_sec3d_strictly_increasing`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder Kronecker

/-! ### 1. Passive Sensing Matrix and First-Order Expansion Counterexamples -/

section PassiveErrata

/-- Literal Gram matrix $\mathbf{B}_1^{\mathrm{lit}} = \mathbf{G}_t^H \mathbf{Q} \mathbf{G}_t$
omitting the radar response matrices $\mathbf{A}(\theta_0)$ and $\mathbf{A}(\theta_0)^H$. -/
noncomputable def passiveB1Lit {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Q : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gt := channelLiftMatrix net.Hbr net.hRt net.hBt
  Gtᴴ * Q * Gt

lemma passiveB1Lit_def {N M K I : ℕ} (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ) :
    passiveB1Lit net Q =
      (channelLiftMatrix net.Hbr net.hRt net.hBt)ᴴ * Q *
        channelLiftMatrix net.Hbr net.hRt net.hBt := by
  rfl

private lemma trace_mul_starRisTransMat_split {M : ℕ} (A B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (Φ : StarRisElements M) :
    (A * starRisTransMat Φ * B * starRisTransMat Φ).trace =
      (A * starRisTransMat Φ).trace * (B * starRisTransMat Φ).trace := by
  rw [starRisTransMat_def]
  set ν := starRisTransVec Φ
  set V := Matrix.vecMulVec ν (star ν)
  rw [Matrix.trace_mul_comm (A * V * B) V, trace_vecMulVec_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvv : V *ᵥ (B *ᵥ ν) = (star ν ⬝ᵥ (B *ᵥ ν)) • ν := by
    ext i
    simp only [V, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm,
    Matrix.trace_mul_comm A V, trace_vecMulVec_mul,
    Matrix.trace_mul_comm B V, trace_vecMulVec_mul]

/-- On `witnessNetwork`, `witnessStarRis`, and `Q = witnessPrecoders.transmitCov`, the true target
sensing power `((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re` equals `768`,
whereas substituting `passiveB1Lit` yields `192 ≠ 768`. -/
theorem erratum_eq25_passiveB1Lit_ne :
    let Q := witnessPrecoders.transmitCov
    let Vt := starRisTransMat witnessStarRis
    ((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re = 768 ∧
      (1 / witnessNetwork.sigmaSqr) *
        ((passiveA1 witnessNetwork * Vt * passiveB1Lit witnessNetwork Q * Vt).trace).re = 192 ∧
      (1 / witnessNetwork.sigmaSqr) *
        ((passiveA1 witnessNetwork * Vt * passiveB1Lit witnessNetwork Q * Vt).trace).re ≠
        ((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re := by
  intro Q Vt
  have hGt : channelLiftMatrix witnessNetwork.Hbr witnessNetwork.hRt witnessNetwork.hBt *ᵥ
      starRisTransVec witnessStarRis = ![2, 2] := by
    rw [← effectiveTargetChannel_eq_channelLiftMatrix_mulVec]
    exact witness_effTarget
  have hA1 : (passiveA1 witnessNetwork * starRisTransMat witnessStarRis).trace = 8 := by
    rw [passiveA1_def, starRisTransMat_def, Matrix.trace_mul_comm, trace_vecMulVec_mul,
      ← Matrix.mulVec_mulVec, hGt, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, hGt]
    simp [dotProduct, Fin.sum_univ_two, map_ofNat]
    norm_num
  have htrue : ((targetSensingMatrix witnessNetwork witnessStarRis Q).trace).re = 768 := by
    rw [(trace_targetSensingMatrix_eq_quartic witnessNetwork witnessStarRis Q).1]
    have hA0h :
        (targetResponse 2 witnessNetwork.beta0 witnessNetwork.theta0)ᴴ *ᵥ
          (![2, 2] : Fin 2 → ℂ) = ![4, 4] := by
      ext n
      fin_cases n <;>
        simp [targetResponse_def, ulaSteering_apply, witnessNetwork_def, Matrix.mulVec,
          Matrix.vecMulVec_apply, dotProduct] <;>
        ring
    have hB1t : (passiveB1 witnessNetwork Q * starRisTransMat witnessStarRis).trace = 96 := by
      rw [passiveB1_def, starRisTransMat_def, Matrix.trace_mul_comm, trace_vecMulVec_mul,
        quad_conjTranspose_mul_mul, hGt, star_dotProduct_conj_mulVec, hA0h]
      dsimp only [Q]
      rw [RsmaPrecoders.transmitCov_def, witnessPrecoders_def]
      simp only [Matrix.add_mulVec, dotProduct_add, Fin.sum_univ_two]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [trace_mul_starRisTransMat_split, hA1, hB1t, witnessNetwork_def]
    norm_num
  have hlit : (1 / witnessNetwork.sigmaSqr) *
      ((passiveA1 witnessNetwork * Vt * passiveB1Lit witnessNetwork Q * Vt).trace).re = 192 := by
    have hB1 : ((passiveB1Lit witnessNetwork Q * Vt).trace).re = 24 := by
      dsimp only [Vt]
      rw [passiveB1Lit_def, starRisTransMat_def, Matrix.trace_mul_comm, trace_vecMulVec_mul,
        quad_conjTranspose_mul_mul, hGt]
      dsimp only [Q]
      rw [RsmaPrecoders.transmitCov_def, witnessPrecoders_def]
      simp only [Matrix.add_mulVec, dotProduct_add, Fin.sum_univ_two]
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    dsimp only [Vt]
    rw [trace_mul_starRisTransMat_split, hA1]
    have hre8 : ((8 : ℂ) * (passiveB1Lit witnessNetwork Q *
        starRisTransMat witnessStarRis).trace).re =
        8 * ((passiveB1Lit witnessNetwork Q * starRisTransMat witnessStarRis).trace).re := by
      simp
    rw [hre8, hB1, witnessNetwork_def]
    norm_num
  refine ⟨htrue, hlit, ?_⟩
  linarith

/-- Un-augmented first-order Taylor expansion of the Kronecker quadratic form:
$L(\mathbf{\Phi} \mid \mathbf{\Phi}_0) = 2\Re(\widehat{\boldsymbol{\nu}}_0^H \mathbf{F}
\widehat{\boldsymbol{\nu}}) - \Re(\widehat{\boldsymbol{\nu}}_0^H \mathbf{F}
\widehat{\boldsymbol{\nu}}_0)$. -/
noncomputable def passiveTaylorLit {N M K I : ℕ} (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Φ0 Φ : StarRisElements M) : ℝ :=
  let F := passiveKroneckerMatrix net ω Q
  let v0 := Matrix.vec (starRisTransMat Φ0)
  let v := Matrix.vec (starRisTransMat Φ)
  2 * (star v0 ⬝ᵥ (F *ᵥ v)).re - (star v0 ⬝ᵥ (F *ᵥ v0)).re

lemma passiveTaylorLit_def {N M K I : ℕ} (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Φ0 Φ : StarRisElements M) :
    passiveTaylorLit net ω Q Φ0 Φ =
      2 * (star (Matrix.vec (starRisTransMat Φ0)) ⬝ᵥ
          (passiveKroneckerMatrix net ω Q *ᵥ Matrix.vec (starRisTransMat Φ))).re -
        (star (Matrix.vec (starRisTransMat Φ0)) ⬝ᵥ
          (passiveKroneckerMatrix net ω Q *ᵥ Matrix.vec (starRisTransMat Φ0))).re := by
  rfl

/-- Well-posed `IsacNetwork 1 1 1 1` exhibiting indefinite Kronecker matrix $\mathbf{F}$ with
quartic objective $f(\beta_t) = (1 + \sqrt{\beta_t})^4 - 16 \beta_t^2$ at $\mathbf{Q} = 1$,
$\omega = 1$, and $\theta_t = 0$. -/
noncomputable def erratumMmNetwork : IsacNetwork 1 1 1 1 where
  hBk := ![ ![1] ]
  hRk := ![ ![1] ]
  Hbr := Matrix.of fun _ _ ↦ (1 : ℂ)
  hBt := ![0]
  hRt := ![2]
  hBi := ![ ![1] ]
  hRi := ![ ![1] ]
  theta0 := 0
  beta0 := 1
  thetaI := ![1]
  betaI := ![1]
  sigmaSq := ![1]
  sigmaSqr := 1
  pMax := 10
  rateTh := ![0]

lemma erratumMmNetwork_def :
    erratumMmNetwork = {
      hBk := ![ ![1] ]
      hRk := ![ ![1] ]
      Hbr := Matrix.of fun _ _ ↦ (1 : ℂ)
      hBt := ![0]
      hRt := ![2]
      hBi := ![ ![1] ]
      hRi := ![ ![1] ]
      theta0 := 0
      beta0 := 1
      thetaI := ![1]
      betaI := ![1]
      sigmaSq := ![1]
      sigmaSqr := 1
      pMax := 10
      rateTh := ![0]
    } := by
  rfl

/-- `erratumMmNetwork` satisfies `WellPosed` (including distinct target and clutter angles
`thetaI 0 ≠ theta0`). -/
theorem erratumMmNetwork_wellPosed : erratumMmNetwork.WellPosed := by
  rw [IsacNetwork.wellPosed_iff]
  refine ⟨fun k ↦ ?_, by norm_num [erratumMmNetwork_def], by norm_num [erratumMmNetwork_def],
    fun i ↦ ?_⟩
  · fin_cases k; norm_num [erratumMmNetwork_def]
  · fin_cases i; norm_num [erratumMmNetwork_def]

/-- Expansion point $\mathbf{\Phi}_0$ ($\beta_1^{\mathrm{t}} = 0, \beta_1^{\mathrm{r}} = 1$). -/
noncomputable def erratumMmPhi0 : StarRisElements 1 where
  betaT := ![0]
  betaR := ![1]
  thetaT := ![0]
  thetaR := ![0]

/-- First test configuration $\mathbf{\Phi}_1$ ($\beta_1^{\mathrm{t}} = 1/16,
\beta_1^{\mathrm{r}} = 15/16$) where `passiveTaylorLit < quad`. -/
noncomputable def erratumMmPhi1 : StarRisElements 1 where
  betaT := ![1 / 16]
  betaR := ![15 / 16]
  thetaT := ![0]
  thetaR := ![0]

/-- Second test configuration $\mathbf{\Phi}_2$ ($\beta_1^{\mathrm{t}} = 1,
\beta_1^{\mathrm{r}} = 0$) where `quad < passiveTaylorLit`. -/
noncomputable def erratumMmPhi2 : StarRisElements 1 where
  betaT := ![1]
  betaR := ![0]
  thetaT := ![0]
  thetaR := ![0]

lemma erratumMmPhi0_def :
    erratumMmPhi0 = { betaT := ![0], betaR := ![1], thetaT := ![0], thetaR := ![0] } := by
  rfl

lemma erratumMmPhi1_def :
    erratumMmPhi1 =
      { betaT := ![1 / 16], betaR := ![15 / 16], thetaT := ![0], thetaR := ![0] } := by
  rfl

lemma erratumMmPhi2_def :
    erratumMmPhi2 = { betaT := ![1], betaR := ![0], thetaT := ![0], thetaR := ![0] } := by
  rfl

/-- All three configurations `erratumMmPhi0`, `erratumMmPhi1`, and `erratumMmPhi2` satisfy
`EnergyConserving`. -/
theorem erratumMmPhis_energyConserving :
    erratumMmPhi0.EnergyConserving ∧ erratumMmPhi1.EnergyConserving ∧
      erratumMmPhi2.EnergyConserving := by
  rw [StarRisElements.energyConserving_iff, StarRisElements.energyConserving_iff,
    StarRisElements.energyConserving_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;> fin_cases m
  · exact ⟨by norm_num [erratumMmPhi0_def], by norm_num [erratumMmPhi0_def],
      by norm_num [erratumMmPhi0_def], by norm_num [erratumMmPhi0_def], by positivity,
      by norm_num [erratumMmPhi0_def], by positivity⟩
  · exact ⟨by norm_num [erratumMmPhi1_def], by norm_num [erratumMmPhi1_def],
      by norm_num [erratumMmPhi1_def], by norm_num [erratumMmPhi1_def], by positivity,
      by norm_num [erratumMmPhi1_def], by positivity⟩
  · exact ⟨by norm_num [erratumMmPhi2_def], by norm_num [erratumMmPhi2_def],
      by norm_num [erratumMmPhi2_def], by norm_num [erratumMmPhi2_def], by positivity,
      by norm_num [erratumMmPhi2_def], by positivity⟩

private lemma erratumMm_quad_formula (Φ : StarRisElements 1) (htheta : Φ.thetaT 0 = 0)
    (hbeta : 0 ≤ Φ.betaT 0) :
    (star (Matrix.vec (starRisTransMat Φ)) ⬝ᵥ
      (passiveKroneckerMatrix erratumMmNetwork 1 1 *ᵥ Matrix.vec (starRisTransMat Φ))).re =
      (1 + Real.sqrt (Φ.betaT 0)) ^ 4 - 16 * (Φ.betaT 0) ^ 2 := by
  have hdink := dinkelbachObj_eq_kroneckerQuad erratumMmNetwork Φ 1 1
  dsimp only at hdink
  rw [Nat.cast_one, mul_one] at hdink
  have htr1 : ((1 : Matrix (Fin 1) (Fin 1) ℂ).trace).re = 1 := by simp
  have h_eq : (star (Matrix.vec (starRisTransMat Φ)) ⬝ᵥ
      (passiveKroneckerMatrix erratumMmNetwork 1 1 *ᵥ Matrix.vec (starRisTransMat Φ))).re =
      dinkelbachObj erratumMmNetwork Φ 1 1 - 1 := by
    linarith
  rw [h_eq, dinkelbachObj_def]
  have hht :
      effectiveTargetChannel erratumMmNetwork Φ = ![2 * (Real.sqrt (Φ.betaT 0) : ℂ)] := by
    ext n
    fin_cases n
    simp [erratumMmNetwork_def, Matrix.mulVec, dotProduct, htheta]
    ring
  have hh1 :
      effectiveScatterChannel erratumMmNetwork Φ 0 = ![1 + (Real.sqrt (Φ.betaT 0) : ℂ)] := by
    ext n
    fin_cases n
    simp [erratumMmNetwork_def, Matrix.mulVec, dotProduct, htheta]
  have hA0 : targetResponse 1 erratumMmNetwork.beta0 erratumMmNetwork.theta0 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [ulaSteering_apply, erratumMmNetwork_def]
  have hA1 : targetResponse 1 (erratumMmNetwork.betaI 0) (erratumMmNetwork.thetaI 0) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [ulaSteering_apply, erratumMmNetwork_def]
  have hAt : ((targetSensingMatrix erratumMmNetwork Φ 1).trace).re = 16 * (Φ.betaT 0) ^ 2 := by
    rw [targetSensingMatrix_def, hht, hA0]
    have hsigma : erratumMmNetwork.sigmaSqr = 1 := by simp [erratumMmNetwork_def]
    rw [hsigma]
    simp only [one_div, inv_one, Complex.ofReal_one, one_smul, Matrix.conjTranspose_one,
      mul_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, RCLike.star_def,
      map_mul, map_ofNat, Complex.conj_ofReal]
    norm_cast
    have hsq : Real.sqrt (Φ.betaT 0) * Real.sqrt (Φ.betaT 0) = Φ.betaT 0 :=
      Real.mul_self_sqrt hbeta
    calc 2 * Real.sqrt (Φ.betaT 0) * (2 * Real.sqrt (Φ.betaT 0)) *
          (2 * Real.sqrt (Φ.betaT 0) * (2 * Real.sqrt (Φ.betaT 0)))
        = 16 * (Real.sqrt (Φ.betaT 0) * Real.sqrt (Φ.betaT 0)) *
            (Real.sqrt (Φ.betaT 0) * Real.sqrt (Φ.betaT 0)) := by ring
      _ = 16 * (Φ.betaT 0) ^ 2 := by rw [hsq]; ring
  have hBt : ((clutterSensingMatrix erratumMmNetwork Φ 1 + 1).trace).re =
      (1 + Real.sqrt (Φ.betaT 0)) ^ 4 + 1 := by
    rw [clutterSensingMatrix_def, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
      Complex.re_sum, Fin.sum_univ_one]
    dsimp only
    rw [hh1, hA1, htr1]
    have hsigma : erratumMmNetwork.sigmaSqr = 1 := by simp [erratumMmNetwork_def]
    rw [hsigma]
    simp only [one_div, inv_one, Complex.ofReal_one, one_smul, Matrix.conjTranspose_one,
      mul_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, RCLike.star_def,
      map_add, map_one, Complex.conj_ofReal]
    norm_cast
    ring
  rw [hAt, hBt]
  ring

private lemma erratumMm_taylor0 (Φ : StarRisElements 1) (htheta : Φ.thetaT 0 = 0) :
    passiveTaylorLit erratumMmNetwork 1 1 erratumMmPhi0 Φ =
      2 * (1 + Real.sqrt (Φ.betaT 0)) ^ 2 - 1 := by
  rw [passiveTaylorLit_def]
  have hf0 : (0 : Fin (1 + 1)) = Fin.castSucc 0 := rfl
  have hf1 : (1 : Fin (1 + 1)) = Fin.last 1 := rfl
  have hv0_0 : starRisTransVec erratumMmPhi0 0 = 0 := by
    rw [hf0, starRisTransVec_castSucc]
    simp [erratumMmPhi0_def]
  have hv0_1 : starRisTransVec erratumMmPhi0 1 = 1 := by
    rw [hf1, starRisTransVec_last]
  have hv0 : ∀ p : Fin (1 + 1) × Fin (1 + 1),
      Matrix.vec (starRisTransMat erratumMmPhi0) p =
        if p = (1, 1) then 1 else 0 := by
    rintro ⟨c, r⟩
    rw [Matrix.vec_eq_uncurry, Function.uncurry_apply_pair, starRisTransMat_apply]
    fin_cases c <;> fin_cases r <;> simp [hv0_0, hv0_1]
  have hA0 : targetResponse 1 erratumMmNetwork.beta0 erratumMmNetwork.theta0 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [ulaSteering_apply, erratumMmNetwork_def]
  have hA1 : targetResponse 1 (erratumMmNetwork.betaI 0) (erratumMmNetwork.thetaI 0) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [ulaSteering_apply, erratumMmNetwork_def]
  have hGi0 : channelLiftMatrix erratumMmNetwork.Hbr (erratumMmNetwork.hRi 0)
      (erratumMmNetwork.hBi 0) 0 0 = 1 := by
    rw [hf0, channelLiftMatrix_castSucc]
    simp [erratumMmNetwork_def]
  have hGi1 : channelLiftMatrix erratumMmNetwork.Hbr (erratumMmNetwork.hRi 0)
      (erratumMmNetwork.hBi 0) 0 1 = 1 := by
    rw [hf1, channelLiftMatrix_last]
    simp [erratumMmNetwork_def]
  have hGt1 : channelLiftMatrix erratumMmNetwork.Hbr erratumMmNetwork.hRt
      erratumMmNetwork.hBt 0 1 = 0 := by
    rw [hf1, channelLiftMatrix_last]
    simp [erratumMmNetwork_def]
  have hF11 : ∀ p : Fin (1 + 1) × Fin (1 + 1),
      passiveKroneckerMatrix erratumMmNetwork 1 1 (1, 1) p = 1 := by
    rintro ⟨a, b⟩
    rw [passiveKroneckerMatrix_def, Matrix.sub_apply, Matrix.sum_apply, Fin.sum_univ_one]
    have hsigma : erratumMmNetwork.sigmaSqr = 1 := by simp [erratumMmNetwork_def]
    rw [hsigma]
    simp only [Matrix.smul_apply, smul_eq_mul, one_div, inv_one, Complex.ofReal_one, one_mul,
      Matrix.kronecker_apply, Matrix.transpose_apply, passiveBi1_def, passiveAi1_def,
      passiveB1_def, passiveA1_def, hA0, hA1, Matrix.conjTranspose_one, mul_one, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_one]
    fin_cases a <;> fin_cases b <;> simp [hGi0, hGi1, hGt1]
  have hdot (Ψ : StarRisElements 1) (htΨ : Ψ.thetaT 0 = 0) :
      (star (Matrix.vec (starRisTransMat erratumMmPhi0)) ⬝ᵥ
        (passiveKroneckerMatrix erratumMmNetwork 1 1 *ᵥ Matrix.vec (starRisTransMat Ψ))).re =
        (1 + Real.sqrt (Ψ.betaT 0)) ^ 2 := by
    have hexp :
        star (Matrix.vec (starRisTransMat erratumMmPhi0)) ⬝ᵥ
          (passiveKroneckerMatrix erratumMmNetwork 1 1 *ᵥ Matrix.vec (starRisTransMat Ψ)) =
        ∑ p : Fin (1 + 1) × Fin (1 + 1), Matrix.vec (starRisTransMat Ψ) p := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hv0]
      rw [Finset.sum_eq_single (1, 1)]
      · simp only [↓reduceIte, star_one, one_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hF11 p, one_mul]
      · intro p _ hp
        simp [hp]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hexp, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add, Fin.last_zero,
      Matrix.vec_eq_uncurry, Function.uncurry, starRisTransMat_apply, starRisTransVec_castSucc,
      starRisTransVec_last, StarRisElements.transDiag_apply, htΨ, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, RCLike.star_def, Complex.conj_ofReal, map_one]
    norm_cast
    ring
  rw [hdot Φ htheta, hdot erratumMmPhi0 (by simp [erratumMmPhi0_def])]
  simp [erratumMmPhi0_def]

/-- On the well-posed network `erratumMmNetwork` with $\mathbf{Q} = 1$, $\omega = 1$, and
energy-conserving expansion point `erratumMmPhi0`, the un-augmented first-order expansion
`passiveTaylorLit` strictly underestimates the Kronecker quadratic form at `erratumMmPhi1`
(`544 / 256 < 609 / 256`, failing to be a global MM majorizer) and strictly overestimates it at
`erratumMmPhi2` (`0 < 7`, failing to be a global lower bound). -/
theorem erratum_eq27_neither_upper_nor_lower_bound :
    let quad (Φ : StarRisElements 1) : ℝ :=
      (star (Matrix.vec (starRisTransMat Φ)) ⬝ᵥ
        (passiveKroneckerMatrix erratumMmNetwork 1 1 *ᵥ
          Matrix.vec (starRisTransMat Φ))).re
    passiveTaylorLit erratumMmNetwork 1 1 erratumMmPhi0 erratumMmPhi1 < quad erratumMmPhi1 ∧
      quad erratumMmPhi2 < passiveTaylorLit erratumMmNetwork 1 1 erratumMmPhi0 erratumMmPhi2 := by
  intro quad
  have hq1 : quad erratumMmPhi1 = 609 / 256 := by
    dsimp only [quad]
    rw [erratumMm_quad_formula erratumMmPhi1 (by simp [erratumMmPhi1_def])
      (by norm_num [erratumMmPhi1_def])]
    have hs : Real.sqrt (erratumMmPhi1.betaT 0) = 1 / 4 := by
      simp only [erratumMmPhi1_def, Matrix.cons_val_zero]
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num [erratumMmPhi1_def]
  have ht1 : passiveTaylorLit erratumMmNetwork 1 1 erratumMmPhi0 erratumMmPhi1 = 544 / 256 := by
    rw [erratumMm_taylor0 erratumMmPhi1 (by simp [erratumMmPhi1_def])]
    have hs : Real.sqrt (erratumMmPhi1.betaT 0) = 1 / 4 := by
      simp only [erratumMmPhi1_def, Matrix.cons_val_zero]
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    norm_num
  have hq2 : quad erratumMmPhi2 = 0 := by
    dsimp only [quad]
    rw [erratumMm_quad_formula erratumMmPhi2 (by simp [erratumMmPhi2_def])
      (by norm_num [erratumMmPhi2_def])]
    simp [erratumMmPhi2_def]
    norm_num
  have ht2 : passiveTaylorLit erratumMmNetwork 1 1 erratumMmPhi0 erratumMmPhi2 = 7 := by
    rw [erratumMm_taylor0 erratumMmPhi2 (by simp [erratumMmPhi2_def])]
    simp [erratumMmPhi2_def]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- For any $M \ge 1$ (`[NeZero M]`), imposing $[\mathbf{V}_{\mathrm{r}}]_{M,M} = 1$ and
$[\mathbf{V}_{\mathrm{t}}]_{M,M} = 1$ at `Fin.castSucc ⟨M - 1, ...⟩` simultaneously with
$[\mathbf{V}_{\mathrm{r}}]_{m,m} + [\mathbf{V}_{\mathrm{t}}]_{m,m} = 1$ for all $m : \mathrm{Fin}\,
M$ yields $1 + 1 = 1$, making the literal constraint system infeasible. -/
theorem erratum_pb2_literal_infeasible (M : ℕ) [NeZero M]
    (Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (hsum : ∀ m : Fin M,
      (Vr (Fin.castSucc m) (Fin.castSucc m)).re +
        (Vt (Fin.castSucc m) (Fin.castSucc m)).re = 1)
    (hVrM : Vr (Fin.castSucc ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩)
      (Fin.castSucc ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩) = 1)
    (hVtM : Vt (Fin.castSucc ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩)
      (Fin.castSucc ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩) = 1) :
    False := by
  have hm := hsum ⟨M - 1, Nat.sub_lt (NeZero.pos M) one_pos⟩
  rw [hVrM, hVtM, Complex.one_re] at hm
  norm_num at hm

end PassiveErrata

/-! ### 2. Reversed Monotonicity Counterexample for Two-Stage Alternating Optimization -/

section ConvergenceErrata

/-- `witnessTwoStageState0` and `witnessTwoStageState1` form a valid `TwoStageStep` transition on
`witnessNetwork`, with sensing SINRs $\omega^{(0)} = 288 < 1360 + 960\sqrt{2} = \omega^{(1)}$
strictly increasing rather than decreasing. -/
theorem erratum_sec3d_strictly_increasing :
    TwoStageStep witnessNetwork witnessTwoStageState0 witnessTwoStageState1 ∧
      witnessTwoStageState0.omega = 288 ∧
      witnessTwoStageState1.omega = 1360 + 960 * Real.sqrt 2 ∧
      witnessTwoStageState0.omega < witnessTwoStageState1.omega ∧
      ¬ (witnessTwoStageState1.omega ≤ witnessTwoStageState0.omega) := by
  obtain ⟨h0, h1, hlt⟩ := witness_twoStageStep_sinr
  exact ⟨witness_twoStageStep, h0, h1, hlt, not_le.mpr hlt⟩

end ConvergenceErrata

end Papers.arxiv_2411_09154
