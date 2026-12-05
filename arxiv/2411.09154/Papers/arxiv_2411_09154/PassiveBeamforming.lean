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

public import Papers.arxiv_2411_09154.PassiveKronecker

/-!
# Passive STAR-RIS Beamforming Subproblem and Rank-One Recovery

Formalization of the passive communication rate Gram matrices, trace reformulations of the common
and private RSMA rate constraints, the repaired passive STAR-RIS optimization subproblem over
$(M+1) \times (M+1)$ semidefinite matrices, exact rank-one STAR-RIS parameter recovery, and joint
feasibility bridges back to the active SDR problem and the original non-convex joint optimization
problem from Section III-B of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.passiveRateMatrix`,
  `Papers.arxiv_2411_09154.passiveRateMatrix_posSemidef`,
  `Papers.arxiv_2411_09154.trace_passiveRateMatrix_mul_starRisReflMat`,
  `Papers.arxiv_2411_09154.passiveCommonRateCond_iff`,
  `Papers.arxiv_2411_09154.passivePrivateRateCond_iff`: passive communication rate Gram matrices
  and exact equivalences between RSMA rate inequalities and linear trace inequalities on the lifted
  reflection matrix.
- `Papers.arxiv_2411_09154.FeasiblePB2`,
  `Papers.arxiv_2411_09154.feasiblePB2_self`: repaired feasibility predicate for the passive
  STAR-RIS subproblem placing the auxiliary unit coordinate at `Fin.last M`, together with
  self-feasibility at SROCR step size zero.
- `Papers.arxiv_2411_09154.exists_starRisElements_of_rankOne_pb2`,
  `Papers.arxiv_2411_09154.feasiblePB1Sdr_of_rankOne_feasiblePB2`,
  `Papers.arxiv_2411_09154.exists_feasiblePA_of_rankOne_feasiblePB2`: exact phase-normalized
  rank-one STAR-RIS reconstruction and joint feasibility bridges to active SDR and rank-one RSMA
  precoding.

## Source correspondence

- Passive rate Gram matrices and linear trace rate constraints `(34)`–`(36)`
  (`\label{rate_com_fenzi_vr}`,
  `TCCN-double_column.tex:1246-1282`): `passiveRateMatrix`, `passiveCommonRateCond_iff`,
  `passivePrivateRateCond_iff`.
- Repaired passive STAR-RIS subproblem $\mathbf{P_{B2}}$ (`(37a)`–`(37e)`,
  `TCCN-double_column.tex:1289-1308`) and rank-one recovery: `FeasiblePB2`,
  `feasiblePB2_self`, `exists_starRisElements_of_rankOne_pb2`,
  `feasiblePB1Sdr_of_rankOne_feasiblePB2`, `exists_feasiblePA_of_rankOne_feasiblePB2`.

## Source notes

- Passive subproblem $\mathbf{P_{B2}}$ writes $[\mathbf{V}_{\mathrm{r}}]_{m,m} +
  [\mathbf{V}_{\mathrm{t}}]_{m,m} = 1$ for $1 \le m \le M$ (`TCCN-double_column.tex:1296`)
  together with $[\mathbf{V}_{\mathrm{r}}]_{M,M} = [\mathbf{V}_{\mathrm{t}}]_{M,M} = 1$
  (`TCCN-double_column.tex:1297-1300`), which at $m = M$ yields $1 + 1 = 1$. `FeasiblePB2`
  enforces the energy-conservation sum over the $M$ physical elements `Fin.castSucc m`
  (`m : Fin M`) and pins `Fin.last M` to `1`. See `README.md` (`## Formalization Notes`) and
  `PassiveErrata.lean`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section PassiveRatesAndSubproblem

variable {N M K I : ℕ}

/-- Passive communication rate Gram matrix $\mathbf{M}_Q = \mathbf{G}_k^H \mathbf{Q} \mathbf{G}_k
\in \mathbb{C}^{(M+1) \times (M+1)}$, where
$\mathbf{G}_k = [\mathbf{H}_{\mathrm{br}} \mathrm{diag}(\mathbf{h}_{\mathrm{r}k}),
\mathbf{h}_{\mathrm{b}k}]$. -/
noncomputable def passiveRateMatrix (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gk := channelLiftMatrix net.Hbr (net.hRk k) (net.hBk k)
  Gkᴴ * Q * Gk

lemma passiveRateMatrix_def (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ)
    (k : Fin K) :
    passiveRateMatrix net Q k =
      (channelLiftMatrix net.Hbr (net.hRk k) (net.hBk k))ᴴ * Q *
        channelLiftMatrix net.Hbr (net.hRk k) (net.hBk k) := by
  rfl

/-- `passiveRateMatrix net Q k` is positive semidefinite whenever `Q.PosSemidef`. -/
theorem passiveRateMatrix_posSemidef (net : IsacNetwork N M K I)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (k : Fin K) :
    (passiveRateMatrix net Q k).PosSemidef := by
  rw [passiveRateMatrix_def]
  exact hQ.conjTranspose_mul_mul_same _

/-- Trace identity for passive rate matrices:
$\Re(\mathrm{Tr}(\mathbf{M}_Q \mathbf{V}_{\mathrm{r}})) =
\Re(\mathbf{h}_k^H \mathbf{Q} \mathbf{h}_k)$. -/
theorem trace_passiveRateMatrix_mul_starRisReflMat (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (Q : Matrix (Fin N) (Fin N) ℂ) (k : Fin K) :
    ((passiveRateMatrix net Q k * starRisReflMat Φ).trace).re =
      (star (effectiveGtChannel net Φ k) ⬝ᵥ (Q *ᵥ effectiveGtChannel net Φ k)).re := by
  rw [passiveRateMatrix_def, starRisReflMat_def, Matrix.trace_mul_comm, trace_vecMulVec_mul,
    quad_conjTranspose_mul_mul, effectiveGtChannel_eq_channelLiftMatrix_mulVec]

/-- Exact equivalence between the RSMA common-stream rate constraint (with $\mathbf{W}_0 = 0$) and
the affine trace inequality on $\mathbf{V}_{\mathrm{r}}$. -/
theorem passiveCommonRateCond_iff (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hpsd : sdr.IsPsd) (hw0 : sdr.w0 = 0)
    (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    let Q1 := sdr.wC + ∑ i : Fin K, sdr.wP i
    let Q2 := ∑ i : Fin K, sdr.wP i
    let ρk := 1 / net.sigmaSq k
    (∑ j : Fin K, sdr.c j) ≤ sdrCommonRate net Φ sdr k ↔
      (2 : ℝ) ^ (∑ j : Fin K, sdr.c j) *
        (ρk * ((passiveRateMatrix net Q2 k * starRisReflMat Φ).trace).re + 1) ≤
      ρk * ((passiveRateMatrix net Q1 k * starRisReflMat Φ).trace).re + 1 := by
  intro Q1 Q2 ρk
  rw [sdrCommonRate_def, hw0]
  rw [SdrPrecoders.isPsd_iff] at hpsd
  set Tc := ((gtChannelOuter net Φ k * sdr.wC).trace).re
  set Tp := ∑ i : Fin K, ((gtChannelOuter net Φ k * sdr.wP i).trace).re
  have hTc : 0 ≤ Tc := trace_gtChannelOuter_mul_nonneg net Φ k hpsd.1
  have hTp : 0 ≤ Tp :=
    Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd.2.1 i)
  have hM2 : ((passiveRateMatrix net Q2 k * starRisReflMat Φ).trace).re = Tp := by
    rw [trace_passiveRateMatrix_mul_starRisReflMat]
    simp only [Q2, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Tp, gtChannelOuter_def,
      trace_vecMulVec_mul]
  have hM1 : ((passiveRateMatrix net Q1 k * starRisReflMat Φ).trace).re = Tc + Tp := by
    rw [trace_passiveRateMatrix_mul_starRisReflMat]
    simp only [Q1, Matrix.add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
      Complex.add_re, Complex.re_sum, Tc, Tp, gtChannelOuter_def, trace_vecMulVec_mul]
  rw [hM1, hM2]
  simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero]
  have hden_pos : 0 < ρk * Tp + 1 := by positivity
  have hnum_pos : 0 < ρk * (Tc + Tp) + 1 := by positivity
  have hratio : 1 + Tc / (Tp + net.sigmaSq k) = (ρk * (Tc + Tp) + 1) / (ρk * Tp + 1) := by
    dsimp [ρk]
    field_simp [hσ.ne']
    ring
  rw [hratio, Real.logb_div hnum_pos.ne' hden_pos.ne']
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have hexp : (2 : ℝ) ^ (Real.logb 2 (ρk * (Tc + Tp) + 1) - Real.logb 2 (ρk * Tp + 1)) =
        (ρk * (Tc + Tp) + 1) / (ρk * Tp + 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnum_pos,
        Real.rpow_logb (by norm_num) (by norm_num) hden_pos]
    rw [hexp, le_div_iff₀ hden_pos] at hpow
    exact hpow
  · intro hmul
    rw [← le_div_iff₀ hden_pos] at hmul
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) (∑ j : Fin K, sdr.c j)) hmul
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div hnum_pos.ne' hden_pos.ne'] at hlog
    exact hlog

/-- Exact equivalence between the RSMA private-stream rate constraint (with $\mathbf{W}_0 = 0$) and
the affine trace inequality on $\mathbf{V}_{\mathrm{r}}$. -/
theorem passivePrivateRateCond_iff (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (sdr : SdrPrecoders N K) (hpsd : sdr.IsPsd) (hw0 : sdr.w0 = 0)
    (k : Fin K) (hσ : 0 < net.sigmaSq k) :
    let Q2 := ∑ i : Fin K, sdr.wP i
    let Q3 := ∑ j ∈ Finset.univ.erase k, sdr.wP j
    let ρk := 1 / net.sigmaSq k
    net.rateTh k ≤ sdr.c k + sdrPrivateRate net Φ sdr k ↔
      (2 : ℝ) ^ (net.rateTh k - sdr.c k) *
        (ρk * ((passiveRateMatrix net Q3 k * starRisReflMat Φ).trace).re + 1) ≤
      ρk * ((passiveRateMatrix net Q2 k * starRisReflMat Φ).trace).re + 1 := by
  intro Q2 Q3 ρk
  rw [sdrPrivateRate_def, hw0]
  rw [SdrPrecoders.isPsd_iff] at hpsd
  set Tpk := ((gtChannelOuter net Φ k * sdr.wP k).trace).re
  set TpNotk := ∑ j ∈ Finset.univ.erase k, ((gtChannelOuter net Φ k * sdr.wP j).trace).re
  have hTpk : 0 ≤ Tpk := trace_gtChannelOuter_mul_nonneg net Φ k (hpsd.2.1 k)
  have hTpNotk : 0 ≤ TpNotk :=
    Finset.sum_nonneg fun j _ ↦ trace_gtChannelOuter_mul_nonneg net Φ k (hpsd.2.1 j)
  have hM3 : ((passiveRateMatrix net Q3 k * starRisReflMat Φ).trace).re = TpNotk := by
    rw [trace_passiveRateMatrix_mul_starRisReflMat]
    simp only [Q3, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, TpNotk, gtChannelOuter_def,
      trace_vecMulVec_mul]
  have hM2 : ((passiveRateMatrix net Q2 k * starRisReflMat Φ).trace).re = Tpk + TpNotk := by
    rw [trace_passiveRateMatrix_mul_starRisReflMat]
    simp only [Q2, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [← Finset.add_sum_erase Finset.univ
      (fun i ↦ (star (effectiveGtChannel net Φ k) ⬝ᵥ (sdr.wP i *ᵥ effectiveGtChannel net Φ k)).re)
      (Finset.mem_univ k)]
    simp [Tpk, TpNotk, gtChannelOuter_def, trace_vecMulVec_mul]
  rw [hM2, hM3]
  simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, add_zero]
  have hden_pos : 0 < ρk * TpNotk + 1 := by positivity
  have hnum_pos : 0 < ρk * (Tpk + TpNotk) + 1 := by positivity
  have hratio : 1 + Tpk / (TpNotk + net.sigmaSq k) =
      (ρk * (Tpk + TpNotk) + 1) / (ρk * TpNotk + 1) := by
    dsimp [ρk]
    field_simp [hσ.ne']
    ring
  rw [hratio, Real.logb_div hnum_pos.ne' hden_pos.ne']
  have hsub_iff : net.rateTh k ≤ sdr.c k +
      (Real.logb 2 (ρk * (Tpk + TpNotk) + 1) - Real.logb 2 (ρk * TpNotk + 1)) ↔
      net.rateTh k - sdr.c k ≤
        Real.logb 2 (ρk * (Tpk + TpNotk) + 1) - Real.logb 2 (ρk * TpNotk + 1) := by
    constructor <;> intro h <;> linarith
  rw [hsub_iff]
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
    have hexp : (2 : ℝ) ^ (Real.logb 2 (ρk * (Tpk + TpNotk) + 1) - Real.logb 2 (ρk * TpNotk + 1)) =
        (ρk * (Tpk + TpNotk) + 1) / (ρk * TpNotk + 1) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnum_pos,
        Real.rpow_logb (by norm_num) (by norm_num) hden_pos]
    rw [hexp, le_div_iff₀ hden_pos] at hpow
    exact hpow
  · intro hmul
    rw [← le_div_iff₀ hden_pos] at hmul
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) (net.rateTh k - sdr.c k)) hmul
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_div hnum_pos.ne' hden_pos.ne'] at hlog
    exact hlog

/-- Repaired feasibility predicate for the passive STAR-RIS semidefinite subproblem over
$(M+1) \times (M+1)$ matrices $(\mathbf{V}_{\mathrm{t}}, \mathbf{V}_{\mathrm{r}})$, enforcing
element-wise energy conservation on `Fin.castSucc m` (`m : Fin M`) and pinning `Fin.last M` to `1`.
-/
def FeasiblePB2 (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (uT uR : Fin (M + 1) → ℂ) (τT τR : ℝ)
    (Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) : Prop :=
  Vt.PosSemidef ∧
    Vr.PosSemidef ∧
    (∀ k : Fin K,
      let Q1 := sdr.wC + ∑ i : Fin K, sdr.wP i
      let Q2 := ∑ i : Fin K, sdr.wP i
      let Q3 := ∑ j ∈ Finset.univ.erase k, sdr.wP j
      let ρk := 1 / net.sigmaSq k
      (2 : ℝ) ^ (∑ j : Fin K, sdr.c j) *
          (ρk * ((passiveRateMatrix net Q2 k * Vr).trace).re + 1) ≤
        ρk * ((passiveRateMatrix net Q1 k * Vr).trace).re + 1 ∧
      (2 : ℝ) ^ (net.rateTh k - sdr.c k) *
          (ρk * ((passiveRateMatrix net Q3 k * Vr).trace).re + 1) ≤
        ρk * ((passiveRateMatrix net Q2 k * Vr).trace).re + 1) ∧
    (∀ m : Fin M,
      (Vr (Fin.castSucc m) (Fin.castSucc m)).re +
        (Vt (Fin.castSucc m) (Fin.castSucc m)).re = 1 ∧
      0 ≤ (Vr (Fin.castSucc m) (Fin.castSucc m)).re ∧
      (Vr (Fin.castSucc m) (Fin.castSucc m)).re ≤ 1 ∧
      0 ≤ (Vt (Fin.castSucc m) (Fin.castSucc m)).re ∧
      (Vt (Fin.castSucc m) (Fin.castSucc m)).re ≤ 1) ∧
    Vr (Fin.last M) (Fin.last M) = 1 ∧
    Vt (Fin.last M) (Fin.last M) = 1 ∧
    srocrConstraint uT τT Vt ∧
    srocrConstraint uR τR Vr

@[simp] theorem feasiblePB2_iff (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (uT uR : Fin (M + 1) → ℂ) (τT τR : ℝ)
    (Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    FeasiblePB2 net sdr uT uR τT τR Vt Vr ↔
      Vt.PosSemidef ∧
        Vr.PosSemidef ∧
        (∀ k : Fin K,
          let Q1 := sdr.wC + ∑ i : Fin K, sdr.wP i
          let Q2 := ∑ i : Fin K, sdr.wP i
          let Q3 := ∑ j ∈ Finset.univ.erase k, sdr.wP j
          let ρk := 1 / net.sigmaSq k
          (2 : ℝ) ^ (∑ j : Fin K, sdr.c j) *
              (ρk * ((passiveRateMatrix net Q2 k * Vr).trace).re + 1) ≤
            ρk * ((passiveRateMatrix net Q1 k * Vr).trace).re + 1 ∧
          (2 : ℝ) ^ (net.rateTh k - sdr.c k) *
              (ρk * ((passiveRateMatrix net Q3 k * Vr).trace).re + 1) ≤
            ρk * ((passiveRateMatrix net Q2 k * Vr).trace).re + 1) ∧
        (∀ m : Fin M,
          (Vr (Fin.castSucc m) (Fin.castSucc m)).re +
            (Vt (Fin.castSucc m) (Fin.castSucc m)).re = 1 ∧
          0 ≤ (Vr (Fin.castSucc m) (Fin.castSucc m)).re ∧
          (Vr (Fin.castSucc m) (Fin.castSucc m)).re ≤ 1 ∧
          0 ≤ (Vt (Fin.castSucc m) (Fin.castSucc m)).re ∧
          (Vt (Fin.castSucc m) (Fin.castSucc m)).re ≤ 1) ∧
        Vr (Fin.last M) (Fin.last M) = 1 ∧
        Vt (Fin.last M) (Fin.last M) = 1 ∧
        srocrConstraint uT τT Vt ∧
        srocrConstraint uR τR Vr := by
  rfl

/-- Any energy-conserving STAR-RIS configuration `Φ` paired with an SDR-feasible active precoder
`sdr` (with `sdr.w0 = 0`) induces a feasible pair `(starRisTransMat Φ, starRisReflMat Φ)` for
`FeasiblePB2` at SROCR step size `δ = 0`. -/
theorem feasiblePB2_self (net : IsacNetwork N M K I) (hσ : ∀ k : Fin K, 0 < net.sigmaSq k)
    {Φ : StarRisElements M} (hΦ : Φ.EnergyConserving)
    {sdr : SdrPrecoders N K} (hsdr : FeasiblePB1Sdr net Φ sdr) (hw0 : sdr.w0 = 0) :
    let Vt := starRisTransMat Φ
    let Vr := starRisReflMat Φ
    let hVt := (posSemidef_starRisTransMat Φ).isHermitian
    let hVr := (posSemidef_starRisReflMat Φ).isHermitian
    let uT := srocrMaxEigvec Vt hVt
    let uR := srocrMaxEigvec Vr hVr
    let τT := srocrRatioUpdate (srocrMaxEigval Vt hVt) (Vt.trace).re 0
    let τR := srocrRatioUpdate (srocrMaxEigval Vr hVr) (Vr.trace).re 0
    FeasiblePB2 net sdr uT uR τT τR Vt Vr := by
  intro Vt Vr hVt hVr uT uR τT τR
  rw [feasiblePB1Sdr_iff] at hsdr
  rw [feasiblePB2_iff]
  refine ⟨posSemidef_starRisTransMat Φ, posSemidef_starRisReflMat Φ, fun k ↦ ?_, fun m ↦ ?_,
    ?_, ?_, srocrConstraint_self_of_delta_zero (posSemidef_starRisTransMat Φ)
      (starRisTransMat_ne_zero Φ),
    srocrConstraint_self_of_delta_zero (posSemidef_starRisReflMat Φ) (starRisReflMat_ne_zero Φ)⟩
  · exact ⟨(passiveCommonRateCond_iff net Φ sdr hsdr.2.1 hw0 k (hσ k)).mp (hsdr.2.2.1 k),
      (passivePrivateRateCond_iff net Φ sdr hsdr.2.1 hw0 k (hσ k)).mp (hsdr.2.2.2.1 k)⟩
  · have hbr : (Vr (Fin.castSucc m) (Fin.castSucc m)).re = Φ.betaR m := by
      simp only [Vr, starRisReflMat_def, Matrix.vecMulVec_apply, Pi.star_apply,
        starRisReflVec_castSucc, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
        hΦ.normSq_reflDiag m]
    have hbt : (Vt (Fin.castSucc m) (Fin.castSucc m)).re = Φ.betaT m := by
      simp only [Vt, starRisTransMat_def, Matrix.vecMulVec_apply, Pi.star_apply,
        starRisTransVec_castSucc, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
        hΦ.normSq_transDiag m]
    rw [hbr, hbt]
    have hEc_m := (StarRisElements.energyConserving_iff.mp hΦ) m
    exact ⟨by linarith [hEc_m.1], hΦ.betaR_mem_Icc m |>.1, hΦ.betaR_mem_Icc m |>.2,
      hΦ.betaT_mem_Icc m |>.1, hΦ.betaT_mem_Icc m |>.2⟩
  · simp [Vr, starRisReflMat_def, Matrix.vecMulVec_apply]
  · simp [Vt, starRisTransMat_def, Matrix.vecMulVec_apply]

private lemma phase_normalize_rankOne_vec {M : ℕ} {V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hV_last : V (Fin.last M) (Fin.last M) = 1)
    {u : Fin (M + 1) → ℂ} (hu : V = Matrix.vecMulVec u (star u)) :
    let uNorm : Fin (M + 1) → ℂ := fun i ↦ star (u (Fin.last M)) * u i
    V = Matrix.vecMulVec uNorm (star uNorm) ∧ uNorm (Fin.last M) = 1 := by
  intro uNorm
  have hunit : star (u (Fin.last M)) * u (Fin.last M) = 1 := by
    have h1 : u (Fin.last M) * star (u (Fin.last M)) = 1 := by
      simpa [hu, Matrix.vecMulVec_apply] using hV_last
    rwa [mul_comm]
  refine ⟨?_, hunit⟩
  rw [hu]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, uNorm, RCLike.star_def, map_mul,
    starRingEnd_self_apply]
  calc u i * starRingEnd ℂ (u j)
      = (star (u (Fin.last M)) * u (Fin.last M)) * (u i * starRingEnd ℂ (u j)) := by
        rw [hunit, one_mul]
    _ = (star (u (Fin.last M)) * u i) *
          (u (Fin.last M) * starRingEnd ℂ (u j)) := by
        simp only [RCLike.star_def]
        ring

/-- Exact STAR-RIS rank-one reconstruction: any positive semidefinite rank-$\le 1$ matrices
`Vt, Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ` satisfying `Vt (Fin.last M) (Fin.last M) = 1`,
`Vr (Fin.last M) (Fin.last M) = 1`, and
`(Vr (Fin.castSucc m) (Fin.castSucc m)).re + (Vt (Fin.castSucc m) (Fin.castSucc m)).re = 1`
reconstruct an energy-conserving `Φ : StarRisElements M` with `starRisTransMat Φ = Vt` and
`starRisReflMat Φ = Vr`. -/
theorem exists_starRisElements_of_rankOne_pb2 {Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hVt_psd : Vt.PosSemidef) (hVr_psd : Vr.PosSemidef)
    (hVt_rank : Vt.rank ≤ 1) (hVr_rank : Vr.rank ≤ 1)
    (hVt_last : Vt (Fin.last M) (Fin.last M) = 1)
    (hVr_last : Vr (Fin.last M) (Fin.last M) = 1)
    (hsum : ∀ m : Fin M,
      (Vr (Fin.castSucc m) (Fin.castSucc m)).re +
        (Vt (Fin.castSucc m) (Fin.castSucc m)).re = 1) :
    ∃ Φ : StarRisElements M,
      Φ.EnergyConserving ∧ starRisTransMat Φ = Vt ∧ starRisReflMat Φ = Vr := by
  obtain ⟨u, hu⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hVt_psd hVt_rank
  obtain ⟨v, hv⟩ := exists_vecMulVec_of_posSemidef_rank_le_one hVr_psd hVr_rank
  obtain ⟨huNorm, hu_last⟩ := phase_normalize_rankOne_vec hVt_last hu
  obtain ⟨hvNorm, hv_last⟩ := phase_normalize_rankOne_vec hVr_last hv
  let uNorm : Fin (M + 1) → ℂ := fun i ↦ star (u (Fin.last M)) * u i
  let vNorm : Fin (M + 1) → ℂ := fun i ↦ star (v (Fin.last M)) * v i
  let Φ : StarRisElements M := {
    betaT := fun m ↦ Complex.normSq (uNorm (Fin.castSucc m))
    betaR := fun m ↦ Complex.normSq (vNorm (Fin.castSucc m))
    thetaT := fun m ↦ phaseInTwoPi (uNorm (Fin.castSucc m))
    thetaR := fun m ↦ phaseInTwoPi (vNorm (Fin.castSucc m))
  }
  have hEc : Φ.EnergyConserving := by
    rw [StarRisElements.energyConserving_iff]
    intro m
    have hnormT : Complex.normSq (uNorm (Fin.castSucc m)) =
        (Vt (Fin.castSucc m) (Fin.castSucc m)).re := by
      have hentry := congrFun (congrFun huNorm (Fin.castSucc m)) (Fin.castSucc m)
      dsimp [uNorm]
      rw [hentry, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.ofReal_re]
    have hnormR : Complex.normSq (vNorm (Fin.castSucc m)) =
        (Vr (Fin.castSucc m) (Fin.castSucc m)).re := by
      have hentry := congrFun (congrFun hvNorm (Fin.castSucc m)) (Fin.castSucc m)
      dsimp [vNorm]
      rw [hentry, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
        Complex.ofReal_re]
    refine ⟨?_, Complex.normSq_nonneg _, Complex.normSq_nonneg _,
      (phaseInTwoPi_mem_Ico _).1, (phaseInTwoPi_mem_Ico _).2,
      (phaseInTwoPi_mem_Ico _).1, (phaseInTwoPi_mem_Ico _).2⟩
    dsimp [Φ]
    rw [hnormT, hnormR, add_comm]
    exact hsum m
  have hu_vec : starRisTransVec Φ = uNorm := by
    ext i
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · rw [starRisTransVec_last]
      exact hu_last.symm
    · rw [starRisTransVec_castSucc, StarRisElements.transDiag_apply]
      exact sqrt_normSq_mul_exp_phaseInTwoPi (uNorm (Fin.castSucc m))
  have hv_vec : starRisReflVec Φ = vNorm := by
    ext i
    refine Fin.lastCases ?_ (fun m ↦ ?_) i
    · rw [starRisReflVec_last]
      exact hv_last.symm
    · rw [starRisReflVec_castSucc, StarRisElements.reflDiag_apply]
      exact sqrt_normSq_mul_exp_phaseInTwoPi (vNorm (Fin.castSucc m))
  refine ⟨Φ, hEc, ?_, ?_⟩
  · rw [starRisTransMat_def, hu_vec, ← huNorm]
  · rw [starRisReflMat_def, hv_vec, ← hvNorm]

/-- Any rank-$\le 1$ solution `(Vt, Vr)` of `FeasiblePB2` paired with a power-feasible PSD precoder
`sdr` (`sdr.w0 = 0`, `0 ≤ sdr.c k`) reconstructs an energy-conserving STAR-RIS configuration `Φ`
for which `sdr` satisfies `FeasiblePB1Sdr`. -/
theorem feasiblePB1Sdr_of_rankOne_feasiblePB2 (net : IsacNetwork N M K I)
    (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {sdr : SdrPrecoders N K}
    (hp : sdr.totalPower ≤ net.pMax) (hpsd : sdr.IsPsd) (hw0 : sdr.w0 = 0)
    (hc0 : ∀ k : Fin K, 0 ≤ sdr.c k) {uT uR : Fin (M + 1) → ℂ} {τT τR : ℝ}
    {Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hpb2 : FeasiblePB2 net sdr uT uR τT τR Vt Vr)
    (hVtRank : Vt.rank ≤ 1) (hVrRank : Vr.rank ≤ 1) :
    ∃ Φ : StarRisElements M,
      Φ.EnergyConserving ∧
      starRisTransMat Φ = Vt ∧
      starRisReflMat Φ = Vr ∧
      FeasiblePB1Sdr net Φ sdr := by
  rw [feasiblePB2_iff] at hpb2
  rcases hpb2 with ⟨hVtPsd, hVrPsd, hr, hdiag, hVrLast, hVtLast, _, _⟩
  obtain ⟨Φ, hEc, hΦt, hΦr⟩ :=
    exists_starRisElements_of_rankOne_pb2 hVtPsd hVrPsd hVtRank hVrRank hVtLast hVrLast
      (fun m ↦ (hdiag m).1)
  refine ⟨Φ, hEc, hΦt, hΦr, ?_⟩
  rw [feasiblePB1Sdr_iff]
  refine ⟨hp, hpsd, ?_, ?_, hc0⟩
  · intro k
    have hcomm := (hr k).1
    rw [← hΦr] at hcomm
    exact (passiveCommonRateCond_iff net Φ sdr hpsd hw0 k (hσ k)).mpr hcomm
  · intro k
    have hpriv := (hr k).2
    rw [← hΦr] at hpriv
    exact (passivePrivateRateCond_iff net Φ sdr hpsd hw0 k (hσ k)).mpr hpriv

/-- When both `(Vt, Vr)` in `FeasiblePB2` and `sdr` satisfy rank-at-most-one constraints, they
reconstruct a jointly feasible pair `(Φ, prec)` for the original non-convex joint optimization
problem achieving the exact same sensing SINR. -/
theorem exists_feasiblePA_of_rankOne_feasiblePB2 [NeZero K] (net : IsacNetwork N M K I)
    (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {sdr : SdrPrecoders N K}
    (hp : sdr.totalPower ≤ net.pMax) (hpsd : sdr.IsPsd) (hw0 : sdr.w0 = 0)
    (hc0 : ∀ k : Fin K, 0 ≤ sdr.c k) (hrank : sdr.IsRankLeOne)
    {uT uR : Fin (M + 1) → ℂ} {τT τR : ℝ}
    {Vt Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hpb2 : FeasiblePB2 net sdr uT uR τT τR Vt Vr)
    (hVtRank : Vt.rank ≤ 1) (hVrRank : Vr.rank ≤ 1) :
    ∃ Φ : StarRisElements M, ∃ prec : RsmaPrecoders N K,
      Φ.EnergyConserving ∧
      starRisTransMat Φ = Vt ∧
      starRisReflMat Φ = Vr ∧
      prec.toSdrPrecoders = sdr ∧
      FeasiblePA net Φ prec ∧
      sensingSinr net Φ prec = sensingSinrCov net Φ sdr.transmitCov := by
  obtain ⟨Φ, hEc, hΦt, hΦr, hsdr⟩ :=
    feasiblePB1Sdr_of_rankOne_feasiblePB2 net hσ hp hpsd hw0 hc0 hpb2 hVtRank hVrRank
  have hpb1 : FeasiblePB1RankLeOne net Φ sdr := by
    rw [feasiblePB1RankLeOne_iff]
    exact ⟨hsdr, hrank⟩
  obtain ⟨prec, hpa, hto, hsinr⟩ :=
    exists_rsmaPrecoders_of_feasiblePB1RankLeOne net hEc hpb1
  exact ⟨Φ, prec, hEc, hΦt, hΦr, hto, hpa, hsinr⟩

end PassiveRatesAndSubproblem

end Papers.arxiv_2411_09154
