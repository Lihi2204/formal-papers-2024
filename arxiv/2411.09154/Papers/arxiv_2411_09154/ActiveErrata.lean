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
# Active Subproblem Rate Denominator and Sensing Elimination Counterexamples

Compiling counterexamples on genuine well-posed `IsacNetwork`, energy-conserving `StarRisElements`,
and rank-one `SdrPrecoders` carriers verifying the two active-beamforming statement discrepancies
documented under `## Formalization Notes` in `README.md` for `arXiv:2411.09154v1`:

1. **Active SDR rate denominators**: placing $\mathbf{W}_0$ inside the user summation in `(9d)`
   multiplies $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}_0)$ by $K$, strictly underestimating
   `sdrCommonRate` when $K = 2$, whereas placing $\mathbf{W}_0$ inside the $j \neq k$ summation in
   `(9e)` multiplies $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}_0)$ by $K - 1$, dropping dedicated
   sensing interference completely when $K = 1$.
2. **Sensing covariance elimination**: eliminating a non-collinear dedicated sensing covariance
   $\widehat{\mathbf{W}}_0$ via $\overline{\mathbf{W}}_c = \widehat{\mathbf{W}}_c + \zeta_c
   \widehat{\mathbf{W}}_0$ and $\overline{\mathbf{W}}_{\mathrm{p},k} =
   \widehat{\mathbf{W}}_{\mathrm{p},k} + \zeta_k \widehat{\mathbf{W}}_0$ violates rank-at-most-one
   precoder constraints for every scalar split satisfying $\zeta_c + \sum_k \zeta_k = 1$, and
   violates positive semidefiniteness if negative weights $\zeta_c, \zeta_k$ are permitted.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.erratumThm1Sdr`,
  `Papers.arxiv_2411_09154.erratum_thm1_feasiblePB1Lit`: rank-one feasible SDR precoder witness on
  `witnessNetwork` and `witnessStarRis`.
- `Papers.arxiv_2411_09154.erratum_pb1_rateLit_strict_lt`,
  `Papers.arxiv_2411_09154.erratum_pb1_privateRateLit_k1`: counterexamples for the literal rate
  denominators `sdrCommonRateLit` and `sdrPrivateRateLit`.
- `Papers.arxiv_2411_09154.erratum_thm1_lit_never_feasible`,
  `Papers.arxiv_2411_09154.erratum_thm1_not_rankLeOne`,
  `Papers.arxiv_2411_09154.erratum_thm1_neg_weight_not_psd`: universal infeasibility of
  `eliminateW0` under strict rank-one constraint `(9b)` (`FeasiblePB1Lit`), and counterexamples
  for rank-one preservation and missing weight nonnegativity in `eliminateW0`.

## Source correspondence

- Constraints `(9d)`–`(9e)` (`TCCN-double_column.tex:792-802`): `erratum_pb1_rateLit_strict_lt`,
  `erratum_pb1_privateRateLit_k1`.
- Constraint `(9b)` (`TCCN-double_column.tex:792`) & Theorem 1 (`\label{thm:my1}`, Eq. `(10)`,
  `TCCN-double_column.tex:811-831`): `erratumThm1Sdr`, `erratum_thm1_feasiblePB1Lit`,
  `erratum_thm1_lit_never_feasible`, `erratum_thm1_not_rankLeOne`,
  `erratum_thm1_neg_weight_not_psd`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder

section ActiveErrata

/-- Rank-one active precoder configuration on `witnessNetwork` ($N = M = K = 2$, $I = 1$) with
orthogonal communication beams $\bm{\varpi}_c = \bm{\varpi}_{\mathrm{p},1} = [1, 0]^T$,
$\bm{\varpi}_{\mathrm{p},2} = [0, 1]^T$, and non-collinear dedicated sensing beam
$\bm{\varpi}_0 = [1/2, 1/2]^T$. -/
noncomputable def erratumThm1Sdr : SdrPrecoders 2 2 where
  wC := Matrix.vecMulVec ![1, 0] (star ![1, 0])
  wP := ![Matrix.vecMulVec ![1, 0] (star ![1, 0]), Matrix.vecMulVec ![0, 1] (star ![0, 1])]
  w0 := Matrix.vecMulVec ![1 / 2, 1 / 2] (star ![1 / 2, 1 / 2])
  c := ![0, 0]

lemma erratumThm1Sdr_def :
    erratumThm1Sdr = {
      wC := Matrix.vecMulVec ![1, 0] (star ![1, 0])
      wP := ![Matrix.vecMulVec ![1, 0] (star ![1, 0]), Matrix.vecMulVec ![0, 1] (star ![0, 1])]
      w0 := Matrix.vecMulVec ![1 / 2, 1 / 2] (star ![1 / 2, 1 / 2])
      c := ![0, 0]
    } := by
  rfl

private lemma erratumThm1Sdr_isPsd : erratumThm1Sdr.IsPsd := by
  rw [SdrPrecoders.isPsd_iff, erratumThm1Sdr_def]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, fun k ↦ ?_,
    Matrix.posSemidef_vecMulVec_self_star _⟩
  fin_cases k <;> exact Matrix.posSemidef_vecMulVec_self_star _

private lemma erratumThm1Sdr_isRankOne : erratumThm1Sdr.IsRankOne := by
  rw [SdrPrecoders.isRankOne_iff, erratumThm1Sdr_def]
  have h10 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp at this
  have h01 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have := congrFun h 1
    simp at this
  have hhalf : (![1 / 2, 1 / 2] : Fin 2 → ℂ) ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp at this
  refine ⟨rank_vecMulVec_self_star_eq_one h10, fun k ↦ ?_,
    rank_vecMulVec_self_star_eq_one hhalf⟩
  fin_cases k
  · exact rank_vecMulVec_self_star_eq_one h10
  · exact rank_vecMulVec_self_star_eq_one h01

/-- `erratumThm1Sdr` satisfies both `FeasiblePB1Lit` and `FeasiblePB1RankOne` on the well-posed
network `witnessNetwork` and energy-conserving STAR-RIS `witnessStarRis`. -/
theorem erratum_thm1_feasiblePB1Lit :
    FeasiblePB1Lit witnessNetwork witnessStarRis erratumThm1Sdr ∧
      FeasiblePB1RankOne witnessNetwork witnessStarRis erratumThm1Sdr := by
  have hpsd_raw := SdrPrecoders.isPsd_iff.mp erratumThm1Sdr_isPsd
  have hwp := IsacNetwork.wellPosed_iff.mp witnessNetwork_wellPosed
  have hpow : erratumThm1Sdr.totalPower ≤ witnessNetwork.pMax := by
    rw [SdrPrecoders.totalPower_def, SdrPrecoders.transmitCov_def, erratumThm1Sdr_def,
      witnessNetwork_def]
    simp only [Fin.sum_univ_two, Matrix.trace_add, Complex.add_re,
      RsmaPrecoders.trace_vecMulVec_self_star, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hc0 : ∀ k : Fin 2, 0 ≤ erratumThm1Sdr.c k := fun k ↦ by
    fin_cases k <;> simp [erratumThm1Sdr_def]
  have hrc : ∀ k : Fin 2,
      (∑ j : Fin 2, erratumThm1Sdr.c j) ≤
        sdrCommonRate witnessNetwork witnessStarRis erratumThm1Sdr k := by
    intro k
    rw [sdrCommonRate_def]
    have hsumc : (∑ j : Fin 2, erratumThm1Sdr.c j) = 0 := by simp [erratumThm1Sdr_def]
    rw [hsumc]
    refine Real.logb_nonneg (by norm_num) ?_
    have hnum : 0 ≤ ((gtChannelOuter witnessNetwork witnessStarRis k *
        erratumThm1Sdr.wC).trace).re :=
      trace_gtChannelOuter_mul_nonneg witnessNetwork witnessStarRis k hpsd_raw.1
    have hden : 0 < (∑ i : Fin 2, ((gtChannelOuter witnessNetwork witnessStarRis k *
        erratumThm1Sdr.wP i).trace).re) +
        ((gtChannelOuter witnessNetwork witnessStarRis k * erratumThm1Sdr.w0).trace).re +
        witnessNetwork.sigmaSq k := by
      have hp : 0 ≤ ∑ i : Fin 2, ((gtChannelOuter witnessNetwork witnessStarRis k *
          erratumThm1Sdr.wP i).trace).re :=
        Finset.sum_nonneg fun i _ ↦
          trace_gtChannelOuter_mul_nonneg witnessNetwork witnessStarRis k (hpsd_raw.2.1 i)
      have h0 : 0 ≤ ((gtChannelOuter witnessNetwork witnessStarRis k *
          erratumThm1Sdr.w0).trace).re :=
        trace_gtChannelOuter_mul_nonneg witnessNetwork witnessStarRis k hpsd_raw.2.2
      have hσ : 0 < witnessNetwork.sigmaSq k := hwp.1 k
      linarith
    linarith [div_nonneg hnum hden.le]
  have hrcLit : ∀ k : Fin 2,
      (∑ j : Fin 2, erratumThm1Sdr.c j) ≤
        sdrCommonRateLit witnessNetwork witnessStarRis erratumThm1Sdr k := by
    intro k
    rw [sdrCommonRateLit_def]
    have hsumc : (∑ j : Fin 2, erratumThm1Sdr.c j) = 0 := by simp [erratumThm1Sdr_def]
    rw [hsumc]
    refine Real.logb_nonneg (by norm_num) ?_
    have hnum : 0 ≤ ((gtChannelOuter witnessNetwork witnessStarRis k *
        erratumThm1Sdr.wC).trace).re :=
      trace_gtChannelOuter_mul_nonneg witnessNetwork witnessStarRis k hpsd_raw.1
    have hden : 0 < (∑ i : Fin 2, ((gtChannelOuter witnessNetwork witnessStarRis k *
        (erratumThm1Sdr.wP i + erratumThm1Sdr.w0)).trace).re) + witnessNetwork.sigmaSq k := by
      have hp : 0 ≤ ∑ i : Fin 2, ((gtChannelOuter witnessNetwork witnessStarRis k *
          (erratumThm1Sdr.wP i + erratumThm1Sdr.w0)).trace).re :=
        Finset.sum_nonneg fun i _ ↦ trace_gtChannelOuter_mul_nonneg witnessNetwork witnessStarRis k
          ((hpsd_raw.2.1 i).add hpsd_raw.2.2)
      have hσ : 0 < witnessNetwork.sigmaSq k := hwp.1 k
      linarith
    linarith [div_nonneg hnum hden.le]
  have hrp : ∀ k : Fin 2,
      witnessNetwork.rateTh k ≤
        erratumThm1Sdr.c k + sdrPrivateRate witnessNetwork witnessStarRis erratumThm1Sdr k := by
    intro k
    fin_cases k <;> dsimp
    · rw [sdrPrivateRate_def, gtChannelOuter_def, witness_effGt0, erratumThm1Sdr_def]
      dsimp only
      have her : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
          ((Matrix.vecMulVec (![2, 1] : Fin 2 → ℂ) (star ![2, 1]) *
            (![Matrix.vecMulVec ![1, 0] (star ![1, 0]),
              Matrix.vecMulVec ![0, 1] (star ![0, 1])] :
                Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j).trace).re) = 1 := by
        rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
        rw [trace_vecMulVec_mul]
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [her]
      simp only [trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
        Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        witnessNetwork_def]
      norm_num
      rw [show (1 / 2 : ℝ) = Real.logb 2 (Real.sqrt 2) by
        rw [Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by norm_num)]
      norm_num
    · rw [sdrPrivateRate_def, gtChannelOuter_def, witness_effGt1, erratumThm1Sdr_def]
      dsimp only
      have her : (∑ j ∈ Finset.univ.erase (1 : Fin 2),
          ((Matrix.vecMulVec (![1, 2] : Fin 2 → ℂ) (star ![1, 2]) *
            (![Matrix.vecMulVec ![1, 0] (star ![1, 0]),
              Matrix.vecMulVec ![0, 1] (star ![0, 1])] :
                Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) j).trace).re) = 1 := by
        rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
        rw [trace_vecMulVec_mul]
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      rw [her]
      simp only [trace_vecMulVec_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
        Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        witnessNetwork_def]
      norm_num
      rw [show (1 / 2 : ℝ) = Real.logb 2 (Real.sqrt 2) by
        rw [Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]]
      refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
      rw [← sq_le_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by norm_num)]
      norm_num
  have hrpLit : ∀ k : Fin 2,
      witnessNetwork.rateTh k ≤
        erratumThm1Sdr.c k + sdrPrivateRateLit witnessNetwork witnessStarRis erratumThm1Sdr k := by
    intro k
    have h_eq : sdrPrivateRateLit witnessNetwork witnessStarRis erratumThm1Sdr k =
        sdrPrivateRate witnessNetwork witnessStarRis erratumThm1Sdr k := by
      fin_cases k <;> dsimp
      · rw [sdrPrivateRateLit_def, sdrPrivateRate_def,
          show Finset.univ.erase (0 : Fin 2) = {1} by decide]
        simp [Matrix.trace_add]
      · rw [sdrPrivateRateLit_def, sdrPrivateRate_def,
          show Finset.univ.erase (1 : Fin 2) = {0} by decide]
        simp [Matrix.trace_add]
    rw [h_eq]
    exact hrp k
  refine ⟨?_, ?_⟩
  · rw [feasiblePB1Lit_iff]
    exact ⟨hpow, erratumThm1Sdr_isPsd, erratumThm1Sdr_isRankOne, hrcLit, hrpLit, hc0⟩
  · rw [feasiblePB1RankOne_iff, feasiblePB1Sdr_iff]
    exact ⟨⟨hpow, erratumThm1Sdr_isPsd, hrc, hrp, hc0⟩, erratumThm1Sdr_isRankOne⟩

/-- On `witnessNetwork` (`WellPosed`) and `witnessStarRis` (`EnergyConserving`), `sdrCommonRateLit`
strictly underestimates `sdrCommonRate` at user `0` because summing $\mathrm{Tr}(\mathbf{H}_k
(\mathbf{W}_{\mathrm{p},i} + \mathbf{W}_0))$ over all $i \in \{1, \dots, K\}$ counts
$\mathrm{Tr}(\mathbf{H}_0 \mathbf{W}_0) = 9/4$ twice. -/
theorem erratum_pb1_rateLit_strict_lt :
    sdrCommonRateLit witnessNetwork witnessStarRis erratumThm1Sdr 0 <
      sdrCommonRate witnessNetwork witnessStarRis erratumThm1Sdr 0 := by
  rw [sdrCommonRateLit_def, sdrCommonRate_def, gtChannelOuter_def, witness_effGt0,
    erratumThm1Sdr_def, witnessNetwork_def]
  simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_vecMulVec_mul,
    Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- When $K = 1$ and $\mathrm{Tr}(\mathbf{H}_0 \mathbf{W}_0) > 0$, the $j \neq 0$ sum in
`sdrPrivateRateLit` is empty, dropping the dedicated sensing interference term
$+\,\mathrm{Tr}(\mathbf{H}_0 \mathbf{W}_0)$ completely and strictly overestimating
`sdrPrivateRate`. -/
theorem erratum_pb1_privateRateLit_k1 {N M I : ℕ} (net : IsacNetwork N M 1 I)
    (Φ : StarRisElements M) (sdr : SdrPrecoders N 1)
    (hσ : 0 < net.sigmaSq 0)
    (hP : 0 < ((gtChannelOuter net Φ 0 * sdr.wP 0).trace).re)
    (h0 : 0 < ((gtChannelOuter net Φ 0 * sdr.w0).trace).re) :
    sdrPrivateRate net Φ sdr 0 < sdrPrivateRateLit net Φ sdr 0 := by
  rw [sdrPrivateRate_def, sdrPrivateRateLit_def]
  have hempty : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by decide
  rw [hempty]
  simp only [Finset.sum_empty, zero_add]
  have hpos1 : 0 < 1 + ((gtChannelOuter net Φ 0 * sdr.wP 0).trace).re /
      (((gtChannelOuter net Φ 0 * sdr.w0).trace).re + net.sigmaSq 0) := by positivity
  refine Real.logb_lt_logb (by norm_num) hpos1 ?_
  have hden_lt : net.sigmaSq 0 < ((gtChannelOuter net Φ 0 * sdr.w0).trace).re + net.sigmaSq 0 := by
    linarith
  linarith [div_lt_div_of_pos_left hP hσ hden_lt]

/-- For every network `net`, STAR-RIS `Φ`, precoder `sdr`, and scalar weights `(ζc, ζ)`, the
eliminated precoder `sdr.eliminateW0 ζc ζ` has `w0 = 0` (rank `0 ≠ 1`), so it never satisfies the
strict rank-one feasibility predicate `FeasiblePB1Lit`. -/
theorem erratum_thm1_lit_never_feasible {N M K I : ℕ} (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (sdr : SdrPrecoders N K) (ζc : ℝ) (ζ : Fin K → ℝ) :
    ¬ FeasiblePB1Lit net Φ (sdr.eliminateW0 ζc ζ) := by
  intro h
  have hr0 := (SdrPrecoders.isRankOne_iff.mp (feasiblePB1Lit_iff.mp h).2.2.1).2.2
  rw [SdrPrecoders.eliminateW0_w0, Matrix.rank_zero] at hr0
  omega

private lemma not_rank_le_one_of_fin_two_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det ≠ 0) : ¬ (M.rank ≤ 1) := by
  have hr : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
  omega

/-- Starting from the rank-one feasible solution `erratumThm1Sdr` on `witnessNetwork` and
`witnessStarRis`, for every scalar split $(\zeta_c, \zeta_1, \zeta_2) \in \mathbb{R}^3$ satisfying
$\zeta_c + \zeta_1 + \zeta_2 = 1$, `erratumThm1Sdr.eliminateW0 ζc ζ` violates `IsRankLeOne` (at
least one active covariance matrix has rank $2$) and violates `FeasiblePB1Lit` (since
$\overline{\mathbf{W}}_0 = 0$ has rank $0 \neq 1$). -/
theorem erratum_thm1_not_rankLeOne (ζc : ℝ) (ζ : Fin 2 → ℝ)
    (hsum : ζc + ∑ k : Fin 2, ζ k = 1) :
    ¬ (erratumThm1Sdr.eliminateW0 ζc ζ).IsRankLeOne ∧
      ¬ FeasiblePB1Lit witnessNetwork witnessStarRis (erratumThm1Sdr.eliminateW0 ζc ζ) := by
  have hnot_rank : ¬ (erratumThm1Sdr.eliminateW0 ζc ζ).IsRankLeOne := by
    intro hrank
    rw [SdrPrecoders.isRankLeOne_iff] at hrank
    rcases hrank with ⟨hrC, hrP, _⟩
    by_cases hzc : ζc = 0
    · by_cases hz0 : ζ 0 = 0
      · have hz1 : ζ 1 ≠ 0 := by
          rw [Fin.sum_univ_two] at hsum
          intro hz1
          linarith
        have hdet : ((erratumThm1Sdr.eliminateW0 ζc ζ).wP 1).det ≠ 0 := by
          rw [SdrPrecoders.eliminateW0_wP, erratumThm1Sdr_def, Matrix.det_fin_two]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
            Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
          intro hEq
          have hring : (ζ 1 : ℂ) / 4 = 0 := by linear_combination hEq
          exact div_ne_zero (Complex.ofReal_ne_zero.mpr hz1) (by norm_num) hring
        exact not_rank_le_one_of_fin_two_det_ne_zero hdet (hrP 1)
      · have hdet : ((erratumThm1Sdr.eliminateW0 ζc ζ).wP 0).det ≠ 0 := by
          rw [SdrPrecoders.eliminateW0_wP, erratumThm1Sdr_def, Matrix.det_fin_two]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
            Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num
          intro hEq
          have hring : (ζ 0 : ℂ) / 4 = 0 := by linear_combination hEq
          exact div_ne_zero (Complex.ofReal_ne_zero.mpr hz0) (by norm_num) hring
        exact not_rank_le_one_of_fin_two_det_ne_zero hdet (hrP 0)
    · have hdet : (erratumThm1Sdr.eliminateW0 ζc ζ).wC.det ≠ 0 := by
        rw [SdrPrecoders.eliminateW0_wC, erratumThm1Sdr_def, Matrix.det_fin_two]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        intro hEq
        have hring : (ζc : ℂ) / 4 = 0 := by linear_combination hEq
        exact div_ne_zero (Complex.ofReal_ne_zero.mpr hzc) (by norm_num) hring
      exact not_rank_le_one_of_fin_two_det_ne_zero hdet hrC
  refine ⟨hnot_rank, fun hlit ↦ ?_⟩
  rw [feasiblePB1Lit_iff] at hlit
  have hr1 := SdrPrecoders.isRankOne_iff.mp hlit.2.2.1
  apply hnot_rank
  rw [SdrPrecoders.isRankLeOne_iff]
  exact ⟨hr1.1.le, fun k ↦ (hr1.2.1 k).le, by simp⟩

/-- Taking $\zeta_c = 2, \zeta_1 = -1, \zeta_2 = 0$ satisfies $\zeta_c + \sum_k \zeta_k = 1$, yet
`(erratumThm1Sdr.eliminateW0 2 ![-1, 0]).wP 0` fails positive semidefiniteness, showing that
nonnegativity $\zeta_c \ge 0$ and $\zeta_k \ge 0$ is necessary. -/
theorem erratum_thm1_neg_weight_not_psd :
    (2 : ℝ) + (∑ k : Fin 2, (![-1, 0] : Fin 2 → ℝ) k) = 1 ∧
      ¬ (erratumThm1Sdr.eliminateW0 2 ![-1, 0]).IsPsd := by
  refine ⟨by simp [Fin.sum_univ_two]; norm_num, fun hpsd ↦ ?_⟩
  rw [SdrPrecoders.isPsd_iff] at hpsd
  have hneg : 0 ≤ (star (![0, 1] : Fin 2 → ℂ) ⬝ᵥ
      ((erratumThm1Sdr.eliminateW0 2 ![-1, 0]).wP 0 *ᵥ (![0, 1] : Fin 2 → ℂ))).re :=
    (hpsd.2.1 0).re_dotProduct_nonneg ![0, 1]
  rw [SdrPrecoders.eliminateW0_wP, erratumThm1Sdr_def] at hneg
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_re] at hneg
  norm_num at hneg

end ActiveErrata

end Papers.arxiv_2411_09154
