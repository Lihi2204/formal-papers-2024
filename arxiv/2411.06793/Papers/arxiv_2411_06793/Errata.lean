module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijian Lu, Xin Weng, Li Xiao, "Service
   Deployment in the On-Demand Economy: Employees, Contractors, or Both?", arXiv:2411.06793,
   https://arxiv.org/abs/2411.06793. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06793/README.md.
-/

public import Papers.arxiv_2411_06793.Proliferation
import Papers.arxiv_2411_06793.HybridOpt

/-!
# Compiled-Source Discrepancy Counterexamples

Constructs explicit, verified counterexamples on the canonical uniform-measure and hybrid-model
carriers for all six compiled-source mathematical errata in Lu, Weng, and Xiao (*Service
Deployment in the On-Demand Economy: Employees, Contractors, or Both?*, `arXiv:2411.06793`).

## Main declarations

- `erratum_1_systemO_saturation`: `k_o ≤ K` saturation breaks Proposition `O-only` and Table 1.
- `erratum_2_laborWelfareO_printed`: printed `w_o` vs. hourly rate `lam_o * w_o / k_o` in Eq. `LW`.
- `erratum_3_profitRatioSO_upper`: upper bound `R ≤ V / (V - barCo)` fails when `barCo ≥ V`.
- `erratum_4a_optLWS_printed_and_unrestricted_quasi`, `erratum_4b_thresholdKL_upperENN_infty`:
  missing `w_s ≤ 1` cutoff and `QuasiconcaveOn`/`QuasiconvexOn` failures for labor thresholds.
- `erratum_5_no_interior_regime_S`: strict `optProfitS < optProfitH` rules out Regime `\mathcal{S}`.
- `erratum_6a_compareTO_printed_le_barK`, `erratum_6b_compareTO_printed_gt_barK`: missing `Λ` inside
  the second radical of `20240923-1` (`K ≤ barK`) and `20240923-3` (`K > barK`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Set

/-! ### Printed-Formula Definitions for Errata 2, 4, and 6 -/

/-- Contractor labor welfare formula as printed in Eq. `LW` (`main.tex:409`), using `w_o` instead
of the hourly earning rate `lam_o * w_o / k_o` inside the first uniform integral. -/
def laborWelfareOPrinted (K w_o k_o lam_o : ℝ) : ℝ :=
  K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then w_o else 0) -
    K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0)

/-- Unfolding lemma for `laborWelfareOPrinted`. -/
theorem laborWelfareOPrinted_def (K w_o k_o lam_o : ℝ) :
    laborWelfareOPrinted K w_o k_o lam_o =
      K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then w_o else 0) -
        K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0) := by rfl

/-- System S labor welfare formula as printed in `main.tex:1428`, omitting the `w_s ≤ 1` cutoff
of the uniform `[0, 1]` reservation integral. -/
def optLWSPrinted (Λ w_s μ_s : ℝ) : ℝ :=
  (1 - w_s / 2) * (Real.sqrt (w_s * Λ / μ_s) + w_s * Λ / μ_s)

/-- Unfolding lemma for `optLWSPrinted`. -/
theorem optLWSPrinted_def (Λ w_s μ_s : ℝ) :
    optLWSPrinted Λ w_s μ_s =
      (1 - w_s / 2) * (Real.sqrt (w_s * Λ / μ_s) + w_s * Λ / μ_s) := by rfl

/-- Printed inequality condition `20240923-1` (`main.tex:1668`) for `K ≤ barK`, omitting `Λ`
inside the second radical. -/
def PrintedInSetT1LeCond (V Λ K w_s μ_s μ_o lam_o : ℝ) : Prop :=
  let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
    Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
  let t := barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ)
  0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
    (L_o + 1) + Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) -
      Real.sqrt (V * Λ + 1) ≥ 0 ∧
    2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0

/-- Unfolding lemma for `PrintedInSetT1LeCond`. -/
theorem printedInSetT1LeCond_iff {V Λ K w_s μ_s μ_o lam_o : ℝ} :
    PrintedInSetT1LeCond V Λ K w_s μ_s μ_o lam_o ↔
      let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
        Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
      let t := barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ)
      0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
        (L_o + 1) + Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) -
          Real.sqrt (V * Λ + 1) ≥ 0 ∧
        2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0 := .rfl

/-- Printed inequality condition `20240923-3` (`main.tex:1686`) for `K > barK`, omitting `Λ`
inside the second radical. -/
def PrintedInSetT1GtCond (_V Λ K w_s μ_s μ_o lam_o : ℝ) : Prop :=
  let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
    Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
  let t := barLo Λ K μ_o / Λ
  0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
    L_o + Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - barLo Λ K μ_o ≥ 0 ∧
    2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0

/-- Unfolding lemma for `PrintedInSetT1GtCond`. -/
theorem printedInSetT1GtCond_iff {_V Λ K w_s μ_s μ_o lam_o : ℝ} :
    PrintedInSetT1GtCond _V Λ K w_s μ_s μ_o lam_o ↔
      let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
        Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
      let t := barLo Λ K μ_o / Λ
      0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
        L_o + Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - barLo Λ K μ_o ≥ 0 ∧
        2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0 := .rfl

/-! ### Erratum 1: Uniform-CDF Saturation `k_o ≤ K` in System O -/

/-- Erratum 1 (`main.tex:490-499, 578-592, 1259, 1305`): omitting `k_o ≤ K` from Eq.
`(2024-May-3)` renders the Proposition `O-only` / Table 1 closed-form policy infeasible for
`IsFeasibleO` and strictly inflates the quadratic relaxation `optProfitOQuad` above `optProfitO`.
Witness: `(V, Λ, μ_o, K) = (15, 1, 20, 1 / 100)` satisfies `barK < K` strictly. -/
theorem erratum_1_systemO_saturation :
    let V : ℝ := 15; let Λ : ℝ := 1; let μ_o : ℝ := 20; let K : ℝ := 1 / 100
    barK V Λ μ_o < K ∧ barLo Λ K μ_o = 1 ∧ K < optStaffO V Λ K μ_o ∧
    ¬ IsFeasibleO V Λ K μ_o (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o)
        (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o) ∧
    optProfitO V Λ K μ_o ≤ 3 ∧ (13 : ℝ) = optProfitOQuad V Λ K μ_o := by
  intro V Λ μ_o K
  have hsq : Real.sqrt (V * Λ + 1) = 4 := by
    dsimp [V, Λ]; rw [show (15 : ℝ) * 1 + 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbarK : barK V Λ μ_o = 1 / 1350 := by
    rw [barK_def, hsq]; dsimp [Λ, μ_o]; norm_num
  have hKbar : barK V Λ μ_o < K := by rw [hbarK]; dsimp [K]; norm_num
  have hbarLo : barLo Λ K μ_o = 1 :=
    (barLo_unique (by norm_num : 0 < Λ) (by norm_num : 0 < K) (by norm_num : 0 < μ_o)
      one_pos (by dsimp [Λ, K, μ_o]; norm_num)).symm
  have hstaff : optStaffO V Λ K μ_o = 1 / 10 := by
    rw [optStaffO_eq_of_ge hKbar.le, hbarLo]
    dsimp [Λ, μ_o]; norm_num
  have hnfeas : ¬ IsFeasibleO V Λ K μ_o (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o)
      (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o) := by
    intro hf
    rcases isFeasibleO_iff.mp hf with ⟨_, _, _, _, _, heq⟩ | ⟨hk0, _, _, _, _⟩
    · have hkK : optStaffO V Λ K μ_o ≤ K :=
        heq ▸ mul_le_of_le_one_right (by norm_num : 0 ≤ K) (unifProb_le_one _)
      dsimp [K] at hkK; linarith
    · linarith
  have hopt_le : optProfitO V Λ K μ_o ≤ 3 := by
    rw [optProfitO_def]
    refine csSup_le (feasibleProfitsO_nonempty V Λ K μ_o) ?_
    rintro π hm; obtain ⟨po, wo, ko, lo, Wo, hf, rfl⟩ := mem_feasibleProfitsO_iff.mp hm
    rcases isFeasibleO_iff.mp hf with ⟨hw, hk, hlamk, hW, hlam, heq⟩ | ⟨_, hl0, _, _, _⟩
    · have hlo_pos := (contractor_quad_cost (by norm_num : 0 < K) hw hk heq).1
      have hkK : ko ≤ K := heq ▸ mul_le_of_le_one_right (by norm_num : 0 ≤ K) (unifProb_le_one _)
      have hlo_lt : lo < 1 / 5 := lt_of_lt_of_le hlamk (by dsimp [K, μ_o] at hkK ⊢; linarith)
      have hW_pos : 0 < Wo := hW ▸ leadTime_pos hlamk
      have hp_le : po ≤ V := by
        rw [arrivalRateS_eq_of_pos hW_pos] at hlam
        by_contra hlt
        have hnonpos : (V - po) / Wo ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hW_pos.le
        rw [min_eq_left (hnonpos.trans zero_le_one), max_eq_left hnonpos, mul_zero] at hlam
        linarith
      rw [profitO_def]; nlinarith [mul_nonneg hlo_pos.le hw]
    · rw [profitO_def, hl0]; norm_num
  have hquad : optProfitOQuad V Λ K μ_o = 13 := by
    rw [optProfitOQuad_eq_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num) hKbar.le,
      barCo_def, hbarLo]
    dsimp [V, Λ]; norm_num
  exact ⟨hKbar, hbarLo, by dsimp [K]; linarith, hnfeas, hopt_le, hquad.symm⟩

/-! ### Erratum 2: Eq. `LW` Contractor Integrand Error (`main.tex:409`) -/

/-- Erratum 2 (`main.tex:409`): Eq. `LW` integrates `w_o` rather than the hourly earning rate
`lam_o * w_o / k_o`, violating `SW = π + LW + CS` even at an exact interior optimal System O
policy `(V, Λ, K, μ_o) = (3, 1, 4, 1)` where `(p_o, w_o, k_o, lam_o, W_o) = (2, 1, 2, 1, 1)`. -/
theorem erratum_2_laborWelfareO_printed :
    let V : ℝ := 3; let Λ : ℝ := 1; let K : ℝ := 4; let μ_o : ℝ := 1
    let p_o : ℝ := 2; let w_o : ℝ := 1; let k_o : ℝ := 2; let lam_o : ℝ := 1; let W_o : ℝ := 1
    barK V Λ μ_o = K ∧ barLo Λ K μ_o = 1 ∧
    optPriceO V Λ K μ_o = p_o ∧ optWageO V Λ K μ_o = w_o ∧ optStaffO V Λ K μ_o = k_o ∧
      optLamO V Λ K μ_o = lam_o ∧ optWaitO V Λ K μ_o = W_o ∧
    IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o ∧
      profitO p_o w_o lam_o = optProfitO V Λ K μ_o ∧
    laborWelfareO K w_o k_o lam_o = 1 / 2 ∧ laborWelfareOPrinted K w_o k_o lam_o = 3 / 2 ∧
    profitO p_o w_o lam_o + laborWelfareOPrinted K w_o k_o lam_o +
        consumerSurplusO V Λ p_o W_o ≠
      socialWelfareO V Λ K p_o w_o k_o lam_o W_o := by
  intro V Λ K μ_o p_o w_o k_o lam_o W_o
  have hsq : Real.sqrt (V * Λ + 1) = 2 := by
    dsimp [V, Λ]; rw [show (3 : ℝ) * 1 + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbarK : barK V Λ μ_o = K := by rw [barK_def, hsq]; dsimp [Λ, K, μ_o]; norm_num
  have hbarLo : barLo Λ K μ_o = 1 :=
    (barLo_unique (by norm_num : 0 < Λ) (by norm_num : 0 < K) (by norm_num : 0 < μ_o)
      one_pos (by dsimp [Λ, K, μ_o]; norm_num)).symm
  have hp : optPriceO V Λ K μ_o = p_o := by
    rw [optPriceO_eq_of_ge hbarK.le, hbarLo]; dsimp [V, Λ, p_o]; norm_num
  have hlam : optLamO V Λ K μ_o = lam_o := by
    simp only [optLamO_def, hbarK.le, ↓reduceIte]; rfl
  have hW : optWaitO V Λ K μ_o = W_o := by
    rw [optWaitO_eq_of_ge hbarK.le, hbarLo]; dsimp [Λ, W_o]; norm_num
  have hk : optStaffO V Λ K μ_o = k_o := by
    rw [optStaffO_eq_of_ge hbarK.le, hbarLo]; dsimp [Λ, μ_o, k_o]; norm_num
  have hw : optWageO V Λ K μ_o = w_o := by
    rw [optWageO_eq_of_ge (by norm_num) (by norm_num) (by norm_num) hbarK.le, hbarLo]
    dsimp [Λ, w_o]; norm_num
  have hfeas : IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o := by
    rw [← hp, ← hw, ← hk, ← hlam, ← hW]
    exact isFeasibleO_opt_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hk])
  have hopt : profitO p_o w_o lam_o = optProfitO V Λ K μ_o := by
    rw [← hp, ← hw, ← hlam, profitO_opt (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      ← optProfitOQuad_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      optProfitO_eq_optProfitOQuad_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by linarith [hk])]
  have hlw : laborWelfareO K w_o k_o lam_o = 1 / 2 := by
    rw [laborWelfareO_def, show lam_o * w_o / k_o = 1 / 2 by dsimp [lam_o, w_o, k_o]; norm_num,
      unifIntegral_sub_posPart_of_mem_Icc (by constructor <;> norm_num)]; dsimp [K]; norm_num
  have hlwp : laborWelfareOPrinted K w_o k_o lam_o = 3 / 2 := by
    rw [laborWelfareOPrinted_def,
      show lam_o * w_o / k_o = 1 / 2 by dsimp [lam_o, w_o, k_o]; norm_num,
      unifIntegral_const_le, unifIntegral_id_le]
    dsimp [K, w_o]; norm_num
  have hsw := socialWelfareO_eq_profit_add_laborWelfare_add_consumerSurplus hfeas
    (Or.inl (by dsimp [k_o]; norm_num))
  exact ⟨hbarK, hbarLo, hp, hw, hk, hlam, hW, hfeas, hopt, hlw, hlwp, by linarith⟩

/-! ### Erratum 3: Missing `barCo < V` Side Condition in `thm-compare-SO` (`main.tex:617`) -/

/-- Erratum 3 (`main.tex:617`): the profit-ratio upper bound `R(w_s, K) ≤ V / (V - barCo)` fails
whenever `barCo ≥ V`. At `(V, Λ, K, w_s, μ_s, μ_o) = (2, 1, 1 / 10, 1 / 100, 1, 1)`, all standing
and uniform-interiority hypotheses hold (`barCs ≤ V`, `optStaffO ≤ K`), yet `V < barCo`, giving
`V / (V - barCo) < 0 < profitRatioSOExact = profitRatioSO`. -/
theorem erratum_3_profitRatioSO_upper :
    let V : ℝ := 2; let Λ : ℝ := 1; let K : ℝ := 1 / 10; let w_s : ℝ := 1 / 100
    let μ_s : ℝ := 1; let μ_o : ℝ := 1
    barCs Λ w_s μ_s ≤ V ∧ μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ ∧
    optStaffO V Λ K μ_o ≤ K ∧ V < barCo Λ K μ_o ∧
    V / (V - barCo Λ K μ_o) < 0 ∧ 0 < profitRatioSO V Λ K w_s μ_s μ_o ∧
    profitRatioSOExact V Λ K w_s μ_s μ_o = profitRatioSO V Λ K w_s μ_s μ_o := by
  intro V Λ K w_s μ_s μ_o
  have hCs : barCs Λ w_s μ_s ≤ V := by
    rw [barCs_def, show w_s / (Λ * μ_s) = (1 / 10 : ℝ) ^ 2 by dsimp [w_s, Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [V, w_s, μ_s]; norm_num
  have hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ := by
    have hlt2 : Real.sqrt (V * Λ + 1) < 2 := by
      calc Real.sqrt (V * Λ + 1) = Real.sqrt 3 := by dsimp [V, Λ]; norm_num
        _ < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hgt1 : 1 < Real.sqrt (V * Λ + 1) := one_lt_sqrt_mul_add_one (by norm_num) (by norm_num)
    dsimp [μ_o, Λ]; nlinarith
  have hstaff : optStaffO V Λ K μ_o ≤ K :=
    optStaffO_le_K_of_cond (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond
  have h4 : 4 < barLo Λ K μ_o :=
    (barLo_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
      (by dsimp [Λ, K, μ_o]; norm_num)
  have hCo : V < barCo Λ K μ_o := by
    rw [barCo_def]; dsimp [V, Λ]; nlinarith
  have hCs_lt : barCs Λ w_s μ_s < V := by
    rw [barCs_def, show w_s / (Λ * μ_s) = (1 / 10 : ℝ) ^ 2 by dsimp [w_s, Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [V, w_s, μ_s]; norm_num
  have hratio_pos : 0 < profitRatioSO V Λ K w_s μ_s μ_o := by
    rw [profitRatioSO_def, optProfitS_eq_of_ge (by norm_num) (by norm_num) (by norm_num) hCs]
    refine div_pos (mul_pos (by norm_num) (sub_pos.mpr hCs_lt)) ?_
    rw [optProfitOQuad_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact optProfitOFormula_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hCs, hcond, hstaff, hCo, div_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hCo),
    hratio_pos, profitRatioSOExact_eq_of_cond (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hcond⟩

/-! ### Erratum 4: Labor-Welfare Truncation and Quasiconcavity/Quasiconvexity Failures -/

/-- Erratum 4a (`main.tex:647, 1428`): the printed `LW^S` formula ignores the `w_s ≤ 1` cutoff of
the `[0, 1]` reservation integral (returning `0` at `w_s = 2` and `< 0` at `w_s = 4` even while
`barCs ≤ V`). Moreover, on `{w_s | 0 < w_s ∧ barCs ≤ V}` (without `w_s ≤ 1`), `optLWS`,
`thresholdKL_lower`, and `thresholdKL_lowerENN` fail `QuasiconcaveOn`, and `thresholdKL_upper` and
`thresholdKL_upperENN` fail `QuasiconvexOn` at `(w₁, w_mid, w₂) = (81 / 100, 1, 2)` for
`(V, Λ, μ_s, μ_o) = (15, 1, 1, 1 / 5)`. -/
theorem erratum_4a_optLWS_printed_and_unrestricted_quasi :
    let V : ℝ := 15; let Λ : ℝ := 1; let μ_s : ℝ := 1; let μ_o : ℝ := 1 / 5
    let S : Set ℝ := {w_s | 0 < w_s ∧ barCs Λ w_s μ_s ≤ V}
    barCs Λ 2 μ_s ≤ V ∧ optLWSPrinted Λ 2 μ_s = 0 ∧ 0 < optLWS V Λ 2 μ_s ∧
    barCs Λ 4 μ_s ≤ V ∧ optLWSPrinted Λ 4 μ_s < 0 ∧ 0 < optLWS V Λ 4 μ_s ∧
    (81 / 100 : ℝ) ∈ S ∧ (1 : ℝ) ∈ S ∧ (2 : ℝ) ∈ S ∧
    ¬ QuasiconcaveOn ℝ S (fun w_s ↦ optLWS V Λ w_s μ_s) ∧
    ¬ QuasiconcaveOn ℝ S (fun w_s ↦ thresholdKL_lower V Λ w_s μ_s μ_o) ∧
    ¬ QuasiconvexOn ℝ S (fun w_s ↦ thresholdKL_upper V Λ w_s μ_s μ_o) ∧
    thresholdKL_lowerENN V Λ 1 μ_s μ_o <
      min (thresholdKL_lowerENN V Λ (81 / 100) μ_s μ_o)
        (thresholdKL_lowerENN V Λ 2 μ_s μ_o) ∧
    max (thresholdKL_upperENN V Λ (81 / 100) μ_s μ_o)
        (thresholdKL_upperENN V Λ 2 μ_s μ_o) <
      thresholdKL_upperENN V Λ 1 μ_s μ_o := by
  intro V Λ μ_s μ_o S
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hCs1 : barCs Λ 1 μ_s ≤ V := by rw [barCs_def]; dsimp [Λ, μ_s, V]; norm_num
  have hCs81 : barCs Λ (81 / 100) μ_s ≤ V := by
    rw [barCs_def, show (81 / 100 : ℝ) / (Λ * μ_s) = (9 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [Λ, μ_s, V]; norm_num
  have hCs2 : barCs Λ 2 μ_s ≤ V := by
    rw [barCs_def]; dsimp [Λ, μ_s, V]; norm_num; linarith
  have hCs4 : barCs Λ 4 μ_s ≤ V := by
    rw [barCs_def, show (4 : ℝ) / (Λ * μ_s) = 2 ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [Λ, μ_s, V]; norm_num
  have hpr2 : optLWSPrinted Λ 2 μ_s = 0 := by rw [optLWSPrinted_def]; norm_num
  have hpr4 : optLWSPrinted Λ 4 μ_s < 0 := by
    rw [optLWSPrinted_def, show (4 : ℝ) * Λ / μ_s = 2 ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hlws81 : optLWS V Λ (81 / 100) μ_s = 20349 / 20000 := by
    rw [optLWS_eq_of_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCs81,
      show (81 / 100 : ℝ) * Λ / μ_s = (9 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hlws1 : optLWS V Λ 1 μ_s = 1 := by
    rw [optLWS_eq_of_mem_Icc (by norm_num) (by norm_num) le_rfl (by norm_num) hCs1]
    dsimp [Λ, μ_s]; norm_num
  have hlws2 : 3 / 2 < optLWS V Λ 2 μ_s := by
    rw [optLWS_eq_of_ge_one (by norm_num) hCs2]
    have h2 : (1 / 2 : ℝ) < Real.sqrt (1 / (1 * 2)) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (1 / (1 * 2)) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [Λ, μ_s] at h2 ⊢; nlinarith
  have hsq16 : Real.sqrt (V * Λ + 1) = 4 := by
    dsimp [V, Λ]; rw [show (15 : ℝ) * 1 + 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlws2_le : optLWS V Λ 2 μ_s ≤ 3 := by
    rw [optLWS_eq_of_ge_one (by norm_num) hCs2]
    have hinv : Real.sqrt (Λ / (μ_s * 2)) < 1 := by
      calc Real.sqrt (Λ / (μ_s * 2)) = Real.sqrt (1 / 2) := by dsimp [Λ, μ_s]; norm_num
        _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 1 := Real.sqrt_one
    dsimp [Λ, μ_s]; nlinarith
  have hm81 : (81 / 100 : ℝ) ∈ S := ⟨by norm_num, hCs81⟩
  have hm1 : (1 : ℝ) ∈ S := ⟨by norm_num, hCs1⟩
  have hm2 : (2 : ℝ) ∈ S := ⟨by norm_num, hCs2⟩
  have hcomb : (100 / 119 : ℝ) • (81 / 100 : ℝ) + (19 / 119 : ℝ) • (2 : ℝ) = 1 := by
    simp only [smul_eq_mul]; norm_num
  have hnq_lws : ¬ QuasiconcaveOn ℝ S (fun w_s ↦ optLWS V Λ w_s μ_s) := by
    intro hqc
    have hle := (quasiconcaveOn_iff_min_le.mp hqc).2 hm81 hm2 (by norm_num : (0 : ℝ) ≤ 100 / 119)
      (by norm_num : (0 : ℝ) ≤ 19 / 119) (by norm_num)
    rw [hcomb, hlws1, hlws81] at hle
    linarith [le_min (by norm_num : (20349 / 20000 : ℝ) ≤ 20349 / 20000)
      (by linarith : (20349 / 20000 : ℝ) ≤ optLWS V Λ 2 μ_s)]
  have h1_le : (1 : ℝ) ≤ 4 * (4 - 1) / 4 := by norm_num
  have h81_le : (20349 / 20000 : ℝ) ≤ 4 * (4 - 1) / 4 := by norm_num
  have h2_le : optLWS V Λ 2 μ_s ≤ 4 * (4 - 1) / 4 := by linarith [hlws2_le]
  have hKL_l1 : thresholdKL_lower V Λ 1 μ_s μ_o <
      thresholdKL_lower V Λ (81 / 100) μ_s μ_o := by
    simp only [thresholdKL_lower_def, hsq16, hlws1, hlws81, h1_le, h81_le, ↓reduceIte]
    dsimp [Λ, μ_o]; norm_num
  have hKL_l2 : thresholdKL_lower V Λ 1 μ_s μ_o < thresholdKL_lower V Λ 2 μ_s μ_o := by
    simp only [thresholdKL_lower_def, hsq16, hlws1, h1_le, h2_le, ↓reduceIte]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) (by positivity))
      (by positivity)
  have hnq_KL_low : ¬ QuasiconcaveOn ℝ S (fun w_s ↦ thresholdKL_lower V Λ w_s μ_s μ_o) := by
    intro hqc
    have hle := (quasiconcaveOn_iff_min_le.mp hqc).2 hm81 hm2 (by norm_num : (0 : ℝ) ≤ 100 / 119)
      (by norm_num : (0 : ℝ) ≤ 19 / 119) (by norm_num)
    rw [hcomb] at hle; exact (lt_min hKL_l1 hKL_l2).not_ge hle
  have hpool_anti {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      2 * Λ ^ 2 * (1 + b) / (μ_o ^ 2 * b ^ 3) < 2 * Λ ^ 2 * (1 + a) / (μ_o ^ 2 * a ^ 3) := by
    have hr := (div_lt_div_iff₀ (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + b)).mp
      (barLo_ratio_strictMono ha.le (ha.trans hab).le hab)
    rw [div_lt_div_iff₀ (mul_pos (sq_pos_of_pos (by norm_num : 0 < μ_o)) (pow_pos (ha.trans hab) 3))
      (mul_pos (sq_pos_of_pos (by norm_num : 0 < μ_o)) (pow_pos ha 3))]
    nlinarith [show 0 < 2 * Λ ^ 2 * μ_o ^ 2 by dsimp [Λ, μ_o]; positivity]
  have hKL_u_eval {w : ℝ} (hw_gt : 1 < optLWS V Λ w μ_s) (hw_le : optLWS V Λ w μ_s ≤ 3) :
      thresholdKL_upper V Λ w μ_s μ_o < thresholdKL_upper V Λ 1 μ_s μ_o := by
    have hw_le' : optLWS V Λ w μ_s ≤ 4 * (4 - 1) / 4 := by linarith
    simp only [thresholdKL_upper_def, hsq16, hlws1, h1_le, hw_le', ↓reduceIte, mul_one]
    have h17 : (1 : ℝ) < Real.sqrt (1 + 16) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 16) := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hL1 : 0 < (Real.sqrt (1 + 16) - 1) / 2 := div_pos (sub_pos.mpr h17) two_pos
    have hL_lt : (Real.sqrt (1 + 16) - 1) / 2 <
        (Real.sqrt (1 + 16 * optLWS V Λ w μ_s) - 1) / 2 :=
      div_lt_div_of_pos_right (sub_lt_sub_right (Real.sqrt_lt_sqrt (by norm_num) (by linarith)) 1)
        two_pos
    exact hpool_anti hL1 hL_lt
  have hKL_u1 := hKL_u_eval (by rw [hlws81]; norm_num) (by rw [hlws81]; norm_num)
  have hKL_u2 := hKL_u_eval (by linarith) hlws2_le
  have hnq_KL_upp : ¬ QuasiconvexOn ℝ S (fun w_s ↦ thresholdKL_upper V Λ w_s μ_s μ_o) := by
    intro hqx
    have hle := (quasiconvexOn_iff_le_max.mp hqx).2 hm81 hm2 (by norm_num : (0 : ℝ) ≤ 100 / 119)
      (by norm_num : (0 : ℝ) ≤ 19 / 119) (by norm_num)
    rw [hcomb] at hle; exact (max_lt hKL_u1 hKL_u2).not_ge hle
  have hlow_pos1 : 0 < thresholdKL_lower V Λ 1 μ_s μ_o := by
    simp only [thresholdKL_lower_def, hsq16, hlws1, h1_le, ↓reduceIte]; positivity
  have hlow_pos81 : 0 < thresholdKL_lower V Λ (81 / 100) μ_s μ_o := hlow_pos1.trans hKL_l1
  have hlow_pos2 : 0 < thresholdKL_lower V Λ 2 μ_s μ_o := hlow_pos1.trans hKL_l2
  have hupp_pos81 : 0 < thresholdKL_upper V Λ (81 / 100) μ_s μ_o := by
    simp only [thresholdKL_upper_def, hsq16, hlws81, h81_le, ↓reduceIte]
    have hgt1 : (1 : ℝ) < Real.sqrt (1 + 16 * (20349 / 20000 : ℝ)) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 16 * (20349 / 20000 : ℝ)) :=
          Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hL : 0 < (Real.sqrt (1 + 16 * (20349 / 20000 : ℝ)) - 1) / 2 := by linarith
    positivity
  have hupp_pos2 : 0 < thresholdKL_upper V Λ 2 μ_s μ_o := by
    simp only [thresholdKL_upper_def, hsq16, h2_le, ↓reduceIte]
    have hgt1 : (1 : ℝ) < Real.sqrt (1 + 16 * optLWS V Λ 2 μ_s) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + 16 * optLWS V Λ 2 μ_s) :=
          Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hL : 0 < (Real.sqrt (1 + 16 * optLWS V Λ 2 μ_s) - 1) / 2 := by linarith
    positivity
  have hENN_low : thresholdKL_lowerENN V Λ 1 μ_s μ_o <
      min (thresholdKL_lowerENN V Λ (81 / 100) μ_s μ_o)
        (thresholdKL_lowerENN V Λ 2 μ_s μ_o) := by
    simp only [thresholdKL_lowerENN_def, hsq16, hlws1, hlws81, h1_le, h81_le, h2_le, ↓reduceIte]
    exact lt_min ((ENNReal.ofReal_lt_ofReal_iff hlow_pos81).mpr hKL_l1)
      ((ENNReal.ofReal_lt_ofReal_iff hlow_pos2).mpr hKL_l2)
  have hENN_upp : max (thresholdKL_upperENN V Λ (81 / 100) μ_s μ_o)
      (thresholdKL_upperENN V Λ 2 μ_s μ_o) < thresholdKL_upperENN V Λ 1 μ_s μ_o := by
    simp only [thresholdKL_upperENN_def, hsq16, hlws1, hlws81, h1_le, h81_le, h2_le, ↓reduceIte]
    have hupp_pos1 := hupp_pos81.trans hKL_u1
    exact max_lt ((ENNReal.ofReal_lt_ofReal_iff hupp_pos1).mpr hKL_u1)
      ((ENNReal.ofReal_lt_ofReal_iff hupp_pos1).mpr hKL_u2)
  exact ⟨hCs2, hpr2, optLWS_pos_of_ge (by norm_num) (by norm_num) (by norm_num) hCs2, hCs4,
    hpr4, optLWS_pos_of_ge (by norm_num) (by norm_num) (by norm_num) hCs4, hm81, hm1, hm2,
    hnq_lws, hnq_KL_low, hnq_KL_upp, hENN_low, hENN_upp⟩

/-- Erratum 4b (`main.tex:1442`): under the `∞` fallback (`thresholdKL_upperENN`) when
`optLWS > LW_max`, `thresholdKL_upperENN` fails `QuasiconvexOn`-style inequality even on the
restricted interval `I = {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}` because finite values at
`w₁ = 49 / 100` and `w₂ = 1` surround a convex combination `81 / 100` at which
`thresholdKL_upperENN` jumps to `⊤`. -/
theorem erratum_4b_thresholdKL_upperENN_infty :
    let V : ℝ := 56049 / 10000; let Λ : ℝ := 1; let μ_s : ℝ := 1; let μ_o : ℝ := 1 / 5
    let I : Set ℝ := {w_s | 0 < w_s ∧ w_s ≤ 1 ∧ barCs Λ w_s μ_s ≤ V}
    (49 / 100 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧ (81 / 100 : ℝ) ∈ I ∧
    (19 / 51 : ℝ) * (49 / 100) + (32 / 51) * 1 = 81 / 100 ∧
    thresholdKL_upperENN V Λ (49 / 100) μ_s μ_o < ⊤ ∧
    thresholdKL_upperENN V Λ 1 μ_s μ_o < ⊤ ∧
    thresholdKL_upperENN V Λ (81 / 100) μ_s μ_o = ⊤ := by
  intro V Λ μ_s μ_o I
  have hsq : Real.sqrt (V * Λ + 1) = 257 / 100 := by
    dsimp [V, Λ]
    rw [show (56049 / 10000 : ℝ) * 1 + 1 = (257 / 100) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hCs49 : barCs Λ (49 / 100) μ_s ≤ V := by
    rw [barCs_def, show (49 / 100 : ℝ) / (Λ * μ_s) = (7 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [Λ, μ_s, V]; norm_num
  have hCs81 : barCs Λ (81 / 100) μ_s ≤ V := by
    rw [barCs_def, show (81 / 100 : ℝ) / (Λ * μ_s) = (9 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [Λ, μ_s, V]; norm_num
  have hCs1 : barCs Λ 1 μ_s ≤ V := by rw [barCs_def]; dsimp [Λ, μ_s, V]; norm_num
  have hlws49 : optLWS V Λ (49 / 100) μ_s = 17969 / 20000 := by
    rw [optLWS_eq_of_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCs49,
      show (49 / 100 : ℝ) * Λ / μ_s = (7 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hlws81 : optLWS V Λ (81 / 100) μ_s = 20349 / 20000 := by
    rw [optLWS_eq_of_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) hCs81,
      show (81 / 100 : ℝ) * Λ / μ_s = (9 / 10) ^ 2 by dsimp [Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hlws1 : optLWS V Λ 1 μ_s = 1 := by
    rw [optLWS_eq_of_mem_Icc (by norm_num) (by norm_num) le_rfl (by norm_num) hCs1]
    dsimp [Λ, μ_s]; norm_num
  have h49_le : (17969 / 20000 : ℝ) ≤ (257 / 100) * ((257 / 100) - 1) / 4 := by norm_num
  have h1_le : (1 : ℝ) ≤ (257 / 100) * ((257 / 100) - 1) / 4 := by norm_num
  have h81_nle : ¬ (20349 / 20000 : ℝ) ≤ (257 / 100) * ((257 / 100) - 1) / 4 := by norm_num
  have h49_lt : thresholdKL_upperENN V Λ (49 / 100) μ_s μ_o < ⊤ := by
    simp only [thresholdKL_upperENN_def, hsq, hlws49, h49_le, ↓reduceIte]
    exact ENNReal.ofReal_lt_top
  have h1_lt : thresholdKL_upperENN V Λ 1 μ_s μ_o < ⊤ := by
    simp only [thresholdKL_upperENN_def, hsq, hlws1, h1_le, ↓reduceIte]
    exact ENNReal.ofReal_lt_top
  have h81_top : thresholdKL_upperENN V Λ (81 / 100) μ_s μ_o = ⊤ := by
    simp only [thresholdKL_upperENN_def, hsq, hlws81, h81_nle, ↓reduceIte]
  exact ⟨⟨by norm_num, by norm_num, hCs49⟩, ⟨by norm_num, le_rfl, hCs1⟩,
    ⟨by norm_num, by norm_num, hCs81⟩, by norm_num, h49_lt, h1_lt, h81_top⟩

/-! ### Erratum 5: Absence of Positive Switching Curve `K_{SH}` and Regime `\mathcal{S}` -/

/-- Erratum 5 (`main.tex:676-697, 1499-1520, 1974-1979`): because `optProfitS < optProfitH` holds
strictly for all positive parameters, neither `K_{SH}(w_s) > 0` nor `w_{s,SH}(K) > 0` exists in
`(0, ∞)`, and strict Regime `\mathcal{S}` on `(0, ∞)^2` is empty in both models. -/
theorem erratum_5_no_interior_regime_S {V Λ w_s K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    (¬ ∃ K' > 0, optProfitS V Λ w_s μ_s = optProfitH V Λ K' w_s μ_s μ_o) ∧
    (¬ ∃ K' > 0, optProfitS V Λ w_s μ_s = optProfitHQuad V Λ K' w_s μ_s μ_o) ∧
    (¬ ∃ w' > 0, optProfitS V Λ w' μ_s = optProfitH V Λ K w' μ_s μ_o) ∧
    (¬ ∃ w' > 0, optProfitS V Λ w' μ_s = optProfitHQuad V Λ K w' μ_s μ_o) ∧
    (¬ ∃ w' > 0, ∃ K' > 0, optProfitO V Λ K' μ_o < optProfitS V Λ w' μ_s ∧
      optProfitH V Λ K' w' μ_s μ_o ≤ optProfitS V Λ w' μ_s) ∧
    (¬ ∃ w' > 0, ∃ K' > 0, optProfitOQuad V Λ K' μ_o < optProfitS V Λ w' μ_s ∧
      optProfitHQuad V Λ K' w' μ_s μ_o ≤ optProfitS V Λ w' μ_s) :=
  ⟨fun ⟨_, hKp, heq⟩ ↦ (optProfitS_lt_optProfitH hV hΛ hKp hw hμs hμo).ne heq,
   fun ⟨_, hKp, heq⟩ ↦ (optProfitS_lt_optProfitHQuad hV hΛ hKp hw hμs hμo).ne heq,
   fun ⟨_, hwp, heq⟩ ↦ (optProfitS_lt_optProfitH hV hΛ hK hwp hμs hμo).ne heq,
   fun ⟨_, hwp, heq⟩ ↦ (optProfitS_lt_optProfitHQuad hV hΛ hK hwp hμs hμo).ne heq,
   fun ⟨_, hwp, _, hKp, _, hle⟩ ↦ (optProfitS_lt_optProfitH hV hΛ hKp hwp hμs hμo).not_ge hle,
   fun ⟨_, hwp, _, hKp, _, hle⟩ ↦
     (optProfitS_lt_optProfitHQuad hV hΛ hKp hwp hμs hμo).not_ge hle⟩

/-! ### Erratum 6: Missing `Λ` Inside Second Radical of `20240923-1` and `20240923-3` -/

/-- Erratum 6a (`main.tex:1666, 1668`, Eq. `20240923-1`, case `K ≤ barK`): an exact interior
feasible `ol`-branch point satisfying `IsFeasibleH`, `OlOptLoEq`, `OlOptLamEq`,
`max (optProfitS) (optProfitOQuad) < profitH`, and the printed condition `PrintedInSetT1LeCond`,
yet having `optPriceO < p_o` and `¬ InSetT1Cond`. -/
theorem erratum_6a_compareTO_printed_le_barK :
    let V : ℝ := 19584; let Λ : ℝ := 1 / 16; let K : ℝ := 6156 / 41
    let w_s : ℝ := 5625; let μ_s : ℝ := 1; let μ_o : ℝ := 1 / 5184
    let lam_o : ℝ := 9 / 656; let W_o : ℝ := 1312; let W_s : ℝ := 615 / 2
    let p_s : ℝ := 38553 / 2; let p_o : ℝ := 19056; let k_s : ℝ := 32 / 615
    let w_o : ℝ := 2736; let k_o : ℝ := 3078 / 41; let lam_s : ℝ := 2 / 41
    ∃ A_s A_o : Set ℝ,
      IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
      IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
      InRegionR1 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSOl Λ w_s μ_s lam_o ∧ W_s < W_o ∧
      p_o = V - (lam_o * W_o + (Λ - lam_o) * W_s) / Λ ∧
      OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      K ≤ barK V Λ μ_o ∧ barCs Λ w_s μ_s < V ∧
      max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
        profitH w_s p_s p_o k_s w_o lam_s lam_o ∧
      PrintedInSetT1LeCond V Λ K w_s μ_s μ_o lam_o ∧
      optWaitO V Λ K μ_o ≤ W_o ∧ optPriceO V Λ K μ_o < p_o ∧
      ¬ InSetT1Cond V Λ K w_s μ_s μ_o lam_o := by
  intro V Λ K w_s μ_s μ_o lam_o W_o W_s p_s p_o k_s w_o k_o lam_s
  have hsqVL : Real.sqrt (V * Λ + 1) = 35 := by
    dsimp [V, Λ]
    rw [show (19584 : ℝ) * (1 / 16) + 1 = 35 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbarK : barK V Λ μ_o = 918540 / 4913 := by
    rw [barK_def, hsqVL]; dsimp [Λ, μ_o]; norm_num
  have hKle : K ≤ barK V Λ μ_o := by rw [hbarK]; dsimp [K]; norm_num
  have hbarCs : barCs Λ w_s μ_s = 6225 := by
    rw [barCs_def, show w_s / (Λ * μ_s) = 300 ^ 2 by dsimp [w_s, Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [w_s, μ_s]; norm_num
  have hred4 : IsHybridReduced4 Λ lam_s W_s lam_o W_o :=
    isHybridReduced4_iff.mpr ⟨by dsimp [lam_s]; norm_num, by dsimp [W_s]; norm_num,
      by dsimp [lam_o]; norm_num, by dsimp [W_o]; norm_num, by dsimp [lam_s, lam_o, Λ]; norm_num⟩
  obtain ⟨ps', po', ks', wo', ko', As, Ao, hks_eq, hko_eq, hwo_eq, hp_eq, hfQ, _, hfE⟩ :=
    exists_isFeasibleHQuad_of_reduced4 (V := V) (K := K) (w_s := w_s)
      (μ_s := μ_s) (μ_o := μ_o) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hred4
  have hWle : W_s ≤ W_o := by dsimp [W_s, W_o]; norm_num
  simp only [hWle, ↓reduceIte] at hp_eq
  have hks' : ks' = k_s := by rw [hks_eq]; dsimp [W_s, lam_s, μ_s, k_s]; norm_num
  have hko' : ko' = k_o := by rw [hko_eq]; dsimp [W_o, lam_o, μ_o, k_o]; norm_num
  have hwo' : wo' = w_o := by rw [hwo_eq, hko']; dsimp [k_o, lam_o, K, w_o]; norm_num
  have hps' : ps' = p_s := by rw [hp_eq.1]; dsimp [V, lam_s, lam_o, Λ, W_s, p_s]; norm_num
  have hpo' : po' = p_o := by rw [hp_eq.2]; dsimp [V, lam_s, W_s, lam_o, W_o, Λ, p_o]; norm_num
  have hf_ex : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o As Ao := by
    rw [← hps', ← hpo', ← hks', ← hwo', ← hko']
    exact hfE (by rw [hko']; dsimp [k_o, K]; norm_num)
  have hf_q : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o As Ao := by
    rw [← hps', ← hpo', ← hks', ← hwo', ← hko']; exact hfQ
  have hWs_eq : W_s = waitSOl Λ w_s μ_s lam_o := by
    rw [waitSOl_def, show Λ * w_s / (μ_s * (Λ + lam_o) * (Λ - lam_o)) = (615 / 2 : ℝ) ^ 2 by
      dsimp [Λ, w_s, μ_s, lam_o]; norm_num, Real.sqrt_sq (by norm_num)]
  have hlamOMax : Real.sqrt (Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2) ≥ 9 / 656 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 656)]
    exact Real.sqrt_le_sqrt (by dsimp [Λ, w_s, μ_s, V]; norm_num)
  have hsw_le : waitSwitch Λ w_s μ_s lam_o ≤ W_o := by
    rw [waitSwitch_def,
      show Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o)) = (375 / 16 : ℝ) ^ 2 by
        dsimp [Λ, w_s, lam_o, μ_s]; norm_num,
      show Λ * w_s / μ_s = (75 / 4 : ℝ) ^ 2 by dsimp [Λ, w_s, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp [lam_o, W_o]; norm_num
  have hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o :=
    inRegionR1_iff.mpr ⟨by dsimp [lam_o]; norm_num, by rw [lamOMax_def]; exact hlamOMax,
      max_le (by rw [← hWs_eq]; dsimp [W_s, W_o]; norm_num) ((min_le_left _ _).trans hsw_le)⟩
  have hsq_rad1 : Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) = 19 := by
    have hs1 : Real.sqrt (w_s * Λ / μ_s) = 75 / 4 := by
      dsimp [w_s, Λ, μ_s]; rw [show (5625 : ℝ) * (1 / 16) / 1 = (75 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs2 : Real.sqrt (Λ ^ 2 - lam_o ^ 2) = 5 / 82 := by
      dsimp [Λ, lam_o]
      rw [show (1 / 16 : ℝ) ^ 2 - (9 / 656) ^ 2 = (5 / 82) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs1, hs2]; dsimp [w_s, Λ, μ_s, lam_o]
    rw [show 1 + (5625 : ℝ) * (1 / 16) / 1 + 2 * (75 / 4) * (9 / 656) / (5 / 82) =
      19 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hLo : OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) := by
    rw [olOptLoEq_iff, hsq_rad1]; dsimp [lam_o, W_o]; norm_num
  have hLam : OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
    rw [olOptLamEq_iff]; dsimp [lam_o, W_o, Λ, K, μ_o]; norm_num
  have hpiS : optProfitS V Λ w_s μ_s = 13359 / 16 := by
    rw [optProfitS_eq_of_ge (by norm_num) (by norm_num) (by norm_num)
      (by rw [hbarCs]; dsimp [V]; norm_num), hbarCs]
    dsimp [Λ, V]; norm_num
  have hpiO : optProfitOQuad V Λ K μ_o = 1586899 / 3321 := by
    rw [optProfitOQuad_eq_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hKle,
      hsqVL]
    dsimp [K, μ_o, Λ]; norm_num
  have hpiH : profitH w_s p_s p_o k_s w_o lam_s lam_o = 35733 / 41 := by
    rw [profitH_def]; dsimp [p_s, lam_s, w_s, k_s, p_o, lam_o, w_o]; norm_num
  have hrad2_print : Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) = 60 := by
    dsimp [w_s, Λ, lam_o, μ_s]
    rw [show (5625 : ℝ) * (1 / 16 - 9 / 656) / (1 * (1 / 16 + 9 / 656)) = 60 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrad2_corr : Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) = 15 := by
    dsimp [w_s, Λ, lam_o, μ_s]
    rw [show (5625 : ℝ) * (1 / 16) * (1 / 16 - 9 / 656) / (1 * (1 / 16 + 9 / 656)) = 15 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hpr : PrintedInSetT1LeCond V Λ K w_s μ_s μ_o lam_o := by
    rw [printedInSetT1LeCond_iff]; dsimp only
    rw [hsq_rad1, hrad2_print, hsqVL, hbarK]
    refine ⟨by dsimp [lam_o]; norm_num, by dsimp [lam_o, Λ]; norm_num,
      by rw [olOptLamEq_iff]; dsimp [Λ, K, μ_o, lam_o]; norm_num,
      by norm_num, by dsimp [Λ, K, μ_o, lam_o]; norm_num⟩
  have hW_O : optWaitO V Λ K μ_o ≤ W_o := by
    rw [optWaitO_eq_barK_of_le (by norm_num) (by norm_num) (by norm_num) hKle, hbarK, hsqVL]
    dsimp [K, Λ, W_o]; norm_num
  have hp_O : optPriceO V Λ K μ_o < p_o := by
    rw [optPriceO_eq_of_le (by norm_num) (by norm_num) (by norm_num) hKle, hsqVL]
    dsimp [V, Λ, p_o]; norm_num
  have hnT1 : ¬ InSetT1Cond V Λ K w_s μ_s μ_o lam_o := by
    intro hT1; rw [inSetT1Cond_iff] at hT1; dsimp only at hT1
    simp only [hKle, hsq_rad1, hrad2_corr, hsqVL, ↓reduceIte] at hT1
    linarith [hT1.2.2.2.1]
  refine ⟨As, Ao, hf_ex, hf_q, hR1, hWs_eq, by dsimp [W_s, W_o]; norm_num,
    by dsimp [p_o, V, lam_o, W_o, Λ, W_s]; norm_num, hLo, hLam, hKle,
    by rw [hbarCs]; dsimp [V]; norm_num,
    max_lt (by linarith) (by linarith), hpr, hW_O, hp_O, hnT1⟩

/-- Erratum 6b (`main.tex:1684, 1686`, Eq. `20240923-3`, case `K > barK`): an exact interior
feasible `ol`-branch point satisfying `IsFeasibleH`, `OlOptLoEq`, `OlOptLamEq`,
`max (optProfitS) (optProfitOQuad) < profitH`, and the printed condition `PrintedInSetT1GtCond`,
yet having `optPriceO < p_o` and `¬ InSetT1Cond`. -/
theorem erratum_6b_compareTO_printed_gt_barK :
    let V : ℝ := 12312; let Λ : ℝ := 1 / 9; let K : ℝ := 308 / 5
    let w_s : ℝ := 1024; let μ_s : ℝ := 1; let μ_o : ℝ := 1 / 900
    let lam_o : ℝ := 7 / 225; let W_o : ℝ := 2250 / 7; let W_s : ℝ := 100
    let p_s : ℝ := 12212; let p_o : ℝ := 12150; let k_s : ℝ := 9 / 100
    let w_o : ℝ := 495; let k_o : ℝ := 154 / 5; let lam_s : ℝ := 2 / 25
    ∃ A_s A_o : Set ℝ,
      IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
      IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
      InRegionR1 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSOl Λ w_s μ_s lam_o ∧ W_s < W_o ∧
      p_o = V - (lam_o * W_o + (Λ - lam_o) * W_s) / Λ ∧
      OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      barK V Λ μ_o < K ∧ barCs Λ w_s μ_s < V ∧
      max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
        profitH w_s p_s p_o k_s w_o lam_s lam_o ∧
      PrintedInSetT1GtCond V Λ K w_s μ_s μ_o lam_o ∧
      optWaitO V Λ K μ_o ≤ W_o ∧ optPriceO V Λ K μ_o < p_o ∧
      ¬ InSetT1Cond V Λ K w_s μ_s μ_o lam_o := by
  intro V Λ K w_s μ_s μ_o lam_o W_o W_s p_s p_o k_s w_o k_o lam_s
  have hsqVL : Real.sqrt (V * Λ + 1) = 37 := by
    dsimp [V, Λ]
    rw [show (12312 : ℝ) * (1 / 9) + 1 = 37 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbarK : barK V Λ μ_o = 23125 / 1458 := by
    rw [barK_def, hsqVL]; dsimp [Λ, μ_o]; norm_num
  have hKgt : barK V Λ μ_o < K := by rw [hbarK]; dsimp [K]; norm_num
  have hbarCs : barCs Λ w_s μ_s = 1216 := by
    rw [barCs_def, show w_s / (Λ * μ_s) = 96 ^ 2 by dsimp [w_s, Λ, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num)]
    dsimp [w_s, μ_s]; norm_num
  have hred4 : IsHybridReduced4 Λ lam_s W_s lam_o W_o :=
    isHybridReduced4_iff.mpr ⟨by dsimp [lam_s]; norm_num, by dsimp [W_s]; norm_num,
      by dsimp [lam_o]; norm_num, by dsimp [W_o]; norm_num, by dsimp [lam_s, lam_o, Λ]; norm_num⟩
  obtain ⟨ps', po', ks', wo', ko', As, Ao, hks_eq, hko_eq, hwo_eq, hp_eq, hfQ, _, hfE⟩ :=
    exists_isFeasibleHQuad_of_reduced4 (V := V) (K := K) (w_s := w_s)
      (μ_s := μ_s) (μ_o := μ_o) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hred4
  have hWle : W_s ≤ W_o := by dsimp [W_s, W_o]; norm_num
  simp only [hWle, ↓reduceIte] at hp_eq
  have hks' : ks' = k_s := by rw [hks_eq]; dsimp [W_s, lam_s, μ_s, k_s]; norm_num
  have hko' : ko' = k_o := by rw [hko_eq]; dsimp [W_o, lam_o, μ_o, k_o]; norm_num
  have hwo' : wo' = w_o := by rw [hwo_eq, hko']; dsimp [k_o, lam_o, K, w_o]; norm_num
  have hps' : ps' = p_s := by rw [hp_eq.1]; dsimp [V, lam_s, lam_o, Λ, W_s, p_s]; norm_num
  have hpo' : po' = p_o := by rw [hp_eq.2]; dsimp [V, lam_s, W_s, lam_o, W_o, Λ, p_o]; norm_num
  have hf_ex : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o As Ao := by
    rw [← hps', ← hpo', ← hks', ← hwo', ← hko']
    exact hfE (by rw [hko']; dsimp [k_o, K]; norm_num)
  have hf_q : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o As Ao := by
    rw [← hps', ← hpo', ← hks', ← hwo', ← hko']; exact hfQ
  have hWs_eq : W_s = waitSOl Λ w_s μ_s lam_o := by
    rw [waitSOl_def, show Λ * w_s / (μ_s * (Λ + lam_o) * (Λ - lam_o)) = 100 ^ 2 by
      dsimp [Λ, w_s, μ_s, lam_o]; norm_num, Real.sqrt_sq (by norm_num)]
  have hlamOMax : Real.sqrt (Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2) ≥ 7 / 225 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 225)]
    exact Real.sqrt_le_sqrt (by dsimp [Λ, w_s, μ_s, V]; norm_num)
  have hsw_le : waitSwitch Λ w_s μ_s lam_o ≤ W_o := by
    rw [waitSwitch_def,
      show Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o)) = (128 / 9 : ℝ) ^ 2 by
        dsimp [Λ, w_s, lam_o, μ_s]; norm_num,
      show Λ * w_s / μ_s = (32 / 3 : ℝ) ^ 2 by dsimp [Λ, w_s, μ_s]; norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    dsimp [lam_o, W_o]; norm_num
  have hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o :=
    inRegionR1_iff.mpr ⟨by dsimp [lam_o]; norm_num, by rw [lamOMax_def]; exact hlamOMax,
      max_le (by rw [← hWs_eq]; dsimp [W_s, W_o]; norm_num) ((min_le_left _ _).trans hsw_le)⟩
  have hsq_rad1 : Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) = 11 := by
    have hs1 : Real.sqrt (w_s * Λ / μ_s) = 32 / 3 := by
      dsimp [w_s, Λ, μ_s]; rw [show (1024 : ℝ) * (1 / 9) / 1 = (32 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hs2 : Real.sqrt (Λ ^ 2 - lam_o ^ 2) = 8 / 75 := by
      dsimp [Λ, lam_o]
      rw [show (1 / 9 : ℝ) ^ 2 - (7 / 225) ^ 2 = (8 / 75) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hs1, hs2]; dsimp [w_s, Λ, μ_s, lam_o]
    rw [show 1 + (1024 : ℝ) * (1 / 9) / 1 + 2 * (32 / 3) * (7 / 225) / (8 / 75) =
      11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hLo : OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) := by
    rw [olOptLoEq_iff, hsq_rad1]; dsimp [lam_o, W_o]; norm_num
  have hLam : OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
    rw [olOptLamEq_iff]; dsimp [lam_o, W_o, Λ, K, μ_o]; norm_num
  have hbL_gt : 18 < barLo Λ K μ_o :=
    (barLo_lt_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp
      (by dsimp [Λ, K, μ_o]; norm_num)
  have hbL_lt : barLo Λ K μ_o < 34 := by
    by_contra hle
    have h1 := (barLo_le_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) ≤ 34)).mpr (not_lt.mp hle)
    dsimp [Λ, K, μ_o] at h1; norm_num at h1
  have hpiS : optProfitS V Λ w_s μ_s = 11096 / 9 := by
    rw [optProfitS_eq_of_ge (by norm_num) (by norm_num) (by norm_num)
      (by rw [hbarCs]; dsimp [V]; norm_num), hbarCs]
    dsimp [Λ, V]; norm_num
  have hpiO : optProfitOQuad V Λ K μ_o < 1179 := by
    rw [optProfitOQuad_eq_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num) hKgt.le,
      barCo_def, show Λ * (V - barLo Λ K μ_o * (3 + barLo Λ K μ_o) / (2 * Λ)) =
        V * Λ - barLo Λ K μ_o * (3 + barLo Λ K μ_o) / 2 by dsimp [Λ]; field_simp]
    dsimp [V, Λ]; nlinarith [hbL_gt]
  have hpiH : profitH w_s p_s p_o k_s w_o lam_s lam_o = 6237 / 5 := by
    rw [profitH_def]; dsimp [p_s, lam_s, w_s, k_s, p_o, lam_o, w_o]; norm_num
  have hrad2_print : Real.sqrt (w_s * (Λ - lam_o) / (μ_s * (Λ + lam_o))) = 24 := by
    dsimp [w_s, Λ, lam_o, μ_s]
    rw [show (1024 : ℝ) * (1 / 9 - 7 / 225) / (1 * (1 / 9 + 7 / 225)) = 24 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hrad2_corr : Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) = 8 := by
    dsimp [w_s, Λ, lam_o, μ_s]
    rw [show (1024 : ℝ) * (1 / 9) * (1 / 9 - 7 / 225) / (1 * (1 / 9 + 7 / 225)) = 8 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hWaitO : optWaitO V Λ K μ_o ≤ W_o := by
    rw [optWaitO_eq_of_ge hKgt.le, show barLo Λ K μ_o / Λ = 9 * barLo Λ K μ_o by
      dsimp [Λ]; ring]
    dsimp [W_o]; linarith [hbL_lt]
  have hineq2 : 2 * Λ / (K * μ_o ^ 2) -
      lam_o ^ 2 * (barLo Λ K μ_o / Λ) ^ 3 / (lam_o * (barLo Λ K μ_o / Λ) + 1) ≥ 0 := by
    have hLnn : 0 ≤ barLo Λ K μ_o := (barLo_pos (by norm_num) (by norm_num) (by norm_num)).le
    have hLt_le : lam_o * (barLo Λ K μ_o / Λ) ≤ lam_o * W_o :=
      mul_le_mul_of_nonneg_left (by rw [← optWaitO_eq_of_ge hKgt.le]; exact hWaitO) (by norm_num)
    have hmono := barLo_ratio_strictMono.monotoneOn (mul_nonneg (by norm_num) (div_nonneg hLnn
      (by norm_num))) (by dsimp [lam_o, W_o]; norm_num) hLt_le
    rw [olOptLamEq_iff.mp hLam] at hmono
    have hnum_eq : (lam_o * (barLo Λ K μ_o / Λ)) ^ 3 / (1 + lam_o * (barLo Λ K μ_o / Λ)) =
        lam_o * (lam_o ^ 2 * (barLo Λ K μ_o / Λ) ^ 3 / (lam_o * (barLo Λ K μ_o / Λ) + 1)) := by
      ring
    have hrhs_eq : 2 * Λ * lam_o / (K * μ_o ^ 2) = lam_o * (2 * Λ / (K * μ_o ^ 2)) := by ring
    rw [hnum_eq, hrhs_eq] at hmono
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hmono (by dsimp [lam_o]; norm_num))
  have hpr : PrintedInSetT1GtCond V Λ K w_s μ_s μ_o lam_o := by
    rw [printedInSetT1GtCond_iff]; dsimp only
    rw [hsq_rad1, hrad2_print]
    refine ⟨by dsimp [lam_o]; norm_num, by dsimp [lam_o, Λ]; norm_num,
      by rw [olOptLamEq_iff]; dsimp [Λ, K, μ_o, lam_o]; norm_num, by linarith [hbL_lt], hineq2⟩
  have hp_O : optPriceO V Λ K μ_o < p_o := by
    rw [optPriceO_eq_of_ge hKgt.le, show barLo Λ K μ_o / Λ = 9 * barLo Λ K μ_o by
      dsimp [Λ]; ring]
    dsimp [V, p_o]; linarith [hbL_gt]
  have hnT1 : ¬ InSetT1Cond V Λ K w_s μ_s μ_o lam_o := by
    intro hT1; rw [inSetT1Cond_iff] at hT1; dsimp only at hT1
    simp only [not_le.mpr hKgt, hsq_rad1, hrad2_corr, ↓reduceIte] at hT1
    linarith [hT1.2.2.2.1, hbL_gt]
  refine ⟨As, Ao, hf_ex, hf_q, hR1, hWs_eq, by dsimp [W_s, W_o]; norm_num,
    by dsimp [p_o, V, lam_o, W_o, Λ, W_s]; norm_num, hLo, hLam, hKgt,
    by rw [hbarCs]; dsimp [V]; norm_num,
    max_lt (by linarith) (by linarith), hpr, hWaitO, hp_O, hnT1⟩

end Papers.arxiv_2411_06793
