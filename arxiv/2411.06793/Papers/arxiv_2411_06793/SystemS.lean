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

public import Papers.arxiv_2411_06793.Model
public import Papers.arxiv_2411_06793.Thresholds
public import Papers.arxiv_2411_06793.Welfare

/-!
# System S: Optimal Policy, Newsvendor Staffing, and Welfare

Formalizes the single-service employee deployment problem (System S) of Lu, Weng, and Xiao
(*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*,
`arXiv:2411.06793`) under standard Lean axioms: closed-form optimal decisions, global optimality
and uniqueness above `barCs`, wage monotonicity and zero-wage limit, the newsvendor staffing
identity, and exact optimal consumer surplus, labor welfare, and social welfare evaluations.

## Main declarations

- `optLamS`, `optWaitS`, `optPriceS`, `optStaffS`, `optProfitSFormula`: closed-form optimal
  System S arrival rate, lead time, price, staffing level, and profit.
- `isFeasibleS_opt`, `profitS_opt`, `profitS_le_optProfitSFormula`, `optProfitS_eq`,
  `optProfitS_eq_of_ge`, `optProfitS_eq_of_lt`, `unique_optS_of_gt`: Proposition `S-only` and
  Table 1 (System S row).
- `optProfitS_antitone_w_s`, `optProfitS_strictAnti_w_s`, `optProfitS_tendsto_nhdsGT_zero`:
  wage monotonicity and zero-wage limit of System S optimal profit.
- `optStaffS_eq_newsvendor`: Corollary `cor-staff` (System S newsvendor staffing formula).
- `optCSS`, `optLWS`, `optSWS` and closed-form evaluations/bounds above `barCs`.

## Source correspondence

- Section 3.1 (`S-only`, `main.tex:461-480`), Table 1 S-row (`ec-table-opt-solutions`,
  `main.tex:569-574`), Corollary `cor-staff` (System S, `main.tex:539-545`), and optimal System S
  welfare evaluations (`main.tex:1426-1465`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

/-! ### Optimal Decisions and Formula Definitions -/

/-- Optimal effective arrival rate under System S. -/
@[expose] def optLamS (V Λ w_s μ_s : ℝ) : ℝ :=
  if barCs Λ w_s μ_s ≤ V then Λ else 0

/-- Unfolding lemma for `optLamS`. -/
theorem optLamS_def (V Λ w_s μ_s : ℝ) :
    optLamS V Λ w_s μ_s = if barCs Λ w_s μ_s ≤ V then Λ else 0 := rfl

/-- Optimal expected lead time under System S. -/
@[expose] def optWaitS (V Λ w_s μ_s : ℝ) : ℝ :=
  if barCs Λ w_s μ_s ≤ V then Real.sqrt (w_s / (Λ * μ_s)) else 0

/-- Unfolding lemma for `optWaitS`. -/
theorem optWaitS_def (V Λ w_s μ_s : ℝ) :
    optWaitS V Λ w_s μ_s =
      if barCs Λ w_s μ_s ≤ V then Real.sqrt (w_s / (Λ * μ_s)) else 0 := rfl

/-- Optimal service price under System S. -/
@[expose] def optPriceS (V Λ w_s μ_s : ℝ) : ℝ :=
  if barCs Λ w_s μ_s ≤ V then V - Real.sqrt (w_s / (Λ * μ_s)) else V

/-- Unfolding lemma for `optPriceS`. -/
theorem optPriceS_def (V Λ w_s μ_s : ℝ) :
    optPriceS V Λ w_s μ_s =
      if barCs Λ w_s μ_s ≤ V then V - Real.sqrt (w_s / (Λ * μ_s)) else V := rfl

/-- Optimal employee staffing level under System S. -/
@[expose] def optStaffS (V Λ w_s μ_s : ℝ) : ℝ :=
  if barCs Λ w_s μ_s ≤ V then Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)) else 0

/-- Unfolding lemma for `optStaffS`. -/
theorem optStaffS_def (V Λ w_s μ_s : ℝ) :
    optStaffS V Λ w_s μ_s =
      if barCs Λ w_s μ_s ≤ V then Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)) else 0 := rfl

/-- Closed-form optimal profit value for System S. -/
@[expose] def optProfitSFormula (V Λ w_s μ_s : ℝ) : ℝ :=
  if barCs Λ w_s μ_s ≤ V then Λ * (V - barCs Λ w_s μ_s) else 0

/-- Unfolding lemma for `optProfitSFormula`. -/
theorem optProfitSFormula_def (V Λ w_s μ_s : ℝ) :
    optProfitSFormula V Λ w_s μ_s =
      if barCs Λ w_s μ_s ≤ V then Λ * (V - barCs Λ w_s μ_s) else 0 := rfl

/-! ### Optimality, Uniqueness, and Comparative Statics -/

private lemma sq_wait_bound_S {Λ w_s μ_s W : ℝ} (lam : ℝ) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ : 0 < μ_s) (hW : 0 < W) :
    2 * lam * Real.sqrt (w_s / (Λ * μ_s)) ≤ lam ^ 2 * W / Λ + w_s / (μ_s * W) := by
  have hsq1 : Real.sqrt (W / Λ) ^ 2 = W / Λ := Real.sq_sqrt (div_nonneg hW.le hΛ.le)
  have hsq2 : Real.sqrt (w_s / (μ_s * W)) ^ 2 = w_s / (μ_s * W) :=
    Real.sq_sqrt (div_nonneg hw.le (mul_pos hμ hW).le)
  have hmul : Real.sqrt (W / Λ) * Real.sqrt (w_s / (μ_s * W)) =
      Real.sqrt (w_s / (Λ * μ_s)) := by
    rw [← Real.sqrt_mul (div_nonneg hW.le hΛ.le)]
    congr 1; field_simp
  have hnn : 0 ≤ lam ^ 2 * (W / Λ) - 2 * lam * Real.sqrt (w_s / (Λ * μ_s)) +
      w_s / (μ_s * W) := by
    calc 0 ≤ (lam * Real.sqrt (W / Λ) - Real.sqrt (w_s / (μ_s * W))) ^ 2 := sq_nonneg _
      _ = lam ^ 2 * Real.sqrt (W / Λ) ^ 2 -
            2 * lam * (Real.sqrt (W / Λ) * Real.sqrt (w_s / (μ_s * W))) +
            Real.sqrt (w_s / (μ_s * W)) ^ 2 := by ring
      _ = lam ^ 2 * (W / Λ) - 2 * lam * Real.sqrt (w_s / (Λ * μ_s)) +
            w_s / (μ_s * W) := by rw [hsq1, hmul, hsq2]
  rw [mul_div_assoc]; linarith

/-- The closed-form System S policy is feasible. -/
theorem isFeasibleS_opt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) :
    IsFeasibleS V Λ μ_s (optPriceS V Λ w_s μ_s) (optStaffS V Λ w_s μ_s)
      (optLamS V Λ w_s μ_s) (optWaitS V Λ w_s μ_s) := by
  rw [isFeasibleS_iff, optPriceS_def, optStaffS_def, optLamS_def, optWaitS_def]
  by_cases hV : barCs Λ w_s μ_s ≤ V
  · simp only [hV, ↓reduceIte]
    left
    have hWs : 0 < Real.sqrt (w_s / (Λ * μ_s)) :=
      Real.sqrt_pos.mpr (div_pos hw (mul_pos hΛ hμ))
    have hks : 0 < Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)) := by positivity
    have hdiff : (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) * μ_s - Λ =
        Real.sqrt (Λ * μ_s / w_s) := by
      have hsub : Real.sqrt (Λ / (μ_s * w_s)) * μ_s = Real.sqrt (Λ * μ_s / w_s) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Λ / (μ_s * w_s)) * μ_s),
          mul_pow, Real.sq_sqrt (by positivity)]
        congr 1; field_simp
      rw [add_mul, div_mul_cancel₀ _ hμ.ne', add_sub_cancel_left, hsub]
    have hlt : Λ < (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) * μ_s := by
      rw [← sub_pos, hdiff]; exact Real.sqrt_pos.mpr (div_pos (mul_pos hΛ hμ) hw)
    have hlead : Real.sqrt (w_s / (Λ * μ_s)) =
        leadTime (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) μ_s Λ := by
      rw [leadTime_def, hdiff, ← Real.sqrt_inv, inv_div]
    have harr : Λ = arrivalRateS V Λ (V - Real.sqrt (w_s / (Λ * μ_s)))
        (Real.sqrt (w_s / (Λ * μ_s))) := by
      rw [arrivalRateS_eq_of_pos hWs]
      have hdiv : (V - (V - Real.sqrt (w_s / (Λ * μ_s)))) /
          Real.sqrt (w_s / (Λ * μ_s)) = 1 := by
        field_simp; ring
      rw [hdiv]; norm_num
    exact ⟨hks, hlt, hlead, harr⟩
  · simp only [hV, ↓reduceIte]
    right; simp

private lemma mul_sqrt_div_eq {Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) :
    Λ * Real.sqrt (w_s / (Λ * μ_s)) = Real.sqrt (w_s * Λ / μ_s) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Λ * Real.sqrt (w_s / (Λ * μ_s))),
    mul_pow, Real.sq_sqrt (by positivity)]
  congr 1; field_simp

/-- Profit achieved by the closed-form System S policy equals `optProfitSFormula`. -/
theorem profitS_opt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) :
    profitS w_s (optPriceS V Λ w_s μ_s) (optStaffS V Λ w_s μ_s) (optLamS V Λ w_s μ_s) =
      optProfitSFormula V Λ w_s μ_s := by
  rw [profitS_def, optPriceS_def, optStaffS_def, optLamS_def, optProfitSFormula_def]
  by_cases hV : barCs Λ w_s μ_s ≤ V
  · simp only [hV, ↓reduceIte]
    rw [barCs_def]
    have h1 : Λ * Real.sqrt (w_s / (Λ * μ_s)) = Real.sqrt (w_s * Λ / μ_s) :=
      mul_sqrt_div_eq hΛ hw hμ
    have h2 : w_s * Real.sqrt (Λ / (μ_s * w_s)) = Real.sqrt (w_s * Λ / μ_s) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ w_s * Real.sqrt (Λ / (μ_s * w_s))),
        mul_pow, Real.sq_sqrt (by positivity)]
      congr 1; field_simp
    calc (V - Real.sqrt (w_s / (Λ * μ_s))) * Λ -
            w_s * (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)))
        = V * Λ - Λ * Real.sqrt (w_s / (Λ * μ_s)) - w_s * (Λ / μ_s) -
            w_s * Real.sqrt (Λ / (μ_s * w_s)) := by ring
      _ = V * Λ - Real.sqrt (w_s * Λ / μ_s) - w_s * (Λ / μ_s) -
            Real.sqrt (w_s * Λ / μ_s) := by rw [h1, h2]
      _ = Λ * (V - w_s / μ_s) - 2 * Real.sqrt (w_s * Λ / μ_s) := by ring
      _ = Λ * (V - w_s / μ_s) - 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) := by rw [h1]
      _ = Λ * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) := by ring
  · simp only [hV, ↓reduceIte]; ring

private lemma profitS_active_bound {V Λ w_s μ_s p_s k_s lam_s W_s : ℝ}
    (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hlamk : lam_s < k_s * μ_s) (hW : W_s = leadTime k_s μ_s lam_s)
    (hlam : lam_s = arrivalRateS V Λ p_s W_s) :
    profitS w_s p_s k_s lam_s ≤
      if lam_s = 0 then -w_s * k_s else lam_s * (V - barCs Λ w_s μ_s) := by
  rw [profitS_def]
  have hWpos : 0 < W_s := hW ▸ leadTime_pos hlamk
  have hlam_nn : 0 ≤ lam_s := hlam ▸ arrivalRateS_nonneg hΛ.le
  rcases eq_or_lt_of_le hlam_nn with h0 | hlam_pos
  · rw [← h0]; simp
  · simp only [hlam_pos.ne', ↓reduceIte]
    rw [arrivalRateS_eq_of_pos hWpos] at hlam
    have hmin_pos : 0 < min ((V - p_s) / W_s) 1 := by
      by_contra hcon
      rw [max_eq_left (not_lt.mp hcon), mul_zero] at hlam; linarith
    have hdiv_ge : lam_s / Λ ≤ (V - p_s) / W_s := by
      have h1 : lam_s / Λ = min ((V - p_s) / W_s) 1 := by
        rw [hlam, max_eq_right hmin_pos.le]; field_simp
      rw [h1]; exact min_le_left _ _
    have hp_le : p_s ≤ V - lam_s * W_s / Λ := by
      have h2 := (le_div_iff₀ hWpos).mp hdiv_ge
      nlinarith [show lam_s / Λ * W_s = lam_s * W_s / Λ from by ring]
    have heq : 1 / W_s = k_s * μ_s - lam_s := by rw [one_div, hW, leadTime_def, inv_inv]
    have hk_eq : k_s = (1 / W_s + lam_s) / μ_s := by rw [eq_div_iff hμ.ne']; linarith
    have hwait := sq_wait_bound_S lam_s hΛ hw hμ hWpos
    have hmul : p_s * lam_s ≤ V * lam_s - lam_s ^ 2 * W_s / Λ := by
      calc p_s * lam_s ≤ (V - lam_s * W_s / Λ) * lam_s :=
            mul_le_mul_of_nonneg_right hp_le hlam_pos.le
        _ = V * lam_s - lam_s ^ 2 * W_s / Λ := by ring
    have hsub_eq : w_s * ((1 / W_s + lam_s) / μ_s) =
        w_s / (μ_s * W_s) + lam_s * (w_s / μ_s) := by field_simp
    have hrhs_eq : lam_s * (V - barCs Λ w_s μ_s) =
        V * lam_s - lam_s * (w_s / μ_s) - 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) := by
      rw [barCs_def]; ring
    rw [hk_eq, hsub_eq, hrhs_eq]; linarith

/-- Upper bound for any System S feasible profit. -/
theorem profitS_le_optProfitSFormula {V Λ w_s μ_s p_s k_s lam_s W_s : ℝ}
    (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hfeas : IsFeasibleS V Λ μ_s p_s k_s lam_s W_s) :
    profitS w_s p_s k_s lam_s ≤ optProfitSFormula V Λ w_s μ_s := by
  rw [optProfitSFormula_def]
  rcases isFeasibleS_iff.mp hfeas with ⟨hk, hlamk, hW, hlam⟩ | ⟨hk0, hlam0, _, _⟩
  · have hbound := profitS_active_bound hΛ hw hμ hlamk hW hlam
    have hlam_nn : 0 ≤ lam_s := hlam ▸ arrivalRateS_nonneg hΛ.le
    have hlam_le : lam_s ≤ Λ := hlam ▸ arrivalRateS_le hΛ.le
    by_cases hV : barCs Λ w_s μ_s ≤ V
    · simp only [hV, ↓reduceIte]
      by_cases h0 : lam_s = 0
      · simp only [h0, ↓reduceIte] at hbound
        rw [h0]
        have hwk : 0 ≤ w_s * k_s := mul_nonneg hw.le hk.le
        have hrhs : 0 ≤ Λ * (V - barCs Λ w_s μ_s) := mul_nonneg hΛ.le (sub_nonneg.mpr hV)
        linarith
      · simp only [h0, ↓reduceIte] at hbound
        exact hbound.trans (mul_le_mul_of_nonneg_right hlam_le (sub_nonneg.mpr hV))
    · simp only [hV, ↓reduceIte]
      by_cases h0 : lam_s = 0
      · simp only [h0, ↓reduceIte] at hbound
        rw [h0]
        linarith [mul_nonneg hw.le hk.le]
      · simp only [h0, ↓reduceIte] at hbound
        have hlam_pos : 0 < lam_s := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        exact hbound.trans
          (mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr (not_le.mp hV).le))
  · rw [profitS_def, hk0, hlam0, mul_zero, mul_zero, sub_zero]
    split_ifs with hV
    · exact mul_nonneg hΛ.le (sub_nonneg.mpr hV)
    · exact le_rfl

/-- Proposition `S-only`: closed-form optimal profit under System S. -/
theorem optProfitS_eq {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) :
    optProfitS V Λ w_s μ_s = optProfitSFormula V Λ w_s μ_s := by
  rw [optProfitS_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (feasibleProfitsS_nonempty V Λ w_s μ_s) ?_
    rintro π hmem
    obtain ⟨p_s, k_s, lam_s, W_s, hfeas, rfl⟩ := mem_feasibleProfitsS_iff.mp hmem
    exact profitS_le_optProfitSFormula hΛ hw hμ hfeas
  · have hmem : optProfitSFormula V Λ w_s μ_s ∈ feasibleProfitsS V Λ w_s μ_s :=
      ⟨optPriceS V Λ w_s μ_s, optStaffS V Λ w_s μ_s, optLamS V Λ w_s μ_s, optWaitS V Λ w_s μ_s,
        isFeasibleS_opt hΛ hw hμ, (profitS_opt hΛ hw hμ).symm⟩
    rcases le_or_gt 0 V with hVnn | hVneg
    · exact le_csSup (feasibleProfitsS_bddAbove hVnn hΛ.le hw.le) hmem
    · have hbdd : BddAbove (feasibleProfitsS V Λ w_s μ_s) := by
        refine ⟨0, ?_⟩
        rintro π hm
        obtain ⟨p_s, k_s, lam_s, W_s, hfeas, rfl⟩ := mem_feasibleProfitsS_iff.mp hm
        have hb := profitS_le_optProfitSFormula hΛ hw hμ hfeas
        have hlt : ¬ barCs Λ w_s μ_s ≤ V := not_le.mpr (hVneg.trans (barCs_pos hΛ hw hμ))
        simp only [optProfitSFormula_def, hlt, ↓reduceIte] at hb
        exact hb
      exact le_csSup hbdd hmem

/-- Proposition `S-only` (active branch): when `V ≥ barCs Λ w_s μ_s`,
`optProfitS = Λ * (V - barCs Λ w_s μ_s)`. -/
theorem optProfitS_eq_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    optProfitS V Λ w_s μ_s = Λ * (V - barCs Λ w_s μ_s) := by
  simp only [optProfitS_eq hΛ hw hμ, optProfitSFormula_def, hV, ↓reduceIte]

/-- Proposition `S-only` (shutdown branch): when `V < barCs Λ w_s μ_s`, `optProfitS = 0`. -/
theorem optProfitS_eq_of_lt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : V < barCs Λ w_s μ_s) :
    optProfitS V Λ w_s μ_s = 0 := by
  simp only [optProfitS_eq hΛ hw hμ, optProfitSFormula_def, not_le.mpr hV, ↓reduceIte]

/-- When `V > barCs Λ w_s μ_s`, any System S feasible solution achieving `optProfitS` equals
the closed-form optimal tuple `(optPriceS, optStaffS, optLamS, optWaitS)`. -/
theorem unique_optS_of_gt {V Λ w_s μ_s p_s k_s lam_s W_s : ℝ}
    (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s) (hV : barCs Λ w_s μ_s < V)
    (hfeas : IsFeasibleS V Λ μ_s p_s k_s lam_s W_s)
    (hopt : profitS w_s p_s k_s lam_s = optProfitS V Λ w_s μ_s) :
    lam_s = optLamS V Λ w_s μ_s ∧ W_s = optWaitS V Λ w_s μ_s ∧
      p_s = optPriceS V Λ w_s μ_s ∧ k_s = optStaffS V Λ w_s μ_s := by
  rw [optProfitS_eq_of_ge hΛ hw hμ hV.le] at hopt
  have hpos : 0 < Λ * (V - barCs Λ w_s μ_s) := mul_pos hΛ (sub_pos.mpr hV)
  rcases isFeasibleS_iff.mp hfeas with ⟨hk, hlamk, hW, hlam⟩ | ⟨hk0, hlam0, _, _⟩
  · have hlam_nn : 0 ≤ lam_s := hlam ▸ arrivalRateS_nonneg hΛ.le
    rcases eq_or_lt_of_le hlam_nn with h0 | hlam_pos
    · rw [profitS_def, ← h0, mul_zero, zero_sub] at hopt
      linarith [mul_nonneg hw.le hk.le]
    · have hWpos : 0 < W_s := hW ▸ leadTime_pos hlamk
      have hlam_le : lam_s ≤ Λ := hlam ▸ arrivalRateS_le hΛ.le
      have hlam_eq_arr := hlam
      rw [arrivalRateS_eq_of_pos hWpos] at hlam
      have hmin_pos : 0 < min ((V - p_s) / W_s) 1 := by
        by_contra hcon; rw [max_eq_left (not_lt.mp hcon), mul_zero] at hlam; linarith
      have hdiv_ge : lam_s / Λ ≤ (V - p_s) / W_s := by
        have h1 : lam_s / Λ = min ((V - p_s) / W_s) 1 := by
          rw [hlam, max_eq_right hmin_pos.le]; field_simp
        rw [h1]; exact min_le_left _ _
      have hp_le : p_s ≤ V - lam_s * W_s / Λ := by
        have h2 := (le_div_iff₀ hWpos).mp hdiv_ge
        nlinarith [show lam_s / Λ * W_s = lam_s * W_s / Λ from by ring]
      have heq : 1 / W_s = k_s * μ_s - lam_s := by rw [one_div, hW, leadTime_def, inv_inv]
      have hk_eq : k_s = (1 / W_s + lam_s) / μ_s := by rw [eq_div_iff hμ.ne']; linarith
      have hlam_eq : lam_s = Λ := by
        by_contra hne
        have hlt : lam_s < Λ := lt_of_le_of_ne hlam_le hne
        have h1 : profitS w_s p_s k_s lam_s ≤ lam_s * (V - barCs Λ w_s μ_s) := by
          have hb := profitS_active_bound hΛ hw hμ hlamk hW hlam_eq_arr
          simp only [hlam_pos.ne', ↓reduceIte] at hb; exact hb
        have h2 : lam_s * (V - barCs Λ w_s μ_s) < Λ * (V - barCs Λ w_s μ_s) :=
          mul_lt_mul_of_pos_right hlt (sub_pos.mpr hV)
        linarith
      have hp_eq : p_s = V - lam_s * W_s / Λ := by
        by_contra hne
        have hp_lt : p_s < V - lam_s * W_s / Λ := lt_of_le_of_ne hp_le hne
        have hmul : p_s * lam_s < V * lam_s - lam_s ^ 2 * W_s / Λ := by
          calc p_s * lam_s < (V - lam_s * W_s / Λ) * lam_s :=
                mul_lt_mul_of_pos_right hp_lt hlam_pos
            _ = V * lam_s - lam_s ^ 2 * W_s / Λ := by ring
        have hwait := sq_wait_bound_S lam_s hΛ hw hμ hWpos
        have hsub_eq : w_s * ((1 / W_s + lam_s) / μ_s) =
            w_s / (μ_s * W_s) + lam_s * (w_s / μ_s) := by field_simp
        have hrhs_eq : lam_s * (V - barCs Λ w_s μ_s) =
            V * lam_s - lam_s * (w_s / μ_s) - 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) := by
          rw [barCs_def]; ring
        have h1 : profitS w_s p_s k_s lam_s < lam_s * (V - barCs Λ w_s μ_s) := by
          rw [profitS_def, hk_eq, hsub_eq, hrhs_eq]; linarith
        rw [hlam_eq] at h1 hopt; linarith
      have hwait_eq : 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) =
          lam_s ^ 2 * (W_s / Λ) + w_s / (μ_s * W_s) := by
        have hopt' := hopt
        rw [profitS_def, hk_eq, hp_eq, hlam_eq] at hopt'
        have hsub_eq : w_s * ((1 / W_s + Λ) / μ_s) =
            w_s / (μ_s * W_s) + Λ * (w_s / μ_s) := by field_simp
        have hrhs_eq : Λ * (V - barCs Λ w_s μ_s) =
            V * Λ - Λ * (w_s / μ_s) - 2 * Λ * Real.sqrt (w_s / (Λ * μ_s)) := by
          rw [barCs_def]; ring
        have hlhs_eq : (V - Λ * W_s / Λ) * Λ = V * Λ - Λ ^ 2 * (W_s / Λ) := by field_simp
        rw [hsub_eq, hlhs_eq, hrhs_eq] at hopt'
        rw [hlam_eq]; linarith
      have hdiff_sq : (lam_s * Real.sqrt (W_s / Λ) - Real.sqrt (w_s / (μ_s * W_s))) ^ 2 = 0 := by
        have hsq1 : Real.sqrt (W_s / Λ) ^ 2 = W_s / Λ := Real.sq_sqrt (div_nonneg hWpos.le hΛ.le)
        have hsq2 : Real.sqrt (w_s / (μ_s * W_s)) ^ 2 = w_s / (μ_s * W_s) :=
          Real.sq_sqrt (div_nonneg hw.le (mul_pos hμ hWpos).le)
        have hmul : Real.sqrt (W_s / Λ) * Real.sqrt (w_s / (μ_s * W_s)) =
            Real.sqrt (w_s / (Λ * μ_s)) := by
          rw [← Real.sqrt_mul (div_nonneg hWpos.le hΛ.le)]
          congr 1; field_simp
        calc (lam_s * Real.sqrt (W_s / Λ) - Real.sqrt (w_s / (μ_s * W_s))) ^ 2
            = lam_s ^ 2 * Real.sqrt (W_s / Λ) ^ 2 -
                2 * lam_s * (Real.sqrt (W_s / Λ) * Real.sqrt (w_s / (μ_s * W_s))) +
                Real.sqrt (w_s / (μ_s * W_s)) ^ 2 := by ring
          _ = lam_s ^ 2 * (W_s / Λ) - 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) +
                w_s / (μ_s * W_s) := by rw [hsq1, hmul, hsq2]
          _ = 0 := by linarith
      have heq_sqrt : lam_s * Real.sqrt (W_s / Λ) = Real.sqrt (w_s / (μ_s * W_s)) :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
      have hsq_eq : lam_s ^ 2 * (W_s / Λ) = w_s / (μ_s * W_s) := by
        calc lam_s ^ 2 * (W_s / Λ)
            = (lam_s * Real.sqrt (W_s / Λ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg hWpos.le hΛ.le)]
          _ = (Real.sqrt (w_s / (μ_s * W_s))) ^ 2 := by rw [heq_sqrt]
          _ = w_s / (μ_s * W_s) := Real.sq_sqrt (div_nonneg hw.le (mul_pos hμ hWpos).le)
      rw [hlam_eq] at hsq_eq
      have hW_sq : W_s ^ 2 = w_s / (Λ * μ_s) := by
        have h3 : W_s ^ 2 * (Λ * μ_s) = w_s := by
          field_simp at hsq_eq; linear_combination hsq_eq
        rw [eq_div_iff (mul_pos hΛ hμ).ne']; exact h3
      have hW_eq : W_s = Real.sqrt (w_s / (Λ * μ_s)) := by
        rw [← Real.sqrt_sq hWpos.le, hW_sq]
      have hk_final : k_s = Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)) := by
        rw [hk_eq, hlam_eq, hW_eq]
        have hinv : 1 / Real.sqrt (w_s / (Λ * μ_s)) = Real.sqrt (Λ * μ_s / w_s) := by
          rw [one_div, ← Real.sqrt_inv, inv_div]
        have hsub : Real.sqrt (Λ * μ_s / w_s) / μ_s = Real.sqrt (Λ / (μ_s * w_s)) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Λ * μ_s / w_s) / μ_s),
            div_pow, Real.sq_sqrt (by positivity)]
          congr 1; field_simp
        rw [hinv, add_div, hsub, add_comm]
      have hp_final : p_s = V - Real.sqrt (w_s / (Λ * μ_s)) := by
        rw [hp_eq, hlam_eq, hW_eq]; congr 1; field_simp
      simp only [optLamS_def, optWaitS_def, optPriceS_def, optStaffS_def, hV.le, ↓reduceIte]
      exact ⟨hlam_eq, hW_eq, hp_final, hk_final⟩
  · rw [profitS_def, hk0, hlam0, mul_zero, mul_zero, sub_zero] at hopt
    linarith

/-- System S optimal profit is antitone (monotone decreasing) in the employee wage `w_s > 0`. -/
theorem optProfitS_antitone_w_s {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    optProfitS V Λ w₂ μ_s ≤ optProfitS V Λ w₁ μ_s := by
  rcases eq_or_lt_of_le hw with rfl | hlt
  · exact le_rfl
  · have hw₂ : 0 < w₂ := hw₁.trans hlt
    have hbar : barCs Λ w₁ μ_s < barCs Λ w₂ μ_s := barCs_strictMono_w_s hΛ hμ hw₁.le hlt
    rw [optProfitS_eq hΛ hw₁ hμ, optProfitS_eq hΛ hw₂ hμ,
      optProfitSFormula_def, optProfitSFormula_def]
    split_ifs with h2 h1 h1
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_left hbar.le V) hΛ.le
    · linarith
    · exact mul_nonneg hΛ.le (sub_nonneg.mpr h1)
    · exact le_rfl

/-- System S optimal profit is strictly decreasing in `w_s > 0` whenever the larger wage
remains active (`barCs Λ w₂ μ_s ≤ V`). -/
theorem optProfitS_strictAnti_w_s {V Λ μ_s w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hμ : 0 < μ_s)
    (hw₁ : 0 < w₁) (hw : w₁ < w₂) (hV : barCs Λ w₂ μ_s ≤ V) :
    optProfitS V Λ w₂ μ_s < optProfitS V Λ w₁ μ_s := by
  have hw₂ : 0 < w₂ := hw₁.trans hw
  have hbar : barCs Λ w₁ μ_s < barCs Λ w₂ μ_s := barCs_strictMono_w_s hΛ hμ hw₁.le hw
  rw [optProfitS_eq_of_ge hΛ hw₂ hμ hV, optProfitS_eq_of_ge hΛ hw₁ hμ (hbar.le.trans hV)]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left hbar V) hΛ

/-- As the employee wage `w_s → 0⁺`, System S optimal profit converges to `V * Λ`. -/
theorem optProfitS_tendsto_nhdsGT_zero {V Λ μ_s : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_s) :
    Tendsto (fun w_s ↦ optProfitS V Λ w_s μ_s) (nhdsWithin 0 (Ioi 0)) (nhds (V * Λ)) := by
  have hbar_tend : Tendsto (fun w_s ↦ barCs Λ w_s μ_s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 : (0 : ℝ) = 0 / μ_s + 2 * Real.sqrt (0 / (Λ * μ_s)) := by simp
    have ht : Tendsto (fun w_s ↦ w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))
        (nhds 0) (nhds (0 / μ_s + 2 * Real.sqrt (0 / (Λ * μ_s)))) :=
      (tendsto_id.div_const μ_s).add
        (tendsto_const_nhds.mul ((tendsto_id.div_const (Λ * μ_s)).sqrt))
    simpa only [barCs_def, ← h0] using tendsto_nhdsWithin_of_tendsto_nhds ht
  have hlim : Tendsto (fun w_s ↦ Λ * (V - barCs Λ w_s μ_s))
      (nhdsWithin 0 (Ioi 0)) (nhds (V * Λ)) := by
    rw [show V * Λ = Λ * (V - 0) from by ring]
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub hbar_tend)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hbar_tend.eventually (Iic_mem_nhds hV)] with w_s hw hbar
  exact (optProfitS_eq_of_ge hΛ (mem_Ioi.mp hw) hμ hbar).symm

/-! ### Corollary `cor-staff`: Newsvendor Staffing Formula -/

/-- Corollary `cor-staff` (System S): when `V ≥ barCs Λ w_s μ_s`,
`k_s^S = λ_s^S / μ_s + sqrt(λ_s^S / (μ_s * w_s))`. -/
theorem optStaffS_eq_newsvendor {V Λ w_s μ_s : ℝ} (hV : barCs Λ w_s μ_s ≤ V) :
    optStaffS V Λ w_s μ_s =
      optLamS V Λ w_s μ_s / μ_s + Real.sqrt (optLamS V Λ w_s μ_s / (μ_s * w_s)) := by
  simp only [optStaffS_def, optLamS_def, hV, ↓reduceIte]

/-! ### Optimal Welfare Evaluations -/

/-- Optimal consumer surplus under System S. -/
@[expose] def optCSS (V Λ w_s μ_s : ℝ) : ℝ :=
  consumerSurplusS V Λ (optPriceS V Λ w_s μ_s) (optWaitS V Λ w_s μ_s)

/-- Unfolding lemma for `optCSS`. -/
theorem optCSS_def (V Λ w_s μ_s : ℝ) :
    optCSS V Λ w_s μ_s =
      consumerSurplusS V Λ (optPriceS V Λ w_s μ_s) (optWaitS V Λ w_s μ_s) := rfl

/-- Optimal labor welfare under System S. -/
@[expose] def optLWS (V Λ w_s μ_s : ℝ) : ℝ :=
  laborWelfareS w_s (optStaffS V Λ w_s μ_s)

/-- Unfolding lemma for `optLWS`. -/
theorem optLWS_def (V Λ w_s μ_s : ℝ) :
    optLWS V Λ w_s μ_s = laborWelfareS w_s (optStaffS V Λ w_s μ_s) := rfl

/-- Optimal social welfare under System S. -/
@[expose] def optSWS (V Λ w_s μ_s : ℝ) : ℝ :=
  socialWelfareS V Λ (optPriceS V Λ w_s μ_s) w_s (optStaffS V Λ w_s μ_s) (optWaitS V Λ w_s μ_s)

/-- Unfolding lemma for `optSWS`. -/
theorem optSWS_def (V Λ w_s μ_s : ℝ) :
    optSWS V Λ w_s μ_s =
      socialWelfareS V Λ (optPriceS V Λ w_s μ_s) w_s (optStaffS V Λ w_s μ_s)
        (optWaitS V Λ w_s μ_s) := rfl

/-- Closed-form System S consumer surplus `CS^S = sqrt(w_s * Λ / μ_s) / 2` when `V ≥ barCs`. -/
theorem optCSS_eq_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    optCSS V Λ w_s μ_s = Real.sqrt (w_s * Λ / μ_s) / 2 := by
  have hWs : 0 < Real.sqrt (w_s / (Λ * μ_s)) := Real.sqrt_pos.mpr (div_pos hw (mul_pos hΛ hμ))
  simp only [optCSS_def, optPriceS_def, optWaitS_def, hV, ↓reduceIte]
  rw [consumerSurplusS_eq_of_pos hWs]
  have hdiv : (V - (V - Real.sqrt (w_s / (Λ * μ_s)))) / Real.sqrt (w_s / (Λ * μ_s)) = 1 := by
    field_simp; ring
  rw [hdiv]; norm_num
  linarith [mul_sqrt_div_eq hΛ hw hμ]

/-- Optimal consumer surplus under System S is strictly positive when `V ≥ barCs`. -/
theorem optCSS_pos_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    0 < optCSS V Λ w_s μ_s := by
  rw [optCSS_eq_of_ge hΛ hw hμ hV]; positivity

/-- Closed-form System S labor welfare when `V ≥ barCs` and `w_s ∈ (0, 1]`. -/
theorem optLWS_eq_of_mem_Icc {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw0 : 0 < w_s) (hw1 : w_s ≤ 1)
    (hμ : 0 < μ_s) (hV : barCs Λ w_s μ_s ≤ V) :
    optLWS V Λ w_s μ_s =
      (1 - w_s / 2) * (Real.sqrt (w_s * Λ / μ_s) + w_s * Λ / μ_s) := by
  simp only [optLWS_def, optStaffS_def, hV, ↓reduceIte]
  rw [laborWelfareS_eq_of_mem_Icc ⟨hw0.le, hw1⟩]
  have h1 : Real.sqrt (Λ / (μ_s * w_s)) * w_s = Real.sqrt (w_s * Λ / μ_s) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Λ / (μ_s * w_s)) * w_s),
      mul_pow, Real.sq_sqrt (by positivity)]
    congr 1; field_simp
  nlinarith [show (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) * w_s =
    w_s * Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s)) * w_s from by ring]

/-- Closed-form System S labor welfare when `V ≥ barCs` and `1 ≤ w_s`. -/
theorem optLWS_eq_of_ge_one {V Λ w_s μ_s : ℝ} (hw1 : 1 ≤ w_s) (hV : barCs Λ w_s μ_s ≤ V) :
    optLWS V Λ w_s μ_s =
      (w_s - 1 / 2) * (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) := by
  simp only [optLWS_def, optStaffS_def, hV, ↓reduceIte]
  rw [laborWelfareS_def, unifIntegral_id_le, min_eq_right hw1, max_eq_right zero_le_one]
  ring

/-- Optimal labor welfare under System S is strictly positive when `V ≥ barCs`. -/
theorem optLWS_pos_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    0 < optLWS V Λ w_s μ_s := by
  rcases le_or_gt w_s 1 with hw1 | hw1
  · rw [optLWS_eq_of_mem_Icc hΛ hw hw1 hμ hV]
    exact mul_pos (by linarith) (by positivity)
  · rw [optLWS_eq_of_ge_one hw1.le hV]
    exact mul_pos (by linarith) (by positivity)

/-- System S social welfare identity `SW^S = π^S + LW^S + CS^S` when `V ≥ barCs`. -/
theorem optSWS_eq_sum {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s = optProfitS V Λ w_s μ_s + optLWS V Λ w_s μ_s + optCSS V Λ w_s μ_s := by
  rw [optSWS_def, optCSS_def, optLWS_def, optProfitS_eq hΛ hw hμ, ← profitS_opt hΛ hw hμ]
  have hk_pos : 0 < optStaffS V Λ w_s μ_s := by
    simp only [optStaffS_def, hV, ↓reduceIte]; positivity
  exact socialWelfareS_eq_profit_add_laborWelfare_add_consumerSurplus
    (isFeasibleS_opt hΛ hw hμ) (Or.inl hk_pos)

/-- Closed-form System S social welfare when `V ≥ barCs` and `w_s ∈ (0, 1]`. -/
theorem optSWS_eq_of_mem_Icc {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw0 : 0 < w_s) (hw1 : w_s ≤ 1)
    (hμ : 0 < μ_s) (hV : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s =
      V * Λ - w_s ^ 2 * Λ / (2 * μ_s) - (1 + w_s) / 2 * Real.sqrt (w_s * Λ / μ_s) := by
  rw [optSWS_eq_sum hΛ hw0 hμ hV, optProfitS_eq_of_ge hΛ hw0 hμ hV,
    optLWS_eq_of_mem_Icc hΛ hw0 hw1 hμ hV, optCSS_eq_of_ge hΛ hw0 hμ hV, barCs_def]
  have h1 := mul_sqrt_div_eq hΛ hw0 hμ
  calc Λ * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) +
          (1 - w_s / 2) * (Real.sqrt (w_s * Λ / μ_s) + w_s * Λ / μ_s) +
          Real.sqrt (w_s * Λ / μ_s) / 2
      = V * Λ - w_s * Λ / μ_s - 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) +
          (1 - w_s / 2) * (Real.sqrt (w_s * Λ / μ_s) + w_s * Λ / μ_s) +
          Real.sqrt (w_s * Λ / μ_s) / 2 := by ring
    _ = V * Λ - w_s ^ 2 * Λ / (2 * μ_s) -
          (1 + w_s) / 2 * Real.sqrt (w_s * Λ / μ_s) := by rw [h1]; ring

/-- Closed-form System S social welfare when `V ≥ barCs` and `1 ≤ w_s`. -/
theorem optSWS_eq_of_ge_one {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw1 : 1 ≤ w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s =
      V * Λ - Λ / (2 * μ_s) - Real.sqrt (w_s * Λ / μ_s) / 2 -
        Real.sqrt (Λ / (μ_s * w_s)) / 2 := by
  have hw0 : 0 < w_s := lt_of_lt_of_le zero_lt_one hw1
  rw [optSWS_eq_sum hΛ hw0 hμ hV, optProfitS_eq_of_ge hΛ hw0 hμ hV,
    optLWS_eq_of_ge_one hw1 hV, optCSS_eq_of_ge hΛ hw0 hμ hV, barCs_def]
  have h1 := mul_sqrt_div_eq hΛ hw0 hμ
  have h2 : w_s * Real.sqrt (Λ / (μ_s * w_s)) = Real.sqrt (w_s * Λ / μ_s) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ w_s * Real.sqrt (Λ / (μ_s * w_s))),
      mul_pow, Real.sq_sqrt (by positivity)]
    congr 1; field_simp
  calc Λ * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) +
          (w_s - 1 / 2) * (Λ / μ_s + Real.sqrt (Λ / (μ_s * w_s))) +
          Real.sqrt (w_s * Λ / μ_s) / 2
      = V * Λ - w_s * (Λ / μ_s) - 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) +
          w_s * Real.sqrt (Λ / (μ_s * w_s)) + w_s * (Λ / μ_s) - Λ / (2 * μ_s) -
          Real.sqrt (Λ / (μ_s * w_s)) / 2 + Real.sqrt (w_s * Λ / μ_s) / 2 := by ring
    _ = V * Λ - Λ / (2 * μ_s) - Real.sqrt (w_s * Λ / μ_s) / 2 -
          Real.sqrt (Λ / (μ_s * w_s)) / 2 := by rw [h1, h2]; ring

/-- Optimal social welfare under System S is strictly positive when `V ≥ barCs`. -/
theorem optSWS_pos_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    0 < optSWS V Λ w_s μ_s := by
  rw [optSWS_eq_sum hΛ hw hμ hV]
  have hpi : 0 ≤ optProfitS V Λ w_s μ_s := by
    rw [optProfitS_eq_of_ge hΛ hw hμ hV]
    exact mul_nonneg hΛ.le (sub_nonneg.mpr hV)
  linarith [optLWS_pos_of_ge hΛ hw hμ hV, optCSS_pos_of_ge hΛ hw hμ hV]

/-- Optimal social welfare under System S is strictly bounded by `V * Λ` when `V ≥ barCs`. -/
theorem optSWS_lt_of_ge {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμ : 0 < μ_s)
    (hV : barCs Λ w_s μ_s ≤ V) :
    optSWS V Λ w_s μ_s < V * Λ := by
  rcases le_or_gt w_s 1 with hw1 | hw1
  · rw [optSWS_eq_of_mem_Icc hΛ hw hw1 hμ hV]
    have h1 : 0 < w_s ^ 2 * Λ / (2 * μ_s) := by positivity
    have h2 : 0 < (1 + w_s) / 2 * Real.sqrt (w_s * Λ / μ_s) := by positivity
    linarith
  · rw [optSWS_eq_of_ge_one hΛ hw1.le hμ hV]
    have h1 : 0 < Λ / (2 * μ_s) := by positivity
    have h2 : 0 < Real.sqrt (w_s * Λ / μ_s) / 2 := by positivity
    have h3 : 0 < Real.sqrt (Λ / (μ_s * w_s)) / 2 := by positivity
    linarith

end Papers.arxiv_2411_06793
