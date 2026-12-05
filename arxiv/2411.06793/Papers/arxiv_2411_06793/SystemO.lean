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

/-!
# System O: On-Demand Service Optimal Policy and Profit

Formalizes Proposition `O-only` and the System O row of Table 1 (`ec-table-opt-solutions`) in
Section 3.2 of Lu, Weng, and Xiao (*Service Deployment in the On-Demand Economy: Employees,
Contractors, or Both?*, `arXiv:2411.06793`), under standard Lean axioms.

## Main declarations

- `optLamO`, `optQueueLenO`, `optWaitO`, `optPriceO`, `optStaffO`, `optWageO`,
  `optProfitOFormula`: closed-form optimal decision variables and profit for System O.
- `optProfitOQuad_eq`, `optProfitOQuad_eq_of_ge`, `optProfitOQuad_eq_of_le`,
  `optProfitOQuad_strictMono_K`, `optProfitOQuad_tendsto_atTop`,
  `optProfitOQuad_tendsto_zero_nhdsGT_zero`: exact characterization, monotonicity, and limits
  for the quadratic-cost relaxation `optProfitOQuad`.
- `isFeasibleO_opt_of_le`, `optProfitO_eq_optProfitOQuad_of_le`, `optProfitO_eq_of_le`,
  `optProfitO_pos`, `optProfitO_mono_K`: exact uniform-reservation System O optimality under
  contractor-pool interiority `optStaffO ≤ K`, together with unconditional positivity and
  monotonicity in `K`.

## Source correspondence

- Section 3.2 (`O-only`), Table 1 (`ec-table-opt-solutions`), and Proof of Proposition `O-only`
  of `arXiv:2411.06793`.

## Formalization notes

- Proposition `O-only` and Table 1 treat the quadratic-cost equilibrium
  `k_o ^ 2 = lam_o * K * w_o` without enforcing the uniform-CDF saturation bound `k_o ≤ K`; the
  closed-form solution is exact for `IsFeasibleO` precisely when `optStaffO ≤ K`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

/-! ### Optimal System O Policy and Closed-Form Profit -/

/-- Optimal customer arrival rate under System O (quadratic-cost formulation). -/
def optLamO (V Λ K μ_o : ℝ) : ℝ :=
  if barK V Λ μ_o ≤ K then Λ else K / barK V Λ μ_o * Λ
/-- Unfolding lemma for `optLamO`. -/
theorem optLamO_def (V Λ K μ_o : ℝ) :
    optLamO V Λ K μ_o = if barK V Λ μ_o ≤ K then Λ else K / barK V Λ μ_o * Λ := rfl
/-- Optimal average customer queue length under System O. -/
def optQueueLenO (V Λ K μ_o : ℝ) : ℝ :=
  if barK V Λ μ_o ≤ K then barLo Λ K μ_o else Real.sqrt (V * Λ + 1) - 1
/-- Unfolding lemma for `optQueueLenO`. -/
theorem optQueueLenO_def (V Λ K μ_o : ℝ) :
    optQueueLenO V Λ K μ_o =
      if barK V Λ μ_o ≤ K then barLo Λ K μ_o else Real.sqrt (V * Λ + 1) - 1 := rfl
/-- Optimal expected lead time under System O. -/
def optWaitO (V Λ K μ_o : ℝ) : ℝ := optQueueLenO V Λ K μ_o / optLamO V Λ K μ_o
/-- Unfolding lemma for `optWaitO`. -/
theorem optWaitO_def (V Λ K μ_o : ℝ) :
    optWaitO V Λ K μ_o = optQueueLenO V Λ K μ_o / optLamO V Λ K μ_o := rfl
/-- Optimal service price under System O. -/
def optPriceO (V Λ K μ_o : ℝ) : ℝ := V - optQueueLenO V Λ K μ_o / Λ
/-- Unfolding lemma for `optPriceO`. -/
theorem optPriceO_def (V Λ K μ_o : ℝ) :
    optPriceO V Λ K μ_o = V - optQueueLenO V Λ K μ_o / Λ := rfl
/-- Optimal number of participating contractors under System O (quadratic-cost formulation). -/
def optStaffO (V Λ K μ_o : ℝ) : ℝ :=
  (1 + optQueueLenO V Λ K μ_o) * optLamO V Λ K μ_o / (μ_o * optQueueLenO V Λ K μ_o)
/-- Unfolding lemma for `optStaffO`. -/
theorem optStaffO_def (V Λ K μ_o : ℝ) :
    optStaffO V Λ K μ_o =
      (1 + optQueueLenO V Λ K μ_o) * optLamO V Λ K μ_o / (μ_o * optQueueLenO V Λ K μ_o) := rfl
/-- Optimal per-service contractor wage under System O (quadratic-cost formulation). -/
def optWageO (V Λ K μ_o : ℝ) : ℝ := (optStaffO V Λ K μ_o) ^ 2 / (optLamO V Λ K μ_o * K)
/-- Unfolding lemma for `optWageO`. -/
theorem optWageO_def (V Λ K μ_o : ℝ) :
    optWageO V Λ K μ_o = (optStaffO V Λ K μ_o) ^ 2 / (optLamO V Λ K μ_o * K) := rfl
/-- Closed-form optimal profit value for System O (quadratic-cost formulation). -/
def optProfitOFormula (V Λ K μ_o : ℝ) : ℝ :=
  if barK V Λ μ_o ≤ K then Λ * (V - barCo Λ K μ_o)
  else K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2)
/-- Unfolding lemma for `optProfitOFormula`. -/
theorem optProfitOFormula_def (V Λ K μ_o : ℝ) :
    optProfitOFormula V Λ K μ_o =
      if barK V Λ μ_o ≤ K then Λ * (V - barCo Λ K μ_o)
      else K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) := rfl

/-! ### Positivity, Bounds, Continuity, and Branch Evaluations -/

private lemma barLo_le_sqrt_iff {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) :
    barLo Λ K μ_o ≤ Real.sqrt (V * Λ + 1) - 1 ↔ barK V Λ μ_o ≤ K := by
  let s := Real.sqrt (V * Λ + 1) - 1
  have hs : 0 < s := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  rw [← barLo_ratio_strictMono.le_iff_le (barLo_pos hΛ hK hμ).le hs.le, barLo_eq hΛ hK hμ,
    barK_def, show Real.sqrt (V * Λ + 1) - 1 = s from rfl,
    show Real.sqrt (V * Λ + 1) = 1 + s from by ring,
    div_le_div_iff₀ (mul_pos hK (sq_pos_of_pos hμ)) (by linarith),
    div_le_iff₀ (mul_pos (sq_pos_of_pos hμ) (pow_pos hs 3))]
  constructor <;> intro h <;> nlinarith

private lemma barLo_eq_sqrt_of_eq {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    barLo Λ (barK V Λ μ_o) μ_o = Real.sqrt (V * Λ + 1) - 1 := by
  have hs : 0 < Real.sqrt (V * Λ + 1) - 1 := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  refine (barLo_unique hΛ (barK_pos hV hΛ hμ) hμ hs ?_).symm
  rw [barK_def, show 1 + (Real.sqrt (V * Λ + 1) - 1) = Real.sqrt (V * Λ + 1) from by ring]
  have hne : Real.sqrt (V * Λ + 1) ≠ 0 := by linarith
  have hsne : Real.sqrt (V * Λ + 1) - 1 ≠ 0 := hs.ne'
  field_simp

/-- At `K = barK V Λ μ_o`, the two branches of `optProfitOFormula` agree. -/
theorem optProfitOFormula_eq_at_barK {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Λ * (V - barCo Λ (barK V Λ μ_o) μ_o) =
      barK V Λ μ_o * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) := by
  let s := Real.sqrt (V * Λ + 1) - 1
  have hs_sq : (1 + s) ^ 2 = V * Λ + 1 := by
    rw [show 1 + s = Real.sqrt (V * Λ + 1) from by dsimp [s]; ring]
    exact Real.sq_sqrt (by nlinarith)
  have hVeq : V * Λ = s ^ 2 + 2 * s := by linarith
  rw [barCo_def, barLo_eq_sqrt_of_eq hV hΛ hμ, barK_def,
    show Real.sqrt (V * Λ + 1) - 1 = s from rfl,
    show Real.sqrt (V * Λ + 1) = 1 + s from by dsimp [s]; ring]
  have hsne : s ≠ 0 := (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)).ne'
  calc Λ * (V - s * (3 + s) / (2 * Λ))
      = V * Λ - s * (3 + s) / 2 := by field_simp
    _ = s * (1 + s) / 2 := by rw [hVeq]; ring
    _ = 2 * Λ ^ 2 * (1 + s) / (μ_o ^ 2 * s ^ 3) * μ_o ^ 2 * s ^ 4 / (4 * Λ ^ 2) := by
        field_simp; ring

/-- Positivity of `optLamO`. -/
theorem optLamO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optLamO V Λ K μ_o := by
  rw [optLamO_def]; split_ifs
  · exact hΛ
  · exact mul_pos (div_pos hK (barK_pos hV hΛ hμ)) hΛ

/-- Upper bound `optLamO ≤ Λ`. -/
theorem optLamO_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    optLamO V Λ K μ_o ≤ Λ := by
  rw [optLamO_def]; split_ifs with h
  · exact le_rfl
  · exact mul_le_of_le_one_left hΛ.le ((div_le_one (barK_pos hV hΛ hμ)).mpr (not_le.mp h).le)

/-- Positivity of `optQueueLenO`. -/
theorem optQueueLenO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) : 0 < optQueueLenO V Λ K μ_o := by
  rw [optQueueLenO_def]; split_ifs
  · exact barLo_pos hΛ hK hμ
  · exact sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)

/-- Positivity of `optWaitO`. -/
theorem optWaitO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optWaitO V Λ K μ_o :=
  div_pos (optQueueLenO_pos hV hΛ hK hμ) (optLamO_pos hV hΛ hK hμ)

/-- Positivity of `optStaffO`. -/
theorem optStaffO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optStaffO V Λ K μ_o := by
  rw [optStaffO_def]
  exact div_pos (mul_pos (by linarith [optQueueLenO_pos hV hΛ hK hμ]) (optLamO_pos hV hΛ hK hμ))
    (mul_pos hμ (optQueueLenO_pos hV hΛ hK hμ))

/-- Positivity of `optWageO` when `V, Λ, K, μ_o > 0`. -/
theorem optWageO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    0 < optWageO V Λ K μ_o := by
  rw [optWageO_def]
  exact div_pos (sq_pos_of_pos (optStaffO_pos hV hΛ hK hμ))
    (mul_pos (optLamO_pos hV hΛ hK hμ) hK)

/-- Strict positivity of `optProfitOFormula`. -/
theorem optProfitOFormula_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) : 0 < optProfitOFormula V Λ K μ_o := by
  rw [optProfitOFormula_def]; split_ifs with hge
  · exact mul_pos hΛ (sub_pos.mpr (barCo_lt_of_barK_le hV hΛ hμ hge))
  · exact div_pos (mul_pos (mul_pos hK (sq_pos_of_pos hμ))
      (pow_pos (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)) 4))
      (mul_pos (by norm_num) (sq_pos_of_pos hΛ))

/-- Upper bound `optProfitOFormula < V * Λ`. -/
theorem optProfitOFormula_lt {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) : optProfitOFormula V Λ K μ_o < V * Λ := by
  rw [optProfitOFormula_def]; split_ifs with hge
  · have hCo := barCo_pos hΛ hK hμ; nlinarith
  · have hs1 : 1 < Real.sqrt (V * Λ + 1) := one_lt_sqrt_mul_add_one hV hΛ
    have hmul : K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) <
        barK V Λ μ_o * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right (not_le.mp hge) (sq_pos_of_pos hμ))
        (pow_pos (sub_pos.mpr hs1) 4)) (by positivity)
    rw [← optProfitOFormula_eq_at_barK hV hΛ hμ] at hmul
    have hCo := barCo_pos hΛ (barK_pos hV hΛ hμ) hμ
    nlinarith

/-- Closed-form `optWaitO` when `barK V Λ μ_o ≤ K`. -/
theorem optWaitO_eq_of_ge {V Λ K μ_o : ℝ} (hK : barK V Λ μ_o ≤ K) :
    optWaitO V Λ K μ_o = barLo Λ K μ_o / Λ := by
  simp only [optWaitO_def, optQueueLenO_def, optLamO_def, hK, ↓reduceIte]

/-- Closed-form `optWaitO` when `K < barK V Λ μ_o`. -/
theorem optWaitO_eq_of_lt {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK : K < barK V Λ μ_o) :
    optWaitO V Λ K μ_o =
      2 * Λ * Real.sqrt (V * Λ + 1) / (K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 2) := by
  have hnb : ¬ barK V Λ μ_o ≤ K := not_le.mpr hK
  simp only [optWaitO_def, optQueueLenO_def, optLamO_def, hnb, ↓reduceIte]
  rw [barK_def]
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  field_simp

/-- Alternative expression for `optWaitO` in terms of `barK` when `K ≤ barK V Λ μ_o`. -/
theorem optWaitO_eq_barK_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK : K ≤ barK V Λ μ_o) :
    optWaitO V Λ K μ_o = barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ) := by
  rcases eq_or_lt_of_le hK with rfl | hlt
  · have hbk := (barK_pos hV hΛ hμ).ne'
    rw [optWaitO_eq_of_ge le_rfl, barLo_eq_sqrt_of_eq hV hΛ hμ]; field_simp
  · rw [optWaitO_eq_of_lt hV hΛ hμ hlt, barK_def]
    have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
    field_simp

/-- Closed-form `optPriceO` when `barK V Λ μ_o ≤ K`. -/
theorem optPriceO_eq_of_ge {V Λ K μ_o : ℝ} (hK : barK V Λ μ_o ≤ K) :
    optPriceO V Λ K μ_o = V - barLo Λ K μ_o / Λ := by
  simp only [optPriceO_def, optQueueLenO_def, hK, ↓reduceIte]

/-- Closed-form `optPriceO` when `K ≤ barK V Λ μ_o`. -/
theorem optPriceO_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK : K ≤ barK V Λ μ_o) :
    optPriceO V Λ K μ_o = V - (Real.sqrt (V * Λ + 1) - 1) / Λ := by
  rw [optPriceO_def, optQueueLenO_def]; split_ifs with h
  · rw [le_antisymm hK h, barLo_eq_sqrt_of_eq hV hΛ hμ]
  · rfl

/-- Closed-form `optStaffO` when `barK V Λ μ_o ≤ K`. -/
theorem optStaffO_eq_of_ge {V Λ K μ_o : ℝ} (hK : barK V Λ μ_o ≤ K) :
    optStaffO V Λ K μ_o = Λ * (1 + barLo Λ K μ_o) / (μ_o * barLo Λ K μ_o) := by
  simp only [optStaffO_def, optQueueLenO_def, optLamO_def, hK, ↓reduceIte]; ring

/-- Closed-form `optStaffO` when `K ≤ barK V Λ μ_o`. -/
theorem optStaffO_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o)
    (hK : K ≤ barK V Λ μ_o) :
    optStaffO V Λ K μ_o =
      K * Λ * Real.sqrt (V * Λ + 1) /
        (barK V Λ μ_o * μ_o * (Real.sqrt (V * Λ + 1) - 1)) := by
  have hbk := (barK_pos hV hΛ hμ).ne'
  have hs := (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)).ne'
  have hrw : 1 + (Real.sqrt (V * Λ + 1) - 1) = Real.sqrt (V * Λ + 1) := by ring
  rw [optStaffO_def, optQueueLenO_def, optLamO_def]; split_ifs with h
  · rw [le_antisymm hK h, barLo_eq_sqrt_of_eq hV hΛ hμ, hrw]; field_simp
  · rw [hrw]; field_simp

/-- Closed-form `optWageO` when `barK V Λ μ_o ≤ K`. -/
theorem optWageO_eq_of_ge {V Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hge : barK V Λ μ_o ≤ K) :
    optWageO V Λ K μ_o = barLo Λ K μ_o * (1 + barLo Λ K μ_o) / (2 * Λ) := by
  simp only [optWageO_def, optStaffO_eq_of_ge hge, optLamO_def, hge, ↓reduceIte]
  have ha := barLo_pos hΛ hK hμ
  have haeq : K * μ_o ^ 2 * barLo Λ K μ_o ^ 3 = 2 * Λ ^ 2 * (1 + barLo Λ K μ_o) := by
    have h1 := barLo_eq hΛ hK hμ
    rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at h1
    linarith
  rw [div_eq_div_iff (by positivity) (mul_pos two_pos hΛ).ne']
  field_simp; linarith [haeq]

/-- Payout ratio `optWageO = optPriceO / 2` when `K ≤ barK V Λ μ_o`. -/
theorem optWageO_eq_half_optPriceO {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o) :
    optWageO V Λ K μ_o = optPriceO V Λ K μ_o / 2 := by
  rw [optWageO_def, optStaffO_eq_of_le hV hΛ hμ hle, optPriceO_eq_of_le hV hΛ hμ hle, optLamO_def]
  have hs1 : 1 < Real.sqrt (V * Λ + 1) := one_lt_sqrt_mul_add_one hV hΛ
  have hs_sq : Real.sqrt (V * Λ + 1) ^ 2 = V * Λ + 1 := Real.sq_sqrt (by nlinarith)
  have hVeq : V - (Real.sqrt (V * Λ + 1) - 1) / Λ =
      Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / Λ := by field_simp; linarith
  rw [hVeq]; split_ifs with hge
  · rw [le_antisymm hle hge, barK_def]; field_simp
  · rw [barK_def]; field_simp

/-! ### Proposition `O-only`: Quadratic-Cost Formulation -/

/-- Closed-form System O policy is feasible in the quadratic-cost problem `IsFeasibleOQuad`. -/
theorem isFeasibleOQuad_opt {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) :
    IsFeasibleOQuad V Λ K μ_o (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o)
      (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o) := by
  rw [isFeasibleOQuad_iff]; left
  have hk := optStaffO_pos hV hΛ hK hμ
  have hlam := optLamO_pos hV hΛ hK hμ
  have hL := optQueueLenO_pos hV hΛ hK hμ
  have hW := optWaitO_pos hV hΛ hK hμ
  have hdiff : optStaffO V Λ K μ_o * μ_o - optLamO V Λ K μ_o =
      optLamO V Λ K μ_o / optQueueLenO V Λ K μ_o := by rw [optStaffO_def]; field_simp; ring
  have hlt : optLamO V Λ K μ_o < optStaffO V Λ K μ_o * μ_o := by
    rw [← sub_pos, hdiff]; exact div_pos hlam hL
  have harr : optLamO V Λ K μ_o =
      arrivalRateS V Λ (optPriceO V Λ K μ_o) (optWaitO V Λ K μ_o) := by
    rw [arrivalRateS_eq_of_pos hW, optPriceO_def, optWaitO_def]
    have hdiv : (V - (V - optQueueLenO V Λ K μ_o / Λ)) /
        (optQueueLenO V Λ K μ_o / optLamO V Λ K μ_o) = optLamO V Λ K μ_o / Λ := by
      field_simp; ring
    have h01 : 0 ≤ optLamO V Λ K μ_o / Λ ∧ optLamO V Λ K μ_o / Λ ≤ 1 :=
      ⟨div_nonneg hlam.le hΛ.le, (div_le_one hΛ).mpr (optLamO_le hV hΛ hμ)⟩
    rw [hdiv, min_eq_left h01.2, max_eq_right h01.1]; field_simp
  exact ⟨(optWageO_pos hV hΛ hK hμ).le, hk, hlt,
    by rw [leadTime_def, hdiff, optWaitO_def, inv_div], harr,
    by rw [optWageO_def]; field_simp⟩

/-- Profit achieved by the closed-form System O policy equals `optProfitOFormula`. -/
theorem profitO_opt {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o) :
    profitO (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o) (optLamO V Λ K μ_o) =
      optProfitOFormula V Λ K μ_o := by
  rw [profitO_def, optProfitOFormula_def]; split_ifs with hge
  · simp only [optPriceO_eq_of_ge hge, optWageO_eq_of_ge hΛ hK hμ hge, optLamO_def, hge,
      ↓reduceIte, barCo_def]
    field_simp; ring
  · have hlt : K < barK V Λ μ_o := not_le.mp hge
    simp only [optWageO_eq_half_optPriceO hV hΛ hK hμ hlt.le,
      optPriceO_eq_of_le hV hΛ hμ hlt.le, optLamO_def, hge, ↓reduceIte]
    have hs1 : 1 < Real.sqrt (V * Λ + 1) := one_lt_sqrt_mul_add_one hV hΛ
    have hs_sq : Real.sqrt (V * Λ + 1) ^ 2 = V * Λ + 1 := Real.sq_sqrt (by nlinarith)
    have hVeq : V - (Real.sqrt (V * Λ + 1) - 1) / Λ =
        Real.sqrt (V * Λ + 1) * (Real.sqrt (V * Λ + 1) - 1) / Λ := by field_simp; linarith
    rw [hVeq, barK_def]; field_simp; norm_num

private lemma sos_poly_ineq {a x t : ℝ} (ha : 0 < a) (hx : 0 < x) (ht : 0 ≤ t) :
    0 ≤ a ^ 3 * (1 + x) ^ 2 * t ^ 2 + 2 * (1 + a) * x ^ 2 * (x - a * (2 + a)) * t +
      a * (1 + a) ^ 2 * x ^ 2 := by
  by_cases hxa : a * (2 + a) ≤ x
  · have h2 : 0 ≤ 2 * (1 + a) * x ^ 2 * (x - a * (2 + a)) * t :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) (sq_nonneg x))
        (sub_nonneg.mpr hxa)) ht
    nlinarith [show 0 ≤ a ^ 3 * (1 + x) ^ 2 * t ^ 2 by positivity,
      show 0 ≤ a * (1 + a) ^ 2 * x ^ 2 by positivity]
  · have hsub : 0 ≤ a * (2 + a) - x := sub_nonneg.mpr (not_le.mp hxa).le
    have hc : 0 < a ^ 3 * (1 + x) ^ 2 := by positivity
    have hid : a ^ 3 * (1 + x) ^ 2 * (a ^ 3 * (1 + x) ^ 2 * t ^ 2 +
        2 * (1 + a) * x ^ 2 * (x - a * (2 + a)) * t + a * (1 + a) ^ 2 * x ^ 2) =
        (a ^ 3 * (1 + x) ^ 2 * t + (1 + a) * x ^ 2 * (x - a * (2 + a))) ^ 2 +
        (1 + a) ^ 2 * x ^ 2 * (x - a) ^ 2 * (a ^ 2 * (1 + x) + x * (a * (2 + a) - x)) := by
      ring
    nlinarith [show 0 ≤ (a ^ 3 * (1 + x) ^ 2 * t + (1 + a) * x ^ 2 * (x - a * (2 + a))) ^ 2 +
      (1 + a) ^ 2 * x ^ 2 * (x - a) ^ 2 * (a ^ 2 * (1 + x) + x * (a * (2 + a) - x)) by
        positivity]

/-- Key lower bound on the quadratic waiting-and-staffing cost term in terms of `barLo`. -/
theorem quad_cost_ge_linear {Λ K μ_o lam L : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hlam : 0 ≤ lam) (hL : 0 < L) :
    let a := barLo Λ K μ_o
    a * (3 + a) / 2 - a * (2 + a) * (1 - lam / Λ) ≤
      lam * L / Λ + lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) := by
  intro a
  have ha : 0 < a := barLo_pos hΛ hK hμ
  have hKeq : 1 / (K * μ_o ^ 2) = a ^ 3 / (2 * Λ ^ 2 * (1 + a)) := by
    have haeq := barLo_eq hΛ hK hμ
    rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at haeq
    rw [div_eq_div_iff (mul_pos hK (sq_pos_of_pos hμ)).ne' (by positivity), one_mul]
    linarith
  let t := lam / Λ
  have hq : 0 ≤ (a ^ 3 * (1 + L) ^ 2 * t ^ 2 +
      2 * (1 + a) * L ^ 2 * (L - a * (2 + a)) * t + a * (1 + a) ^ 2 * L ^ 2) /
      (2 * (1 + a) * L ^ 2) :=
    div_nonneg (sos_poly_ineq ha hL (div_nonneg hlam hΛ.le)) (by positivity)
  have hid : t * L + t ^ 2 * a ^ 3 * (1 + L) ^ 2 / (2 * (1 + a) * L ^ 2) -
      (a * (3 + a) / 2 - a * (2 + a) * (1 - t)) =
      (a ^ 3 * (1 + L) ^ 2 * t ^ 2 +
        2 * (1 + a) * L ^ 2 * (L - a * (2 + a)) * t + a * (1 + a) ^ 2 * L ^ 2) /
      (2 * (1 + a) * L ^ 2) := by field_simp; ring
  have hrw : lam * L / Λ + lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) =
      t * L + t ^ 2 * a ^ 3 * (1 + L) ^ 2 / (2 * (1 + a) * L ^ 2) := by
    have hsub : lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) =
        (lam ^ 2 * (1 + L) ^ 2 / L ^ 2) * (1 / (K * μ_o ^ 2)) := by ring
    rw [hsub, hKeq]; dsimp [t]; field_simp
  rw [hrw]; linarith

private lemma profitOQuad_le_of_le_barK {V Λ K μ_o lam L : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμ : 0 < μ_o) (hlam : 0 < lam) (hL : 0 < L) :
    lam * (V - L / Λ) - lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) ≤
      K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) := by
  by_cases hLV : V * Λ ≤ L
  · have h1 : V - L / Λ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hΛ]; exact hLV
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le h1,
      show 0 ≤ lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) by positivity,
      show 0 ≤ K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) by positivity]
  · have hLlt : L < V * Λ := not_le.mp hLV
    let A := (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2)
    let B := V - L / Λ
    have hA : 0 < A := by positivity
    have hcomp : B * lam - A * lam ^ 2 ≤ B ^ 2 / (4 * A) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) hA)]
      nlinarith [sq_nonneg (2 * A * lam - B)]
    have hBA : B ^ 2 / (4 * A) =
        K * μ_o ^ 2 / (4 * Λ ^ 2) * (L * (V * Λ - L) / (1 + L)) ^ 2 := by
      dsimp [A, B]; field_simp
    let s := Real.sqrt (V * Λ + 1)
    have hs1 : 1 < s := one_lt_sqrt_mul_add_one hV hΛ
    have hVL : V * Λ = s ^ 2 - 1 := by
      have hs_sq : s ^ 2 = V * Λ + 1 := Real.sq_sqrt (by nlinarith)
      linarith
    have hid : (s - 1) ^ 2 - L * (V * Λ - L) / (1 + L) = (1 + L - s) ^ 2 / (1 + L) := by
      have hden : 1 + L ≠ 0 := by linarith
      rw [hVL]; field_simp; ring
    have hboundL : L * (V * Λ - L) / (1 + L) ≤ (s - 1) ^ 2 := by
      have hsqnn : 0 ≤ (1 + L - s) ^ 2 / (1 + L) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hsq_mono : (L * (V * Λ - L) / (1 + L)) ^ 2 ≤ ((s - 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg hL.le (sub_nonneg.mpr hLlt.le)) (by linarith))
        hboundL 2
    rw [show lam * (V - L / Λ) - lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) =
        B * lam - A * lam ^ 2 from by dsimp [A, B]; ring]
    calc B * lam - A * lam ^ 2
        ≤ B ^ 2 / (4 * A) := hcomp
      _ = K * μ_o ^ 2 / (4 * Λ ^ 2) * (L * (V * Λ - L) / (1 + L)) ^ 2 := hBA
      _ ≤ K * μ_o ^ 2 / (4 * Λ ^ 2) * ((s - 1) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_mono (by positivity)
      _ = K * μ_o ^ 2 * (s - 1) ^ 4 / (4 * Λ ^ 2) := by ring

private lemma profitOQuad_le_of_ge_barK {V Λ K μ_o lam L : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμ : 0 < μ_o) (hge : barK V Λ μ_o ≤ K)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ Λ) (hL : 0 < L) :
    lam * (V - L / Λ) - lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) ≤
      Λ * (V - barCo Λ K μ_o) := by
  let a := barLo Λ K μ_o
  have ha_pos : 0 < a := barLo_pos hΛ hK hμ
  have h1 : 1 + a ≤ Real.sqrt (V * Λ + 1) := by
    linarith [(barLo_le_sqrt_iff hV hΛ hK hμ).mpr hge]
  have hsq : (1 + a) ^ 2 ≤ V * Λ + 1 :=
    (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (Real.sq_sqrt (by nlinarith))
  have hq := quad_cost_ge_linear hΛ hK hμ hlam0 hL
  have hrem : 0 ≤ (V * Λ - a * (2 + a)) * (1 - lam / Λ) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr ((div_le_one hΛ).mpr hlam1))
  have hCo : Λ * (V - barCo Λ K μ_o) = V * Λ - a * (3 + a) / 2 := by
    rw [barCo_def]; field_simp; ring
  have hid : V * lam - (a * (3 + a) / 2 - a * (2 + a) * (1 - lam / Λ)) =
      V * Λ - a * (3 + a) / 2 - (V * Λ - a * (2 + a)) * (1 - lam / Λ) := by field_simp; ring
  have hid2 : lam * (V - L / Λ) - lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2) =
      V * lam - (lam * L / Λ + lam ^ 2 * (1 + L) ^ 2 / (K * μ_o ^ 2 * L ^ 2)) := by ring
  linarith

/-- Upper bound for any feasible profit in `IsFeasibleOQuad`. -/
theorem profitO_le_optProfitOFormula_of_quad {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hfeas : IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o) :
    profitO p_o w_o lam_o ≤ optProfitOFormula V Λ K μ_o := by
  rw [optProfitOFormula_def]
  rcases isFeasibleOQuad_iff.mp hfeas with
      ⟨_, hk, hlamk, hW, hlam, hsq⟩ | ⟨_, hlam0, _, _, _⟩
  · have hlam_pos : 0 < lam_o := by
      by_contra hcon
      have h0 : lam_o = 0 := le_antisymm (not_lt.mp hcon) (hlam ▸ arrivalRateS_nonneg hΛ.le)
      rw [h0, zero_mul, zero_mul] at hsq
      exact hk.ne' (sq_eq_zero_iff.mp hsq)
    have hWpos : 0 < W_o := hW ▸ leadTime_pos hlamk
    have hlam_le : lam_o ≤ Λ := hlam ▸ arrivalRateS_le hΛ.le
    rw [arrivalRateS_eq_of_pos hWpos] at hlam
    have hmin_pos : 0 < min ((V - p_o) / W_o) 1 := by
      by_contra hcon; rw [max_eq_left (not_lt.mp hcon), mul_zero] at hlam; linarith
    have hp_le : p_o ≤ V - lam_o * W_o / Λ := by
      have hdiv : lam_o / Λ ≤ (V - p_o) / W_o := by
        rw [show lam_o / Λ = min ((V - p_o) / W_o) 1 from by
          rw [hlam, max_eq_right hmin_pos.le]; field_simp]
        exact min_le_left _ _
      have h2 := (le_div_iff₀ hWpos).mp hdiv
      nlinarith [show lam_o / Λ * W_o = lam_o * W_o / Λ from by ring]
    have hk_eq : k_o = (1 / W_o + lam_o) / μ_o := by
      have heq : 1 = (k_o * μ_o - lam_o) * W_o := by
        rw [← show W_o⁻¹ = k_o * μ_o - lam_o from by rw [hW, leadTime_def, inv_inv],
          inv_mul_cancel₀ hWpos.ne']
      field_simp; linarith
    have hcost_eq : lam_o * w_o = (1 / W_o + lam_o) ^ 2 / (K * μ_o ^ 2) := by
      have : lam_o * w_o = k_o ^ 2 / K := by rw [eq_div_iff hK.ne']; linarith
      rw [this, hk_eq, div_pow]; field_simp
    let L_o := lam_o * W_o
    have hLpos : 0 < L_o := mul_pos hlam_pos hWpos
    have hprof_le : profitO p_o w_o lam_o ≤
        lam_o * (V - L_o / Λ) - lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) := by
      rw [profitO_def, hcost_eq]
      have h1 : p_o * lam_o ≤ (V - L_o / Λ) * lam_o :=
        mul_le_mul_of_nonneg_right hp_le hlam_pos.le
      have h2 : (1 / W_o + lam_o) ^ 2 / (K * μ_o ^ 2) =
          lam_o ^ 2 * (1 + L_o) ^ 2 / (K * μ_o ^ 2 * L_o ^ 2) := by dsimp [L_o]; field_simp
      linarith
    split_ifs with hge
    · exact hprof_le.trans (profitOQuad_le_of_ge_barK hV hΛ hK hμ hge hlam_pos.le hlam_le hLpos)
    · exact hprof_le.trans (profitOQuad_le_of_le_barK hV hΛ hK hμ hlam_pos hLpos)
  · rw [profitO_def, hlam0, mul_zero, zero_mul, sub_zero, ← optProfitOFormula_def]
    exact (optProfitOFormula_pos hV hΛ hK hμ).le

/-- Proposition `O-only` (quadratic-cost formulation): closed-form optimal profit under
`IsFeasibleOQuad`. -/
theorem optProfitOQuad_eq {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) : optProfitOQuad V Λ K μ_o = optProfitOFormula V Λ K μ_o := by
  rw [optProfitOQuad_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ⟨V, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩,
      by rw [profitO_def]; ring⟩⟩ ?_
    rintro π hmem
    obtain ⟨p_o, w_o, k_o, lam_o, W_o, hfeas, rfl⟩ := mem_feasibleProfitsOQuad_iff.mp hmem
    exact profitO_le_optProfitOFormula_of_quad hV hΛ hK hμ hfeas
  · exact le_csSup (feasibleProfitsOQuad_bddAbove hV.le hΛ.le)
      ⟨optPriceO V Λ K μ_o, optWageO V Λ K μ_o, optStaffO V Λ K μ_o, optLamO V Λ K μ_o,
        optWaitO V Λ K μ_o, isFeasibleOQuad_opt hV hΛ hK hμ, (profitO_opt hV hΛ hK hμ).symm⟩

/-- Proposition `O-only` (quadratic-cost full coverage branch): when `barK V Λ μ_o ≤ K`,
`optProfitOQuad = Λ * (V - barCo Λ K μ_o)`. -/
theorem optProfitOQuad_eq_of_ge {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hge : barK V Λ μ_o ≤ K) :
    optProfitOQuad V Λ K μ_o = Λ * (V - barCo Λ K μ_o) := by
  simp only [optProfitOQuad_eq hV hΛ hK hμ, optProfitOFormula_def, hge, ↓reduceIte]

/-- Proposition `O-only` (quadratic-cost partial coverage branch): when `K ≤ barK V Λ μ_o`,
`optProfitOQuad = K * μ_o ^ 2 * (sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2)`. -/
theorem optProfitOQuad_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o) :
    optProfitOQuad V Λ K μ_o =
      K * μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2) := by
  rw [optProfitOQuad_eq hV hΛ hK hμ, optProfitOFormula_def]
  split_ifs with hge
  · exact (le_antisymm hle hge) ▸ optProfitOFormula_eq_at_barK hV hΛ hμ
  · rfl

/-- Full-coverage profit `Λ * (V - barCo Λ K μ_o)` never exceeds `optProfitOFormula`. -/
theorem optProfitOFormula_ge_full_coverage {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμ : 0 < μ_o) :
    Λ * (V - barCo Λ K μ_o) ≤ optProfitOFormula V Λ K μ_o := by
  rw [optProfitOFormula_def]; split_ifs
  · exact le_rfl
  · let a := barLo Λ K μ_o
    have ha : 0 < a := barLo_pos hΛ hK hμ
    have hKeq : 1 / (K * μ_o ^ 2) = a ^ 3 / (2 * Λ ^ 2 * (1 + a)) := by
      have haeq := barLo_eq hΛ hK hμ
      rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at haeq
      rw [div_eq_div_iff (mul_pos hK (sq_pos_of_pos hμ)).ne' (by positivity), one_mul]
      linarith
    have hid : Λ * (V - barCo Λ K μ_o) =
        Λ * (V - a / Λ) - Λ ^ 2 * (1 + a) ^ 2 / (K * μ_o ^ 2 * a ^ 2) := by
      have hsub : Λ ^ 2 * (1 + a) ^ 2 / (K * μ_o ^ 2 * a ^ 2) =
          (Λ ^ 2 * (1 + a) ^ 2 / a ^ 2) * (1 / (K * μ_o ^ 2)) := by ring
      rw [hsub, hKeq, barCo_def]; field_simp; ring
    rw [hid]; exact profitOQuad_le_of_le_barK hV hΛ hK hμ hΛ ha

/-- Quadratic-cost optimal profit `optProfitOQuad` is strictly increasing in `K`. -/
theorem optProfitOQuad_strictMono_K {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμ : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    optProfitOQuad V Λ K₁ μ_o < optProfitOQuad V Λ K₂ μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans hK
  have hs4 : 0 < (Real.sqrt (V * Λ + 1) - 1) ^ 4 :=
    pow_pos (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)) 4
  rcases le_or_gt K₂ (barK V Λ μ_o) with h2 | h2
  · rw [optProfitOQuad_eq_of_le hV hΛ hK₁ hμ (hK.le.trans h2),
      optProfitOQuad_eq_of_le hV hΛ hK₂ hμ h2]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hK (sq_pos_of_pos hμ)) hs4) (by positivity)
  · rcases le_or_gt (barK V Λ μ_o) K₁ with h1 | h1
    · rw [optProfitOQuad_eq_of_ge hV hΛ hK₁ hμ h1,
        optProfitOQuad_eq_of_ge hV hΛ hK₂ hμ (h1.trans hK.le)]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_left (barCo_strictAnti_K hΛ hμ hK₁ hK) V) hΛ
    · have hbk := barK_pos hV hΛ hμ
      have hleft : optProfitOQuad V Λ K₁ μ_o < optProfitOQuad V Λ (barK V Λ μ_o) μ_o := by
        rw [optProfitOQuad_eq_of_le hV hΛ hK₁ hμ h1.le,
          optProfitOQuad_eq_of_le hV hΛ hbk hμ le_rfl]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hμ)) hs4) (by positivity)
      have hright : optProfitOQuad V Λ (barK V Λ μ_o) μ_o < optProfitOQuad V Λ K₂ μ_o := by
        rw [optProfitOQuad_eq_of_ge hV hΛ hbk hμ le_rfl,
          optProfitOQuad_eq_of_ge hV hΛ hK₂ hμ h2.le]
        exact mul_lt_mul_of_pos_left (sub_lt_sub_left (barCo_strictAnti_K hΛ hμ hbk h2) V) hΛ
      exact hleft.trans hright

/-- As the contractor supply pool `K → ∞`, `optProfitOQuad V Λ K μ_o` tends to `V * Λ`. -/
theorem optProfitOQuad_tendsto_atTop {V Λ μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optProfitOQuad V Λ K μ_o) atTop (nhds (V * Λ)) := by
  have hbar := barK_pos hV hΛ hμ
  have hlim : Tendsto (fun K ↦ Λ * (V - barCo Λ K μ_o)) atTop (nhds (Λ * (V - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (barCo_tendsto_zero_atTop hΛ hμ))
  rw [sub_zero, mul_comm Λ V] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (barK V Λ μ_o)] with K hK
  exact (optProfitOQuad_eq_of_ge hV hΛ (hbar.trans_le hK) hμ hK).symm

/-- As the contractor supply pool `K → 0⁺`, `optProfitOQuad V Λ K μ_o` tends to `0`. -/
theorem optProfitOQuad_tendsto_zero_nhdsGT_zero {V Λ μ_o : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hμ : 0 < μ_o) :
    Tendsto (fun K ↦ optProfitOQuad V Λ K μ_o) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let c := μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 4 / (4 * Λ ^ 2)
  have hlim : Tendsto (fun K ↦ K * c) (nhdsWithin 0 (Ioi 0)) (nhds (0 * c)) :=
    (continuousWithinAt_id (s := Ioi (0 : ℝ))).tendsto.mul_const c
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (barK_pos hV hΛ hμ)] with K hK
  rw [optProfitOQuad_eq_of_le hV hΛ hK.1 hμ hK.2.le]; dsimp [c]; ring

/-! ### Exact Uniform-Reservation System O Model -/

private lemma feasibleProfitsO_bddAbove {V Λ K μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) :
    BddAbove (feasibleProfitsO V Λ K μ_o) := by
  refine ⟨V * Λ, ?_⟩
  rintro π hm
  obtain ⟨_, w, _, l, _, hf, rfl⟩ := mem_feasibleProfitsO_iff.mp hm
  rw [profitO_def]
  rcases isFeasibleO_iff.mp hf with ⟨hw, _, hl, hW, ha, _⟩ | ⟨_, hl0, _, _, _⟩
  · linarith [single_channel_rev_le hV hΛ (hW ▸ leadTime_pos hl) ha,
      mul_nonneg (ha ▸ arrivalRateS_nonneg hΛ) hw]
  · rw [hl0]; simp [mul_nonneg hV hΛ]

/-- When `optStaffO ≤ K`, the closed-form System O solution is feasible in the exact uniform
reservation model `IsFeasibleO`. -/
theorem isFeasibleO_opt_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    IsFeasibleO V Λ K μ_o (optPriceO V Λ K μ_o) (optWageO V Λ K μ_o)
      (optStaffO V Λ K μ_o) (optLamO V Λ K μ_o) (optWaitO V Λ K μ_o) :=
  (isFeasibleOQuad_opt hV hΛ hK hμ).to_isFeasibleO_of_le hK hstaff

/-- When `optStaffO ≤ K`, `optProfitO` coincides with `optProfitOQuad`. -/
theorem optProfitO_eq_optProfitOQuad_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    optProfitO V Λ K μ_o = optProfitOQuad V Λ K μ_o := by
  refine le_antisymm (optProfitO_le_optProfitOQuad hV.le hΛ.le hK) ?_
  rw [optProfitOQuad_eq hV hΛ hK hμ, optProfitO_def]
  exact le_csSup (feasibleProfitsO_bddAbove hV.le hΛ.le)
    ⟨optPriceO V Λ K μ_o, optWageO V Λ K μ_o, optStaffO V Λ K μ_o, optLamO V Λ K μ_o,
      optWaitO V Λ K μ_o, isFeasibleO_opt_of_le hV hΛ hK hμ hstaff,
      (profitO_opt hV hΛ hK hμ).symm⟩

/-- Proposition `O-only` for the exact uniform-reservation model `IsFeasibleO` when
`optStaffO ≤ K`. -/
theorem optProfitO_eq_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    optProfitO V Λ K μ_o = optProfitOFormula V Λ K μ_o :=
  (optProfitO_eq_optProfitOQuad_of_le hV hΛ hK hμ hstaff).trans (optProfitOQuad_eq hV hΛ hK hμ)

/-- Sufficient condition for `optStaffO ≤ K` when `barK V Λ μ_o ≤ K`. -/
theorem optStaffO_le_of_ge {V Λ K μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμ : 0 < μ_o)
    (hge : barK V Λ μ_o ≤ K) (hcond : μ_o * (barLo Λ K μ_o) ^ 2 ≤ 2 * Λ) :
    optStaffO V Λ K μ_o ≤ K := by
  rw [optStaffO_eq_of_ge hge]
  let a := barLo Λ K μ_o
  have ha := barLo_pos hΛ hK hμ
  have haeq : 2 * Λ ^ 2 * (1 + a) = K * μ_o ^ 2 * a ^ 3 := by
    have h1 := barLo_eq hΛ hK hμ
    rw [div_eq_div_iff (by linarith) (mul_pos hK (sq_pos_of_pos hμ)).ne'] at h1
    linarith
  rw [div_le_iff₀ (mul_pos hμ ha)]
  refine le_of_mul_le_mul_right ?_ (mul_pos two_pos hΛ)
  calc Λ * (1 + a) * (2 * Λ) = 2 * Λ ^ 2 * (1 + a) := by ring
    _ = K * (μ_o * a) * (μ_o * a ^ 2) := by rw [haeq]; ring
    _ ≤ K * (μ_o * a) * (2 * Λ) :=
        mul_le_mul_of_nonneg_left hcond (mul_nonneg hK.le (mul_nonneg hμ.le ha.le))

/-- Sufficient condition for `optStaffO ≤ K` when `K ≤ barK V Λ μ_o`. -/
theorem optStaffO_le_of_le {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) (hle : K ≤ barK V Λ μ_o)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    optStaffO V Λ K μ_o ≤ K := by
  rw [optStaffO_eq_of_le hV hΛ hμ hle, barK_def]
  have hs := sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)
  have hs1 : 0 < Real.sqrt (V * Λ + 1) := by linarith
  have heq : K * Λ * Real.sqrt (V * Λ + 1) /
      (2 * Λ ^ 2 * Real.sqrt (V * Λ + 1) / (μ_o ^ 2 * (Real.sqrt (V * Λ + 1) - 1) ^ 3) *
        μ_o * (Real.sqrt (V * Λ + 1) - 1)) =
      K * (μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 / (2 * Λ)) := by field_simp
  rw [heq]
  exact mul_le_of_le_one_right hK.le ((div_le_one (mul_pos two_pos hΛ)).mpr hcond)

/-- Exact System O optimal profit `optProfitO` is strictly positive for all positive
parameters. -/
theorem optProfitO_pos {V Λ K μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμ : 0 < μ_o) : 0 < optProfitO V Λ K μ_o := by
  let u := min (min (μ_o / 2) (min Λ 1))
    (min (Real.sqrt K) (min (V * Λ * μ_o / 4) (V * K / 4)))
  have hu_pos : 0 < u := by positivity
  have hu_mu : u ≤ μ_o / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hu_Λ : u ^ 3 ≤ Λ := by
    have hle : u ≤ Λ := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h1 : u ≤ 1 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    nlinarith [sq_nonneg u]
  have hu_K : u ^ 2 ≤ K := by
    have hsq : u ≤ Real.sqrt K := le_trans (min_le_right _ _) (min_le_left _ _)
    exact (pow_le_pow_left₀ hu_pos.le hsq 2).trans_eq (Real.sq_sqrt hK.le)
  have hu_VL : u ≤ V * Λ * μ_o / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hu_VK : u ≤ V * K / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  let k₀ := u ^ 2; let l₀ := u ^ 3; let W₀ := leadTime k₀ μ_o l₀
  let p₀ := V - l₀ * W₀ / Λ; let w₀ := k₀ ^ 2 / (l₀ * K)
  have hl_pos : 0 < l₀ := pow_pos hu_pos 3
  have hl_lt : l₀ < k₀ * μ_o := by
    rw [← sub_pos, show k₀ * μ_o - l₀ = u ^ 2 * (μ_o - u) from by dsimp [k₀, l₀]; ring]
    exact mul_pos (sq_pos_of_pos hu_pos) (by linarith)
  have hW_pos : 0 < W₀ := leadTime_pos hl_lt
  have hfeasQ : IsFeasibleOQuad V Λ K μ_o p₀ w₀ k₀ l₀ W₀ := by
    rw [isFeasibleOQuad_iff]; left
    have harr : l₀ = arrivalRateS V Λ p₀ W₀ := by
      rw [arrivalRateS_eq_of_pos hW_pos,
        show (V - p₀) / W₀ = l₀ / Λ from by dsimp [p₀]; field_simp; ring,
        min_eq_left ((div_le_one hΛ).mpr hu_Λ), max_eq_right (div_nonneg hl_pos.le hΛ.le)]
      field_simp
    exact ⟨by dsimp [w₀]; positivity, by dsimp [k₀]; positivity, hl_lt, rfl, harr,
      by dsimp [w₀]; field_simp⟩
  have hlW : l₀ * W₀ = u / (μ_o - u) := by
    dsimp [W₀, l₀, k₀]; rw [leadTime_def]
    rw [show u ^ 2 * μ_o - u ^ 3 = u ^ 2 * (μ_o - u) from by ring]; field_simp
  have hlW_le : l₀ * W₀ / Λ ≤ V / 2 := by
    rw [hlW, div_div, div_le_div_iff₀ (mul_pos (by linarith) hΛ) two_pos]
    nlinarith [show μ_o / 2 ≤ μ_o - u by linarith]
  have hw₀_le : w₀ ≤ V / 4 := by
    dsimp [w₀, k₀, l₀]
    rw [show (u ^ 2) ^ 2 / (u ^ 3 * K) = u / K from by field_simp,
      div_le_div_iff₀ hK (by norm_num)]
    linarith
  have hprof_pos : 0 < profitO p₀ w₀ l₀ := by
    rw [profitO_def]
    have hp_ge : V / 2 ≤ p₀ := by dsimp [p₀]; linarith
    have hdiff : V / 4 ≤ p₀ - w₀ := by linarith
    calc 0 < l₀ * (V / 4) := mul_pos hl_pos (div_pos hV (by norm_num))
      _ ≤ l₀ * (p₀ - w₀) := mul_le_mul_of_nonneg_left hdiff hl_pos.le
      _ = p₀ * l₀ - l₀ * w₀ := by ring
  rw [optProfitO_def]
  exact hprof_pos.trans_le (le_csSup (feasibleProfitsO_bddAbove hV.le hΛ.le)
    ⟨p₀, w₀, k₀, l₀, W₀, hfeasQ.to_isFeasibleO_of_le hK hu_K, rfl⟩)

/-- Exact System O optimal profit `optProfitO` is monotone nondecreasing in `K`. -/
theorem optProfitO_mono_K {V Λ μ_o K₁ K₂ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    optProfitO V Λ K₁ μ_o ≤ optProfitO V Λ K₂ μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK
  rw [optProfitO_def, optProfitO_def]
  refine csSup_le (feasibleProfitsO_nonempty V Λ K₁ μ_o) ?_
  rintro π hm
  obtain ⟨p_o, w_o, k_o, lam_o, W_o, hfeas, rfl⟩ := mem_feasibleProfitsO_iff.mp hm
  rcases isFeasibleO_iff.mp hfeas with ⟨hw, hk, hlamk, hW, hlam, heq⟩ | hshut
  · obtain ⟨hlam_pos, hsq, _, _, _⟩ := contractor_quad_cost hK₁ hw hk heq
    have hk_le_K₂ : k_o ≤ K₂ := le_trans (by
      calc k_o = K₁ * unifProb {r | r ≤ lam_o * w_o / k_o} := heq
        _ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left (unifProb_le_one _) hK₁.le
        _ = K₁ := mul_one K₁) hK
    let w_o' := k_o ^ 2 / (lam_o * K₂)
    have heq₂ : k_o = K₂ * unifProb {r | r ≤ lam_o * w_o' / k_o} := by
      change k_o = K₂ * unifProb (Iic _)
      rw [show lam_o * w_o' / k_o = k_o / K₂ from by dsimp [w_o']; field_simp,
        unifProb_Iic, min_eq_left ((div_le_one hK₂).mpr hk_le_K₂),
        max_eq_right (div_nonneg hk.le hK₂.le)]
      field_simp
    have hprof_le : profitO p_o w_o lam_o ≤ profitO p_o w_o' lam_o := by
      rw [profitO_def, profitO_def,
        show lam_o * w_o' = k_o ^ 2 / K₂ from by dsimp [w_o']; field_simp]
      linarith [(div_le_div_of_nonneg_left (sq_nonneg k_o) hK₁ hK).trans hsq]
    exact hprof_le.trans (le_csSup (feasibleProfitsO_bddAbove hV hΛ)
      ⟨p_o, w_o', k_o, lam_o, W_o,
        isFeasibleO_iff.mpr (Or.inl ⟨by dsimp [w_o']; positivity, hk, hlamk, hW, hlam, heq₂⟩),
        rfl⟩)
  · exact le_csSup (feasibleProfitsO_bddAbove hV hΛ)
      ⟨p_o, w_o, k_o, lam_o, W_o, isFeasibleO_iff.mpr (Or.inr hshut), rfl⟩

end Papers.arxiv_2411_06793
