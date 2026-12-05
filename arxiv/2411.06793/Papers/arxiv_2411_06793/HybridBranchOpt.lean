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

public import Papers.arxiv_2411_06793.HybridReduction

/-!
# Hybrid Branch Reduction (`W_s` Elimination) and Maximizer Structure

Formalizes elimination of the employee lead time `W_s` (`lem-solve-Ws`) and the structural
characterization of global hybrid maximizers strictly outperforming both single-channel systems
from Online Appendix Section EC-1 of Lu, Weng, and Xiao (*Service Deployment in the On-Demand
Economy: Employees, Contractors, or Both?*, `arXiv:2411.06793v1`) under standard Lean axioms.

## Main declarations

- `waitSOl`, `waitSSl`, `waitSwitch`, `lamOMax`: branch lead times, switching threshold, and
  upper arrival bound on the contractor-longer (`ol`) and employee-longer (`sl`) branches.
- `InRegionR1`, `InRegionR2`, `piOlObj`, `piSlObj`, `piH2`, `optProfitHQuad_eq_max_piH2`:
  elimination of `W_s` reducing `optProfitHQuad` to `max pi^S (max pi^O piH2)`.
- `maximizer_structure_of_gt_single`: any global `IsFeasibleHQuad` maximizer strictly beating
  both single-channel optima satisfies `lam_s = Λ - lam_o`, `W_s ≠ W_o`, and the exact branch
  lead-time and pricing formulas.

## Source correspondence

- Online Appendix Section EC-1 (`lem-solve-Ws`, `pilaWo`, `eq-price-ol`, `eq-price-sl`,
  `main.tex` lines 2009–2023 and 2634–2756) of `arXiv:2411.06793`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Set

/-! ### Section 4: Elimination of `W_s` and Maximizer Structure -/

/-- Optimal employee lead time on the branch where contractors have a longer lead time. -/
def waitSOl (Λ w_s μ_s lam_o : ℝ) : ℝ :=
  Real.sqrt (Λ * w_s / (μ_s * (Λ + lam_o) * (Λ - lam_o)))
/-- Unfolding lemma for `waitSOl`. -/
theorem waitSOl_def (Λ w_s μ_s lam_o : ℝ) :
    waitSOl Λ w_s μ_s lam_o = Real.sqrt (Λ * w_s / (μ_s * (Λ + lam_o) * (Λ - lam_o))) := by rfl

/-- Optimal employee lead time on the branch where employees have a longer lead time. -/
def waitSSl (Λ w_s μ_s lam_o : ℝ) : ℝ := (Λ - lam_o)⁻¹ * Real.sqrt (Λ * w_s / μ_s)
/-- Unfolding lemma for `waitSSl`. -/
theorem waitSSl_def (Λ w μ l : ℝ) :
    waitSSl Λ w μ l = (Λ - l)⁻¹ * Real.sqrt (Λ * w / μ) := by rfl

/-- Switching lead-time threshold separating the `ol` and `sl` full-coverage branches. -/
def waitSwitch (Λ w_s μ_s lam_o : ℝ) : ℝ :=
  lam_o⁻¹ * (Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) -
    Real.sqrt (Λ * w_s / μ_s))
/-- Unfolding lemma for `waitSwitch`. -/
theorem waitSwitch_def (Λ w_s μ_s lam_o : ℝ) : waitSwitch Λ w_s μ_s lam_o =
    lam_o⁻¹ * (Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) -
      Real.sqrt (Λ * w_s / μ_s)) := by rfl

/-- Upper bound on `lam_o` for the `ol` full-coverage branch. -/
def lamOMax (V Λ w_s μ_s : ℝ) : ℝ :=
  Real.sqrt (Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2)
/-- Unfolding lemma for `lamOMax`. -/
theorem lamOMax_def (V Λ w_s μ_s : ℝ) :
    lamOMax V Λ w_s μ_s = Real.sqrt (Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2) := by rfl

/-- Active `(lam_o, W_o)` region for the `ol` (contractor-longer) full-coverage branch. -/
def InRegionR1 (V Λ w_s μ_s lam_o W_o : ℝ) : Prop :=
  0 < lam_o ∧ lam_o ≤ lamOMax V Λ w_s μ_s ∧ max (waitSOl Λ w_s μ_s lam_o)
    (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))) ≤ W_o
/-- Unfolding characterization of `InRegionR1`. -/
@[simp] theorem inRegionR1_iff {V Λ w_s μ_s lam_o W_o : ℝ} :
    InRegionR1 V Λ w_s μ_s lam_o W_o ↔ 0 < lam_o ∧ lam_o ≤ lamOMax V Λ w_s μ_s ∧
      max (waitSOl Λ w_s μ_s lam_o)
        (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))) ≤ W_o := .rfl

/-- Active `(lam_o, W_o)` region for the `sl` (employee-longer) full-coverage branch. -/
def InRegionR2 (V Λ w_s μ_s lam_o W_o : ℝ) : Prop :=
  0 < lam_o ∧ lam_o < Λ ∧ 0 < W_o ∧
    W_o ≤ min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))
/-- Unfolding characterization of `InRegionR2`. -/
@[simp] theorem inRegionR2_iff {V Λ w_s μ_s lam_o W_o : ℝ} :
    InRegionR2 V Λ w_s μ_s lam_o W_o ↔ 0 < lam_o ∧ lam_o < Λ ∧ 0 < W_o ∧
      W_o ≤ min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) := .rfl

/-- Two-variable objective on the `ol` branch (`lam_s = Λ - lam_o`, `W_s = waitSOl`). -/
def piOlObj (V Λ K w_s μ_s μ_o lam_o W_o : ℝ) : ℝ :=
  profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) (waitSOl Λ w_s μ_s lam_o) lam_o W_o
/-- Unfolding lemma for `piOlObj`. -/
theorem piOlObj_def (V Λ K w_s μ_s μ_o lam_o W_o : ℝ) : piOlObj V Λ K w_s μ_s μ_o lam_o W_o =
    profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) (waitSOl Λ w_s μ_s lam_o) lam_o W_o := by rfl

/-- Two-variable objective on the `sl` branch (`lam_s = Λ - lam_o`, `W_s = waitSSl`). -/
def piSlObj (V Λ K w_s μ_s μ_o lam_o W_o : ℝ) : ℝ :=
  profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) (waitSSl Λ w_s μ_s lam_o) lam_o W_o
/-- Unfolding lemma for `piSlObj`. -/
theorem piSlObj_def (V Λ K w_s μ_s μ_o lam_o W_o : ℝ) : piSlObj V Λ K w_s μ_s μ_o lam_o W_o =
    profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) (waitSSl Λ w_s μ_s lam_o) lam_o W_o := by rfl

/-- Supremum of the two-variable reduced hybrid problem over `InRegionR1` and `InRegionR2`. -/
def piH2 (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  max (sSup {π | ∃ lo wo, InRegionR1 V Λ w_s μ_s lo wo ∧ π = piOlObj V Λ K w_s μ_s μ_o lo wo})
      (sSup {π | ∃ lo wo, InRegionR2 V Λ w_s μ_s lo wo ∧ π = piSlObj V Λ K w_s μ_s μ_o lo wo})
/-- Unfolding lemma for `piH2`. -/
theorem piH2_def (V Λ K w_s μ_s μ_o : ℝ) : piH2 V Λ K w_s μ_s μ_o =
    max (sSup {π | ∃ lo wo, InRegionR1 V Λ w_s μ_s lo wo ∧ π = piOlObj V Λ K w_s μ_s μ_o lo wo})
        (sSup {π | ∃ lo wo, InRegionR2 V Λ w_s μ_s lo wo ∧
          π = piSlObj V Λ K w_s μ_s μ_o lo wo}) := by rfl

/-- Positivity and upper bound `0 < lamOMax < Λ` above `barCs`. -/
theorem lamOMax_pos_and_lt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hV : barCs Λ w_s μ_s < V) : 0 < lamOMax V Λ w_s μ_s ∧ lamOMax V Λ w_s μ_s < Λ := by
  obtain ⟨_, ha_pos, hC⟩ := v_sub_ws_div_gt hΛ hw hμs hV
  have hden : 0 < V * μ_s - w_s := (div_pos_iff_of_pos_right (mul_pos two_pos hμs)).mp ha_pos
  have hrad : 0 < Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hden)]
    have := mul_lt_mul_of_pos_right hC (mul_pos hΛ (sq_pos_of_pos hμs))
    linarith [show 4 * w_s / μ_s * (Λ * μ_s ^ 2) = 4 * Λ * w_s * μ_s by field_simp,
      show Λ * (V - w_s / μ_s) ^ 2 * (Λ * μ_s ^ 2) = Λ ^ 2 * (V * μ_s - w_s) ^ 2 by field_simp]
  rw [lamOMax_def]
  have hsub_lt : Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2 < Λ ^ 2 := by
    linarith [show 0 < 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2 by positivity]
  exact ⟨Real.sqrt_pos.mpr hrad,
    (Real.sqrt_lt_sqrt hrad.le hsub_lt).trans_eq (Real.sqrt_sq hΛ.le)⟩

/-- Positivity of `waitSOl` for `0 < lam_o < Λ`. -/
theorem waitSOl_pos {Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) : 0 < waitSOl Λ w_s μ_s lam_o := by
  rw [waitSOl_def]; exact Real.sqrt_pos.mpr (div_pos (mul_pos hΛ hw)
    (mul_pos (mul_pos hμs (by linarith)) (by linarith)))

/-- Positivity of `waitSSl` for `lam_o < Λ`. -/
theorem waitSSl_pos {Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hloΛ : lam_o < Λ) : 0 < waitSSl Λ w_s μ_s lam_o := by
  have : 0 < Λ - lam_o := sub_pos.mpr hloΛ; rw [waitSSl_def]; positivity

private lemma sqrt_scale_ws {Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s) :
    Λ * Real.sqrt (w_s / (Λ * μ_s)) = Real.sqrt (Λ * w_s / μ_s) :=
  (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp)

private lemma sl_opt_eval {Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hloΛ : lam_o < Λ) : let w₂ := waitSSl Λ w_s μ_s lam_o
    w_s / μ_s = ((Λ - lam_o) ^ 2 / Λ) * w₂ ^ 2 ∧
    ((Λ - lam_o) ^ 2 / Λ * w₂ + (w_s / μ_s) / w₂) =
      (Λ - lam_o) * (barCs Λ w_s μ_s - w_s / μ_s) := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hw₂ := waitSSl_pos hΛ hw hμs hloΛ
  have hd2 : w_s / μ_s = ((Λ - lam_o) ^ 2 / Λ) * (waitSSl Λ w_s μ_s lam_o) ^ 2 := by
    rw [waitSSl_def, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have h2 : (Λ - lam_o) ^ 2 / Λ * waitSSl Λ w_s μ_s lam_o =
      (Λ - lam_o) * Real.sqrt (w_s / (Λ * μ_s)) := (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, mul_pow, waitSSl_def, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp)
  exact ⟨hd2, by rw [barCs_def]; linarith [show (w_s / μ_s) / waitSSl Λ w_s μ_s lam_o =
    (Λ - lam_o) ^ 2 / Λ * waitSSl Λ w_s μ_s lam_o from by rw [hd2]; field_simp]⟩

private lemma ol_sl_opt_eval {Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) :
    let w₀ := waitSOl Λ w_s μ_s lam_o; let w₂ := waitSSl Λ w_s μ_s lam_o
    w_s / μ_s = ((Λ + lam_o) * (Λ - lam_o) / Λ) * w₀ ^ 2 ∧
    w_s / μ_s = ((Λ - lam_o) ^ 2 / Λ) * w₂ ^ 2 ∧
    ((Λ + lam_o) * (Λ - lam_o) / Λ * w₀ + (w_s / μ_s) / w₀) =
      2 * Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) ∧
    ((Λ - lam_o) ^ 2 / Λ * w₂ + (w_s / μ_s) / w₂) =
      (Λ - lam_o) * (barCs Λ w_s μ_s - w_s / μ_s) := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hw₀ := waitSOl_pos hΛ hw hμs hlo0 hloΛ; obtain ⟨hd2, hev2⟩ := sl_opt_eval hΛ hw hμs hloΛ
  have hd1 : w_s / μ_s = ((Λ + lam_o) * (Λ - lam_o) / Λ) * (waitSOl Λ w_s μ_s lam_o) ^ 2 := by
    rw [waitSOl_def, Real.sq_sqrt (by positivity)]; field_simp
  have h1 : (Λ + lam_o) * (Λ - lam_o) / Λ * waitSOl Λ w_s μ_s lam_o =
      Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, waitSOl_def, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; field_simp)
  exact ⟨hd1, hd2, by linarith [show (w_s / μ_s) / waitSOl Λ w_s μ_s lam_o =
    (Λ + lam_o) * (Λ - lam_o) / Λ * waitSOl Λ w_s μ_s lam_o from by rw [hd1]; field_simp], hev2⟩

/-- Closed-form evaluation of `piOlObj` when `waitSOl ≤ W_o`. -/
theorem piOlObj_eq {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) (hW : waitSOl Λ w_s μ_s lam_o ≤ W_o) :
    piOlObj V Λ K w_s μ_s μ_o lam_o W_o =
      lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 + (Λ - lam_o) *
        (V - w_s / μ_s) - 2 * Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) := by
  have hev := (ol_sl_opt_eval hΛ hw hμs hlo0 hloΛ).2.2.1
  have := (waitSOl_pos hΛ hw hμs hlo0 hloΛ).ne'
  rw [piOlObj_def, profitHReduced_def, min_eq_right hW]
  have hid : V * (Λ - lam_o + lam_o) - ((Λ - lam_o) ^ 2 * waitSOl Λ w_s μ_s lam_o +
      2 * (Λ - lam_o) * lam_o * waitSOl Λ w_s μ_s lam_o + lam_o ^ 2 * W_o) / Λ -
      w_s / μ_s * ((waitSOl Λ w_s μ_s lam_o)⁻¹ + (Λ - lam_o)) =
      lam_o * (V - lam_o * W_o / Λ) + (Λ - lam_o) * (V - w_s / μ_s) -
        ((Λ + lam_o) * (Λ - lam_o) / Λ * waitSOl Λ w_s μ_s lam_o +
          (w_s / μ_s) / waitSOl Λ w_s μ_s lam_o) := by
    rw [div_eq_mul_inv (w_s / μ_s)]; field_simp; ring
  linarith

/-- Closed-form evaluation of `piSlObj` when `W_o ≤ waitSSl`. -/
theorem piSlObj_eq {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hloΛ : lam_o < Λ) (hW : W_o ≤ waitSSl Λ w_s μ_s lam_o) :
    piSlObj V Λ K w_s μ_s μ_o lam_o W_o =
      lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 +
        (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ) := by
  have hev := (sl_opt_eval hΛ hw hμs hloΛ).2; have := (waitSSl_pos hΛ hw hμs hloΛ).ne'
  rw [piSlObj_def, profitHReduced_def, min_eq_left hW]; linarith [
    show V * (Λ - lam_o + lam_o) - ((Λ - lam_o) ^ 2 * waitSSl Λ w_s μ_s lam_o +
      2 * (Λ - lam_o) * lam_o * W_o + lam_o ^ 2 * W_o) / Λ -
      w_s / μ_s * ((waitSSl Λ w_s μ_s lam_o)⁻¹ + (Λ - lam_o)) =
      lam_o * (V - lam_o * W_o / Λ) + (Λ - lam_o) * (V - w_s / μ_s - 2 * lam_o * W_o / Λ) -
        ((Λ - lam_o) ^ 2 / Λ * waitSSl Λ w_s μ_s lam_o + (w_s / μ_s) / waitSSl Λ w_s μ_s lam_o)
      from by rw [div_eq_mul_inv (w_s / μ_s)]; field_simp; ring]

/-- Difference between the `ol` and `sl` branch employee payoffs in terms of `W_o - waitSwitch`. -/
theorem ol_minus_sl_formula {V Λ w_s μ_s lam_o W_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) :
    ((Λ - lam_o) * (V - w_s / μ_s) -
        2 * Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s))) -
        (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ) =
      2 * (Λ - lam_o) * lam_o / Λ * (W_o - waitSwitch Λ w_s μ_s lam_o) := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hs1 : (Λ - lam_o) * Real.sqrt (w_s / (Λ * μ_s)) =
      (Λ - lam_o) / Λ * Real.sqrt (Λ * w_s / μ_s) := by rw [← sqrt_scale_ws hΛ hw hμs]; field_simp
  have hs2 : Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) =
      (Λ - lam_o) / Λ * Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp)
  rw [barCs_def, waitSwitch_def, hs2, show (Λ - lam_o) * (V - (w_s / μ_s +
      2 * Real.sqrt (w_s / (Λ * μ_s))) - 2 * lam_o * W_o / Λ) =
      (Λ - lam_o) * (V - w_s / μ_s - 2 * lam_o * W_o / Λ) -
        2 * ((Λ - lam_o) * Real.sqrt (w_s / (Λ * μ_s))) by ring, hs1]; field_simp; ring

private lemma wait_coeff_split (Λ lam_o W : ℝ) : (Λ + lam_o) * (Λ - lam_o) / Λ * W =
    (Λ - lam_o) ^ 2 / Λ * W + (Λ - lam_o) * (2 * lam_o * W / Λ) := by ring

private lemma wait_quad_opt {c d w₀ W : ℝ} (hW : 0 < W) (hd : d = c * w₀ ^ 2) (hw₀ : 0 < w₀) :
    (c * W + d / W) - (c * w₀ + d / w₀) = c * (W - w₀) ^ 2 / W := by
  have := hw₀.ne'; rw [hd]; field_simp; ring

private lemma wait_quad_mono {c d w₀ W₁ W₂ : ℝ} (hc : 0 < c) (h1 : 0 < W₁) (h2 : 0 < W₂)
    (h12 : W₁ ≤ W₂) (hprod : W₁ * W₂ ≤ w₀ ^ 2) (hd : d = c * w₀ ^ 2) :
    c * W₂ + d / W₂ ≤ c * W₁ + d / W₁ := by
  have hdiff : (c * W₁ + d / W₁) - (c * W₂ + d / W₂) =
      c * (W₂ - W₁) * (w₀ ^ 2 - W₁ * W₂) / (W₁ * W₂) := by rw [hd]; field_simp; ring
  linarith [div_nonneg (mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h12))
    (sub_nonneg.mpr hprod)) (mul_pos h1 h2).le]

/-- Strict ordering `waitSOl < waitSwitch < waitSSl` for `0 < lam_o < Λ`. -/
theorem waitSOl_lt_waitSwitch_lt_waitSSl {Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) :
    waitSOl Λ w_s μ_s lam_o < waitSwitch Λ w_s μ_s lam_o ∧
      waitSwitch Λ w_s μ_s lam_o < waitSSl Λ w_s μ_s lam_o := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hw₀ := waitSOl_pos hΛ hw hμs hlo0 hloΛ; have hw₂ := waitSSl_pos hΛ hw hμs hloΛ
  obtain ⟨hd1, hd2, hev1, hev2⟩ := ol_sl_opt_eval hΛ hw hμs hlo0 hloΛ
  have hdiff := ol_minus_sl_formula (V := barCs Λ w_s μ_s) (W_o := waitSOl Λ w_s μ_s lam_o)
    hΛ hw hμs hlo0 hloΛ
  have hdiff2 := ol_minus_sl_formula (V := barCs Λ w_s μ_s) (W_o := waitSSl Λ w_s μ_s lam_o)
    hΛ hw hμs hlo0 hloΛ
  have hne : waitSOl Λ w_s μ_s lam_o ≠ waitSSl Λ w_s μ_s lam_o := fun h ↦ by
    have hsq : (waitSOl Λ w_s μ_s lam_o) ^ 2 = (waitSSl Λ w_s μ_s lam_o) ^ 2 := by rw [h]
    rw [waitSOl_def, waitSSl_def, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)] at hsq; field_simp at hsq; nlinarith [mul_pos hΛ hw]
  have hq1 : 0 < (Λ + lam_o) * (Λ - lam_o) / Λ *
      (waitSSl Λ w_s μ_s lam_o - waitSOl Λ w_s μ_s lam_o) ^ 2 / waitSSl Λ w_s μ_s lam_o := by
    have := sub_ne_zero.mpr hne.symm; positivity
  have hq2 : 0 < (Λ - lam_o) ^ 2 / Λ *
      (waitSOl Λ w_s μ_s lam_o - waitSSl Λ w_s μ_s lam_o) ^ 2 / waitSOl Λ w_s μ_s lam_o := by
    have := sub_ne_zero.mpr hne; positivity
  have h1 := wait_quad_opt hw₂ hd1 hw₀; have h2 := wait_quad_opt hw₀ hd2 hw₂
  have hl1 := wait_coeff_split Λ lam_o (waitSOl Λ w_s μ_s lam_o)
  have hl2 := wait_coeff_split Λ lam_o (waitSSl Λ w_s μ_s lam_o)
  have hc : 0 < 2 * (Λ - lam_o) * lam_o / Λ := (by positivity); exact ⟨by nlinarith, by nlinarith⟩

private lemma waitSOl_le_a_iff {V Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hV : barCs Λ w_s μ_s < V) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) :
    waitSOl Λ w_s μ_s lam_o ≤ (V * μ_s - w_s) / (2 * μ_s) ↔ lam_o ≤ lamOMax V Λ w_s μ_s := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have ha := (v_sub_ws_div_gt hΛ hw hμs hV).2.1
  have hden : 0 < V * μ_s - w_s := (div_pos_iff_of_pos_right (mul_pos two_pos hμs)).mp ha
  have hrad_nn : 0 ≤ Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2 := by
    have h := (lamOMax_pos_and_lt hΛ hw hμs hV).1; rw [lamOMax_def, Real.sqrt_pos] at h; exact h.le
  rw [waitSOl_def, lamOMax_def, Real.sqrt_le_iff, Real.le_sqrt hlo0.le hrad_nn]
  simp only [ha.le, true_and]
  rw [div_le_iff₀ (by positivity : 0 < μ_s * (Λ + lam_o) * (Λ - lam_o)),
    show ((V * μ_s - w_s) / (2 * μ_s)) ^ 2 * (μ_s * (Λ + lam_o) * (Λ - lam_o)) =
      (V * μ_s - w_s) ^ 2 * (Λ ^ 2 - lam_o ^ 2) / (4 * μ_s) from by field_simp; ring,
    le_div_iff₀ (by positivity), le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (sq_pos_of_pos hden)]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- When `waitSwitch < Λ * (V - barCs) / (2 * lam_o)`, `lam_o < lamOMax V Λ w_s μ_s`. -/
theorem lam_o_lt_lamOMax_of_waitSwitch_lt {V Λ w_s μ_s lam_o : ℝ} (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hV : barCs Λ w_s μ_s < V) (hlo0 : 0 < lam_o)
    (hloΛ : lam_o < Λ)
    (hlt : waitSwitch Λ w_s μ_s lam_o < Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) :
    lam_o < lamOMax V Λ w_s μ_s := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hden : 0 < V * μ_s - w_s :=
    (div_pos_iff_of_pos_right (mul_pos two_pos hμs)).mp (v_sub_ws_div_gt hΛ hw hμs hV).2.1
  have hmul : 2 * Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) <
      Λ * (V - w_s / μ_s) := by
    have h1 := mul_lt_mul_of_pos_left hlt (mul_pos two_pos hlo0)
    rw [waitSwitch_def, barCs_def] at h1
    linarith [sqrt_scale_ws hΛ hw hμs, show 2 * lam_o * (lam_o⁻¹ *
        (Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) - Real.sqrt (Λ * w_s / μ_s))) =
        2 * Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) -
          2 * Real.sqrt (Λ * w_s / μ_s) from by field_simp,
      show 2 * lam_o * (Λ * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) / (2 * lam_o)) =
        Λ * (V - w_s / μ_s) - 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) from by field_simp; ring]
  have hsq : (2 * Real.sqrt (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o)))) ^ 2 <
      (Λ * (V - w_s / μ_s)) ^ 2 := pow_lt_pow_left₀ hmul (by positivity) (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hrad : lam_o ^ 2 < Λ ^ 2 - 4 * Λ * w_s * μ_s / (V * μ_s - w_s) ^ 2 := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (sq_pos_of_pos hden)]
    have h1 := mul_lt_mul_of_pos_right hsq (mul_pos (sq_pos_of_pos hμs) hsub)
    have hl : 2 ^ 2 * (Λ * w_s * (Λ + lam_o) / (μ_s * (Λ - lam_o))) * (μ_s ^ 2 * (Λ - lam_o)) =
        4 * Λ * w_s * μ_s * (Λ + lam_o) := by field_simp; ring
    have hr : (Λ * (V - w_s / μ_s)) ^ 2 * (μ_s ^ 2 * (Λ - lam_o)) =
        Λ ^ 2 * (V * μ_s - w_s) ^ 2 * (Λ - lam_o) := by field_simp
    have hkey := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (show Λ ^ 2 < (Λ + lam_o) ^ 2
      by nlinarith) hsub) (sq_pos_of_pos hden)
    exact lt_of_mul_lt_mul_right (by linarith [show (Λ ^ 2 - lam_o ^ 2) * (V * μ_s - w_s) ^ 2 *
      (Λ + lam_o) = (Λ + lam_o) ^ 2 * (Λ - lam_o) * (V * μ_s - w_s) ^ 2 by ring]) hadd.le
  rw [lamOMax_def]
  exact (Real.sqrt_sq hlo0.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hrad)

/-- Embeds any point of `InRegionR1` into `InRegionD3` at `W_s = waitSOl`. -/
theorem r1_to_d3 {V Λ w_s μ_s lam_o W_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hV : barCs Λ w_s μ_s < V) (hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o) :
    InRegionD3 V Λ w_s μ_s (waitSOl Λ w_s μ_s lam_o) lam_o W_o := by
  obtain ⟨h0, hm, hWo⟩ := inRegionR1_iff.mp hR1
  have hΛl := hm.trans_lt (lamOMax_pos_and_lt hΛ hw hμs hV).2
  exact inRegionD3_iff.mpr ⟨h0, hΛl, waitSOl_pos hΛ hw hμs h0 hΛl, (le_max_left _ _).trans hWo,
    (waitSOl_le_a_iff hΛ hw hμs hV h0 hΛl).mpr hm⟩

/-- Embeds any point of `InRegionR2` into `InRegionD6` at `W_s = waitSSl`. -/
theorem r2_to_d6 {V Λ w_s μ_s lam_o W_o : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hR2 : InRegionR2 V Λ w_s μ_s lam_o W_o) :
    InRegionD6 V Λ w_s μ_s (waitSSl Λ w_s μ_s lam_o) lam_o W_o := by
  obtain ⟨h0, hΛl, hWo0, hWo⟩ := inRegionR2_iff.mp hR2; have hsub : 0 < Λ - lam_o := sub_pos.mpr hΛl
  have hw2_gt := (hWo.trans (min_le_left _ _)).trans_lt
    (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs h0 hΛl).2
  have hL := (le_div_iff₀ (mul_pos two_pos h0)).mp (hWo.trans (min_le_right _ _))
  have hB : 2 * (Λ - lam_o) * waitSSl Λ w_s μ_s lam_o ≤
      V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o := by
    rw [barCs_def] at hL; rw [waitSSl_def]
    linarith [sqrt_scale_ws hΛ hw hμs, show 2 * (Λ - lam_o) *
      ((Λ - lam_o)⁻¹ * Real.sqrt (Λ * w_s / μ_s)) = 2 * Real.sqrt (Λ * w_s / μ_s) by field_simp,
      show Λ * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) =
        V * Λ - Λ * w_s / μ_s - 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) from by ring]
  have hw2_pos := waitSSl_pos hΛ hw hμs hΛl
  exact inRegionD6_iff.mpr ⟨h0, hΛl, hWo0, hw2_gt.le, by nlinarith,
    (le_div_iff₀ (mul_pos two_pos hsub)).mpr (by linarith)⟩

/-- Nonemptiness of `InRegionR1`, `InRegionR2` and boundedness of `piOlObj`, `piSlObj` sets. -/
theorem r12_nonempty_bdd {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    (∃ lam_o W_o, InRegionR1 V Λ w_s μ_s lam_o W_o) ∧
    (∃ lam_o W_o, InRegionR2 V Λ w_s μ_s lam_o W_o) ∧
    BddAbove {π | ∃ lo wo, InRegionR1 V Λ w_s μ_s lo wo ∧ π = piOlObj V Λ K w_s μ_s μ_o lo wo} ∧
    BddAbove {π | ∃ lo wo, InRegionR2 V Λ w_s μ_s lo wo ∧ π = piSlObj V Λ K w_s μ_s μ_o lo wo} := by
  have hsw := (waitSOl_pos hΛ hw hμs (by linarith : 0 < Λ / 2) (by linarith)).trans
    (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs (by linarith) (by linarith)).1
  have hL : 0 < Λ * (V - barCs Λ w_s μ_s) / (2 * (Λ / 2)) :=
    div_pos (mul_pos hΛ (sub_pos.mpr hV)) (by linarith)
  have hbdd3 := (piH3_bdd_ne (K := K) (μ_o := μ_o) hΛ hK hw hμs hμo hV).1
  exact ⟨⟨lamOMax V Λ w_s μ_s, _, inRegionR1_iff.mpr
      ⟨(lamOMax_pos_and_lt hΛ hw hμs hV).1, le_rfl, le_rfl⟩⟩,
    ⟨Λ / 2, _, inRegionR2_iff.mpr ⟨by linarith, by linarith, lt_min hsw hL, le_rfl⟩⟩,
    hbdd3.mono fun _ h ↦ by
      rcases h with ⟨lo, wo, hR1, hπ⟩
      rw [hπ, piOlObj_def]; exact ⟨_, lo, wo, Or.inl (r1_to_d3 hΛ hw hμs hV hR1), rfl⟩,
    hbdd3.mono fun _ h ↦ by
      rcases h with ⟨lo, wo, hR2, hπ⟩
      rw [hπ, piSlObj_def]; exact ⟨_, lo, wo, Or.inr (r2_to_d6 hΛ hw hμs hR2), rfl⟩⟩

private lemma wo_lt_lmax_of_sl_pos {V Λ w_s μ_s lam_o W_o : ℝ} (hΛ : 0 < Λ) (hlo0 : 0 < lam_o)
    (hloΛ : lam_o < Λ) (h : 0 < (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ)) :
    W_o < Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o) := by
  have hp := pos_of_mul_pos_right h (sub_pos.mpr hloΛ).le; rw [lt_div_iff₀ (mul_pos two_pos hlo0)]
  linarith [(div_lt_iff₀ hΛ).mp (show 2 * lam_o * W_o / Λ < V - barCs Λ w_s μ_s by linarith)]

private lemma d3_to_r12_or_strict_improve {V Λ K w_s μ_s μ_o W_s lam_o W_o : ℝ} (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hD3 : InRegionD3 V Λ w_s μ_s W_s lam_o W_o)
    (hgtO : optProfitOQuad V Λ K μ_o <
      profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o) :
    (W_s < W_o ∧ InRegionR1 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSOl Λ w_s μ_s lam_o) ∨
    (InRegionR1 V Λ w_s μ_s lam_o W_o ∧ profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o <
        piOlObj V Λ K w_s μ_s μ_o lam_o W_o) ∨
    (InRegionR2 V Λ w_s μ_s lam_o W_o ∧ profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o <
        piSlObj V Λ K w_s μ_s μ_o lam_o W_o) := by
  obtain ⟨hlo0, hloΛ, hWs0, hWsWo, hWsa⟩ := inRegionD3_iff.mp hD3
  have hWo0 := hWs0.trans_le hWsWo
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hpi2 := pi2_le_optProfitOQuad ((barCs_pos hΛ hw hμs).trans hV).le hΛ hK hμo hlo0 hloΛ.le hWo0
  obtain ⟨hd₁, hd₂, hev1, hev2⟩ := ol_sl_opt_eval hΛ hw hμs hlo0 hloΛ
  have hw₀ := waitSOl_pos hΛ hw hμs hlo0 hloΛ; have hw₂ := waitSSl_pos hΛ hw hμs hloΛ
  obtain ⟨hw₀_sw, hsw_w₂⟩ := waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ
  have hdec : profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o =
      lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 + ((Λ - lam_o) *
        (V - w_s / μ_s) - ((Λ + lam_o) * (Λ - lam_o) / Λ * W_s + (w_s / μ_s) / W_s)) := by
    rw [profitHReduced_def, min_eq_right hWsWo]; field_simp; ring
  have hgol_pos : 0 < (Λ - lam_o) * (V - w_s / μ_s) -
      ((Λ + lam_o) * (Λ - lam_o) / Λ * W_s + (w_s / μ_s) / W_s) := by linarith
  have hloMax : lam_o ≤ lamOMax V Λ w_s μ_s := by
    by_contra hgt; have ha := (v_sub_ws_div_gt hΛ hw hμs hV).2.1
    have haw₀ : (V * μ_s - w_s) / (2 * μ_s) < waitSOl Λ w_s μ_s lam_o :=
      lt_of_not_ge fun hle ↦ hgt ((waitSOl_le_a_iff hΛ hw hμs hV hlo0 hloΛ).mp hle)
    have hmono := wait_quad_mono (by positivity : 0 < (Λ + lam_o) * (Λ - lam_o) / Λ) hWs0 ha hWsa
      ((show W_s * ((V * μ_s - w_s) / (2 * μ_s)) ≤ ((V * μ_s - w_s) / (2 * μ_s)) ^ 2 by
        nlinarith).trans (pow_le_pow_left₀ ha.le haw₀.le 2)) hd₁
    have hca : (Λ - lam_o) ^ 2 / Λ * ((V * μ_s - w_s) / (2 * μ_s)) ^ 2 < w_s / μ_s := by
      rw [hd₁]; exact (mul_lt_mul_of_pos_right (by rw [div_lt_div_iff_of_pos_right hΛ]; nlinarith)
        (sq_pos_of_pos ha)).trans (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ haw₀ ha.le (by norm_num)) (by positivity))
    have hga : (Λ - lam_o) * (V - w_s / μ_s) - ((Λ + lam_o) * (Λ - lam_o) / Λ *
        ((V * μ_s - w_s) / (2 * μ_s)) + (w_s / μ_s) / ((V * μ_s - w_s) / (2 * μ_s))) =
        ((Λ - lam_o) ^ 2 / Λ * ((V * μ_s - w_s) / (2 * μ_s)) ^ 2 - w_s / μ_s) /
          ((V * μ_s - w_s) / (2 * μ_s)) := by field_simp; ring
    linarith [div_neg_of_neg_of_pos (sub_neg.mpr hca) ha]
  rcases lt_or_ge W_o (waitSOl Λ w_s μ_s lam_o) with hWo_lt | hw₀_le
  · have hmono := wait_quad_mono (by positivity : 0 < (Λ + lam_o) * (Λ - lam_o) / Λ) hWs0 hWo0
      hWsWo ((mul_le_mul_of_nonneg_right hWsWo hWo0.le).trans
        (by rw [← sq]; exact pow_le_pow_left₀ hWo0.le hWo_lt.le 2)) hd₁
    have hopt2 := wait_quad_opt hWo0 hd₂ hw₂; have hlink := wait_coeff_split Λ lam_o W_o
    have hne : W_o - waitSSl Λ w_s μ_s lam_o ≠ 0 :=
      (sub_neg.mpr (hWo_lt.trans (hw₀_sw.trans hsw_w₂))).ne
    have hsq : 0 < (Λ - lam_o) ^ 2 / Λ * (W_o - waitSSl Λ w_s μ_s lam_o) ^ 2 / W_o := by
      positivity
    have hLmax := wo_lt_lmax_of_sl_pos hΛ hlo0 hloΛ
      (show 0 < (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ) by linarith)
    refine Or.inr (Or.inr ⟨inRegionR2_iff.mpr
      ⟨hlo0, hloΛ, hWo0, le_min (hWo_lt.trans hw₀_sw).le hLmax.le⟩, ?_⟩)
    rw [hdec, piSlObj_eq hΛ hw hμs hloΛ (hWo_lt.trans (hw₀_sw.trans hsw_w₂)).le]; linarith
  · rcases le_or_gt (min (waitSwitch Λ w_s μ_s lam_o)
        (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))) W_o with hR1_W | hR2_W
    · have hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o :=
        inRegionR1_iff.mpr ⟨hlo0, hloMax, max_le hw₀_le hR1_W⟩
      have hopt1 := wait_quad_opt hWs0 hd₁ hw₀
      have hw₀_lt_Wo : waitSOl Λ w_s μ_s lam_o < W_o := hw₀_le.eq_or_lt.resolve_left fun hEq ↦ by
        have hLle : Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o) ≤ waitSOl Λ w_s μ_s lam_o := by
          rcases min_cases (waitSwitch Λ w_s μ_s lam_o)
            (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hopt2 := wait_quad_opt hw₀ hd₂ hw₂
        have hne : waitSOl Λ w_s μ_s lam_o - waitSSl Λ w_s μ_s lam_o ≠ 0 :=
          (sub_neg.mpr (hw₀_sw.trans hsw_w₂)).ne
        have hsq : 0 < (Λ - lam_o) ^ 2 / Λ * (waitSOl Λ w_s μ_s lam_o -
            waitSSl Λ w_s μ_s lam_o) ^ 2 / waitSOl Λ w_s μ_s lam_o := by positivity
        have hnn1 : 0 ≤ (Λ + lam_o) * (Λ - lam_o) / Λ *
            (W_s - waitSOl Λ w_s μ_s lam_o) ^ 2 / W_s := by positivity
        have hlink := wait_coeff_split Λ lam_o (waitSOl Λ w_s μ_s lam_o)
        have hsub_le : V - barCs Λ w_s μ_s ≤ 2 * lam_o * waitSOl Λ w_s μ_s lam_o / Λ :=
          (le_div_iff₀ hΛ).mpr (by linarith [(div_le_iff₀ (mul_pos two_pos hlo0)).mp hLle])
        linarith [mul_nonpos_of_nonneg_of_nonpos hsub.le (sub_nonpos.mpr hsub_le)]
      by_cases hW_eq : W_s = waitSOl Λ w_s μ_s lam_o
      · exact Or.inl ⟨hW_eq ▸ hw₀_lt_Wo, hR1, hW_eq⟩
      · refine Or.inr (Or.inl ⟨hR1, ?_⟩); rw [hdec, piOlObj_eq hΛ hw hμs hlo0 hloΛ hw₀_le]
        have := sub_ne_zero.mpr hW_eq
        linarith [show 0 < (Λ + lam_o) * (Λ - lam_o) / Λ *
          (W_s - waitSOl Λ w_s μ_s lam_o) ^ 2 / W_s by positivity]
    · have hWo_sw := lt_of_lt_of_le hR2_W (min_le_left _ _)
      have hopt1 := wait_quad_opt hWs0 hd₁ hw₀
      have hnn1 : 0 ≤ (Λ + lam_o) * (Λ - lam_o) / Λ *
          (W_s - waitSOl Λ w_s μ_s lam_o) ^ 2 / W_s := by positivity
      have hdiff := ol_minus_sl_formula (V := V) (W_o := W_o) hΛ hw hμs hlo0 hloΛ
      have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * (Λ - lam_o) * lam_o / Λ)
        (sub_neg.mpr hWo_sw)
      refine Or.inr (Or.inr ⟨inRegionR2_iff.mpr ⟨hlo0, hloΛ, hWo0, hR2_W.le⟩, ?_⟩)
      rw [hdec, piSlObj_eq hΛ hw hμs hloΛ (hWo_sw.trans hsw_w₂).le]; linarith

private lemma d6_to_r12_or_strict_improve {V Λ K w_s μ_s μ_o W_s lam_o W_o : ℝ} (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hD6 : InRegionD6 V Λ w_s μ_s W_s lam_o W_o)
    (hgtO : optProfitOQuad V Λ K μ_o <
      profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o) :
    (W_o < W_s ∧ InRegionR2 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSSl Λ w_s μ_s lam_o) ∨
    (InRegionR1 V Λ w_s μ_s lam_o W_o ∧ profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o <
        piOlObj V Λ K w_s μ_s μ_o lam_o W_o) ∨
    (InRegionR2 V Λ w_s μ_s lam_o W_o ∧ profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o <
        piSlObj V Λ K w_s μ_s μ_o lam_o W_o) := by
  obtain ⟨hlo0, hloΛ, hWo0, hWoWs, _, _⟩ := inRegionD6_iff.mp hD6
  have hWs0 := hWo0.trans_le hWoWs; have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ
  have hpi2 := pi2_le_optProfitOQuad ((barCs_pos hΛ hw hμs).trans hV).le hΛ hK hμo hlo0 hloΛ.le hWo0
  obtain ⟨hd₂, hev2⟩ := sl_opt_eval hΛ hw hμs hloΛ; have hw₂ := waitSSl_pos hΛ hw hμs hloΛ
  obtain ⟨hw₀_sw, hsw_w₂⟩ := waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ
  have hdec : profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s lam_o W_o =
      lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 +
        ((Λ - lam_o) * (V - w_s / μ_s - 2 * lam_o * W_o / Λ) -
          ((Λ - lam_o) ^ 2 / Λ * W_s + (w_s / μ_s) / W_s)) := by
    rw [profitHReduced_def, min_eq_left hWoWs]; field_simp; ring
  have hopt2 := wait_quad_opt hWs0 hd₂ hw₂
  have hnn2 : 0 ≤ (Λ - lam_o) ^ 2 / Λ * (W_s - waitSSl Λ w_s μ_s lam_o) ^ 2 / W_s := by positivity
  have hLmax := wo_lt_lmax_of_sl_pos hΛ hlo0 hloΛ
    (show 0 < (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ) by linarith)
  rcases le_or_gt W_o (waitSwitch Λ w_s μ_s lam_o) with hWo_sw | hsw_Wo
  · have hR2 : InRegionR2 V Λ w_s μ_s lam_o W_o :=
      inRegionR2_iff.mpr ⟨hlo0, hloΛ, hWo0, le_min hWo_sw hLmax.le⟩
    by_cases hW_eq : W_s = waitSSl Λ w_s μ_s lam_o
    · exact Or.inl ⟨hW_eq ▸ (hWo_sw.trans_lt hsw_w₂), hR2, hW_eq⟩
    · refine Or.inr (Or.inr ⟨hR2, ?_⟩)
      rw [hdec, piSlObj_eq hΛ hw hμs hloΛ (hWo_sw.trans_lt hsw_w₂).le]
      have := sub_ne_zero.mpr hW_eq
      linarith [show 0 < (Λ - lam_o) ^ 2 / Λ *
        (W_s - waitSSl Λ w_s μ_s lam_o) ^ 2 / W_s by positivity]
  · have hloMax := lam_o_lt_lamOMax_of_waitSwitch_lt hΛ hw hμs hV hlo0 hloΛ (hsw_Wo.trans hLmax)
    have hdiff := ol_minus_sl_formula (V := V) (W_o := W_o) hΛ hw hμs hlo0 hloΛ
    have hpos := mul_pos (by positivity : 0 < 2 * (Λ - lam_o) * lam_o / Λ) (sub_pos.mpr hsw_Wo)
    refine Or.inr (Or.inl ⟨inRegionR1_iff.mpr ⟨hlo0, hloMax.le,
      max_le (hw₀_sw.trans hsw_Wo).le ((min_le_left _ _).trans hsw_Wo.le)⟩, ?_⟩)
    rw [hdec, piOlObj_eq hΛ hw hμs hlo0 hloΛ (hw₀_sw.trans hsw_Wo).le]; linarith

/-- Elimination of `W_s` above `barCs`: optimal quadratic-cost hybrid profit reduces to `piH2`. -/
theorem optProfitHQuad_eq_max_piH2 {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    optProfitHQuad V Λ K w_s μ_s μ_o =
      max (optProfitS V Λ w_s μ_s) (max (optProfitOQuad V Λ K μ_o) (piH2 V Λ K w_s μ_s μ_o)) := by
  obtain ⟨hbdd3, hne3⟩ := piH3_bdd_ne (K := K) (μ_o := μ_o) hΛ hK hw hμs hμo hV
  obtain ⟨⟨l1, w1, hR1ne⟩, ⟨l2, w2, hR2ne⟩, hbddR1, hbddR2⟩ :=
    r12_nonempty_bdd hΛ hK hw hμs hμo hV
  rw [optProfitHQuad_eq_max_piH3 hΛ hK hw hμs hμo hV]
  refine le_antisymm (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
      ?_)) (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_))
  · refine ((?_ : piH3 V Λ K w_s μ_s μ_o ≤
        max (optProfitOQuad V Λ K μ_o) (piH2 V Λ K w_s μ_s μ_o))).trans (le_max_right _ _)
    rw [piH3_def]; refine csSup_le hne3 fun π ⟨W_s, lo, W_o, hD, hπ⟩ ↦ ?_; subst hπ
    rcases le_or_gt (profitHReduced V Λ K w_s μ_s μ_o (Λ - lo) W_s lo W_o)
        (optProfitOQuad V Λ K μ_o) with hleO | hgtO
    · exact hleO.trans (le_max_left _ _)
    · refine (?_ : _ ≤ piH2 V Λ K w_s μ_s μ_o).trans (le_max_right _ _); rw [piH2_def]
      rcases hD with hD3 | hD6
      · rcases d3_to_r12_or_strict_improve hΛ hK hw hμs hμo hV hD3 hgtO with
            ⟨_, hR1, rfl⟩ | ⟨hR1, hlt⟩ | ⟨hR2, hlt⟩
        · exact (le_csSup hbddR1 ⟨lo, W_o, hR1, piOlObj_def ..⟩).trans (le_max_left _ _)
        · exact (hlt.le.trans (le_csSup hbddR1 ⟨lo, W_o, hR1, rfl⟩)).trans (le_max_left _ _)
        · exact (hlt.le.trans (le_csSup hbddR2 ⟨lo, W_o, hR2, rfl⟩)).trans (le_max_right _ _)
      · rcases d6_to_r12_or_strict_improve hΛ hK hw hμs hμo hV hD6 hgtO with
            ⟨_, hR2, rfl⟩ | ⟨hR1, hlt⟩ | ⟨hR2, hlt⟩
        · exact (le_csSup hbddR2 ⟨lo, W_o, hR2, piSlObj_def ..⟩).trans (le_max_right _ _)
        · exact (hlt.le.trans (le_csSup hbddR1 ⟨lo, W_o, hR1, rfl⟩)).trans (le_max_left _ _)
        · exact (hlt.le.trans (le_csSup hbddR2 ⟨lo, W_o, hR2, rfl⟩)).trans (le_max_right _ _)
  · refine ((?_ : piH2 V Λ K w_s μ_s μ_o ≤ piH3 V Λ K w_s μ_s μ_o)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [piH2_def, piH3_def]; exact max_le
      (csSup_le_csSup hbdd3 ⟨_, l1, w1, hR1ne, piOlObj_def ..⟩ fun _ ⟨lo, wo, hR1, hπ⟩ ↦
        ⟨_, lo, wo, Or.inl (r1_to_d3 hΛ hw hμs hV hR1), hπ.trans (piOlObj_def ..)⟩)
      (csSup_le_csSup hbdd3 ⟨_, l2, w2, hR2ne, piSlObj_def ..⟩ fun _ ⟨lo, wo, hR2, hπ⟩ ↦
        ⟨_, lo, wo, Or.inr (r2_to_d6 hΛ hw hμs hR2), hπ.trans (piSlObj_def ..)⟩)

private lemma rev_eq_prices_scaled {V Λ p₁ W₁ p₂ W₂ l₁ l₂ : ℝ} {A₁ A₂ : Set ℝ} (hΛ : 0 < Λ)
    (h : IsCustomerSplit V p₁ W₁ p₂ W₂ A₁ A₂) (hW1 : 0 < W₁) (hlt : W₁ < W₂) (hl1 : 0 < l₁)
    (hl2 : 0 < l₂) (heq1 : l₁ = Λ * unifProb A₁) (heq2 : l₂ = Λ * unifProb A₂) (hsum : l₁ + l₂ = Λ)
    (hrev : p₁ * l₁ + p₂ * l₂ =
      V * (l₁ + l₂) - (l₁ ^ 2 * W₁ + 2 * l₁ * l₂ * W₁ + l₂ ^ 2 * W₂) / Λ) :
    p₁ = V - W₁ ∧ p₂ = V - (l₂ * W₂ + l₁ * W₁) / Λ := by
  obtain ⟨hs, ho⟩ := h.unifProb_of_lt hW1 hlt
  have hx1 : unifProb A₁ = l₁ / Λ := by rw [heq1]; field_simp
  have hx2 : unifProb A₂ = l₂ / Λ := by rw [heq2]; field_simp
  have hx1p : 0 < unifProb A₁ := by rw [hx1]; positivity
  have hx2p : 0 < unifProb A₂ := by rw [hx2]; positivity
  have hxsum : unifProb A₁ + unifProb A₂ = 1 := by rw [hx1, hx2, ← add_div, hsum, div_self hΛ.ne']
  have hM : 0 < min (min ((V - p₂) / W₂) ((p₁ - p₂) / (W₂ - W₁))) 1 :=
    lt_of_not_ge fun hle ↦ by linarith [ho.trans (max_eq_left hle)]
  have hx2_le : unifProb A₂ ≤ (p₁ - p₂) / (W₂ - W₁) :=
    (ho.trans (max_eq_right hM.le)).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [max_eq_right (hx2p.trans_le hx2_le).le] at hs
  have hN : 0 < min ((V - p₁) / W₁) 1 - (p₁ - p₂) / (W₂ - W₁) :=
    lt_of_not_ge fun hle ↦ by linarith [hs.trans (max_eq_left hle)]
  have hx1_le : unifProb A₁ ≤ (V - p₁) / W₁ - (p₁ - p₂) / (W₂ - W₁) := by
    linarith [hs.trans (max_eq_right hN.le), min_le_left ((V - p₁) / W₁) 1]
  have hp1 : p₁ ≤ V - (unifProb A₁ + unifProb A₂) * W₁ := by
    linarith [(le_div_iff₀ hW1).mp (by linarith : unifProb A₁ + unifProb A₂ ≤ (V - p₁) / W₁)]
  have hp2 : p₂ ≤ V - (unifProb A₁ * W₁ + unifProb A₂ * W₂) := by
    linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hx2_le]
  have hrev_p : p₁ * unifProb A₁ + p₂ * unifProb A₂ = V * (unifProb A₁ + unifProb A₂) -
      ((unifProb A₁) ^ 2 * W₁ + 2 * unifProb A₁ * unifProb A₂ * W₁ + (unifProb A₂) ^ 2 * W₂) := by
    have hm := congrArg (· / Λ) hrev; rw [hx1, hx2]; field_simp at hm ⊢; linarith
  have heq_p1 := mul_right_cancel₀ hx1p.ne' (show p₁ * unifProb A₁ =
    (V - (unifProb A₁ + unifProb A₂) * W₁) * unifProb A₁ by
      linarith [mul_le_mul_of_nonneg_right hp1 hx1p.le, mul_le_mul_of_nonneg_right hp2 hx2p.le])
  have heq_p2 := mul_right_cancel₀ hx2p.ne' (show p₂ * unifProb A₂ =
    (V - (unifProb A₁ * W₁ + unifProb A₂ * W₂)) * unifProb A₂ by
      linarith [mul_le_mul_of_nonneg_right hp1 hx1p.le, mul_le_mul_of_nonneg_right hp2 hx2p.le])
  rw [hxsum, one_mul] at heq_p1; exact ⟨heq_p1, by rw [heq_p2, hx1, hx2]; ring⟩

/-- Any global `IsFeasibleHQuad` maximizer strictly beating both single channels satisfies
`IsHybridReduced4` and attains `profitHReduced = optProfitHQuad`. -/
theorem maximizer_reduced_eq {V Λ K w_s μ_s μ_o ps po ks wo ko ls lo W_s W_o : ℝ}
    {As Ao : Set ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V)
    (hf : IsFeasibleHQuad V Λ K μ_s μ_o ps po ks wo ko ls lo W_s W_o As Ao)
    (hopt : profitH w_s ps po ks wo ls lo = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) :
    IsHybridReduced4 Λ ls W_s lo W_o ∧
    profitHReduced V Λ K w_s μ_s μ_o ls W_s lo W_o = optProfitHQuad V Λ K w_s μ_s μ_o ∧
    ps * ls + po * lo =
      V * (ls + lo) - (ls ^ 2 * W_s + 2 * ls * lo * min W_o W_s + lo ^ 2 * W_o) / Λ ∧
    IsCustomerSplit V ps W_s po W_o As Ao ∧ ls = Λ * unifProb As ∧ lo = Λ * unifProb Ao := by
  have hVpos := (barCs_pos hΛ hw hμs).trans hV
  have hgtS := (le_max_left _ _).trans_lt hgt; have hgtO := (le_max_right _ _).trans_lt hgt
  obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hf
  rcases hybrid_channel_cases (P := fun wo ko lo ↦ ko ^ 2 = lo * K * wo)
      hΛ hw hμs hsplit hls hlo hS hO with
      hle0 | hleS | ⟨p_o', hOq, hleO⟩ | ⟨hls_p, hWs, hlo_p, hWo, hsum, hks, hOact, hrev⟩
  · linarith [optProfitS_nonneg (μ_s := μ_s) hVpos.le hΛ.le hw.le]
  · linarith
  · linarith [show profitO p_o' wo lo ≤ optProfitOQuad V Λ K μ_o by
      rw [optProfitOQuad_def]; exact le_csSup (feasibleProfitsOQuad_bddAbove hVpos.le hΛ.le)
        ⟨p_o', wo, ko, lo, W_o, isFeasibleOQuad_iff.mpr (Or.inl hOq), rfl⟩]
  · obtain ⟨_, _, _, hWo_eq, hsq⟩ := hOact
    have hred : IsHybridReduced4 Λ ls W_s lo W_o :=
      isHybridReduced4_iff.mpr ⟨hls_p, hWs, hlo_p, hWo, hsum⟩
    have hred_le : profitHReduced V Λ K w_s μ_s μ_o ls W_s lo W_o ≤
        optProfitHQuad V Λ K w_s μ_s μ_o := by
      rw [optProfitHQuad_eq_max_piH4 hVpos.le hΛ hK hw hμs hμo, piH4_def]
      exact (le_csSup (piH4_bdd_ne hVpos.le hΛ hK hw.le hμs hμo).1
        ⟨ls, W_s, lo, W_o, hred, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨hko_eq, hle_red⟩ := both_active_quad_le_reduced (w_s := w_s) hK hμo hks hWo_eq hsq hrev
    have hred_eq := le_antisymm hred_le (by linarith)
    have hcs : w_s * ks = w_s / μ_s * (W_s⁻¹ + ls) := by rw [hks]; ring
    have hco : lo * wo = (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lo) ^ 2 := by
      rw [show lo * wo = ko ^ 2 / K from by rw [eq_div_iff hK.ne']; linarith, hko_eq]; field_simp
    rw [profitH_def] at hopt; have hred_eq' := hred_eq; rw [profitHReduced_def] at hred_eq'
    exact ⟨hred, hred_eq, by linarith, hsplit, hls, hlo⟩

/-- Structural characterization of any global `IsFeasibleHQuad` maximizer strictly outperforming
both System S and System O when `barCs Λ w_s μ_s < V`. -/
theorem maximizer_structure_of_gt_single
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) :
    0 < lam_o ∧ lam_o < Λ ∧ lam_s = Λ - lam_o ∧ W_s ≠ W_o ∧
      ((W_s < W_o ∧ InRegionR1 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSOl Λ w_s μ_s lam_o ∧
          p_s = V - W_s ∧ p_o = V - (lam_o * W_o + lam_s * W_s) / Λ) ∨
        (W_o < W_s ∧ InRegionR2 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSSl Λ w_s μ_s lam_o ∧
          p_o = V - W_o ∧ p_s = V - (lam_s * W_s + lam_o * W_o) / Λ)) := by
  have hVpos := (barCs_pos hΛ hw hμs).trans hV; have hgtO := (le_max_right _ _).trans_lt hgt
  obtain ⟨hred, hred_eq, hrev_eq, hsplit, hls, hlo⟩ :=
    maximizer_reduced_eq hΛ hK hw hμs hμo hV hfeas hopt hgt
  obtain ⟨hls_p, hWs, hlo_p, hWo, _⟩ := isHybridReduced4_iff.mp hred
  have hno : ∀ ws, InRegionD3 V Λ w_s μ_s ws lam_o W_o ∨ InRegionD6 V Λ w_s μ_s ws lam_o W_o →
      ¬ optProfitHQuad V Λ K w_s μ_s μ_o <
        profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) ws lam_o W_o := fun ws hD ↦ by
    rw [optProfitHQuad_eq_max_piH4 hVpos.le hΛ hK hw hμs hμo, piH4_def]
    exact not_lt_of_ge ((le_csSup (piH4_bdd_ne hVpos.le hΛ hK hw.le hμs hμo).1
      ⟨_, ws, _, _, d36_to_reduced4 hD, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rcases reduced4_le_or_strict_improve_D36 hΛ hK hw hμs hμo hV hred (hred_eq ▸ hgtO) with
      ⟨hls_eq, hD⟩ | ⟨_, hD', hlt'⟩
  · have hloΛ : lam_o < Λ := by linarith
    have hno1 (h1 : InRegionR1 V Λ w_s μ_s lam_o W_o) := hno _ (Or.inl (r1_to_d3 hΛ hw hμs hV h1))
    have hno2 (h2 : InRegionR2 V Λ w_s μ_s lam_o W_o) := hno _ (Or.inr (r2_to_d6 hΛ hw hμs h2))
    rcases hD with hD3 | hD6
    · rcases d3_to_r12_or_strict_improve hΛ hK hw hμs hμo hV hD3 (hls_eq ▸ (hred_eq ▸ hgtO)) with
          ⟨hWlt, hR1, hWs_eq⟩ | ⟨hR1, hlt'⟩ | ⟨hR2, hlt'⟩
      · rw [min_eq_right hWlt.le] at hrev_eq
        obtain ⟨hps, hpo⟩ := rev_eq_prices_scaled hΛ hsplit hWs hWlt hls_p hlo_p hls hlo
          (by linarith) hrev_eq
        exact ⟨hlo_p, hloΛ, hls_eq, hWlt.ne, Or.inl ⟨hWlt, hR1, hWs_eq, hps, hpo⟩⟩
      · exact absurd (by rwa [← hls_eq, hred_eq, piOlObj_def] at hlt') (hno1 hR1)
      · exact absurd (by rwa [← hls_eq, hred_eq, piSlObj_def] at hlt') (hno2 hR2)
    · rcases d6_to_r12_or_strict_improve hΛ hK hw hμs hμo hV hD6 (hls_eq ▸ (hred_eq ▸ hgtO)) with
          ⟨hWlt, hR2, hWs_eq⟩ | ⟨hR1, hlt'⟩ | ⟨hR2, hlt'⟩
      · rw [min_eq_left hWlt.le] at hrev_eq
        obtain ⟨hpo, hps⟩ := rev_eq_prices_scaled hΛ hsplit.swap hWo hWlt hlo_p hls_p hlo hls
          (by linarith) (by linear_combination hrev_eq)
        exact ⟨hlo_p, hloΛ, hls_eq, hWlt.ne', Or.inr ⟨hWlt, hR2, hWs_eq, hpo, hps⟩⟩
      · exact absurd (by rwa [← hls_eq, hred_eq, piOlObj_def] at hlt') (hno1 hR1)
      · exact absurd (by rwa [← hls_eq, hred_eq, piSlObj_def] at hlt') (hno2 hR2)
  · exact absurd (hred_eq ▸ hlt') (hno _ hD')

end Papers.arxiv_2411_06793
