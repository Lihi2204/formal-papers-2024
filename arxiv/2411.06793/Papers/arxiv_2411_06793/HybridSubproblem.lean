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

public import Papers.arxiv_2411_06793.HybridBranchOpt

/-!
# Hybrid `W_o` Elimination and Monotonicity in `K` and `w_s`

Formalizes elimination of the contractor lead time `W_o` (`lem-solve-loWo`) and parameter
monotonicity (`lem-pi-mono`) from Online Appendix Section EC-1 of Lu, Weng, and Xiao (*Service
Deployment in the On-Demand Economy: Employees, Contractors, or Both?*, `arXiv:2411.06793v1`)
under standard Lean axioms.

## Main declarations

- `hatLo`, `hatWo`, `checkLo`, `checkWo`, `optWoOl`, `optWoSl`: unconstrained and constrained
  contractor queue lengths and lead times on the `ol` and `sl` branches.
- `piHOl`, `piHSl`, `piHSub`, `piHSub_eq_piH2`, `optProfitHQuad_eq_max_piHSub`: reduction of
  `piH2` and `optProfitHQuad` to single-variable maximization over `lam_o`.
- `maximizer_optWo_of_gt_single`: characterizes `W_o` at any global `IsFeasibleHQuad` maximizer
  strictly beating both single-channel optima.
- `piHSub_mono_K`, `piHSub_antitone_w_s`, `optProfitHQuad_mono_K`, `optProfitH_mono_K`,
  `optProfitHQuad_antitone_w_s`, `optProfitH_antitone_w_s`: monotonicity in `K` and `w_s`.

## Source correspondence

- Online Appendix Section EC-1 (`lem-solve-loWo`, `lem-pi-mono`, `main.tex` lines 2025–2038 and
  2759–2798) of `arXiv:2411.06793`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Set

/-! ### Section 5: Elimination of `W_o` and Monotonicity in `K` and `w_s` -/

/-- Unconstrained optimal contractor queue length on the `ol` branch. -/
def hatLo (Λ K μ_o lam_o : ℝ) : ℝ := barLo (Real.sqrt (Λ * lam_o)) K μ_o
/-- Unfolding lemma for `hatLo`. -/
theorem hatLo_def (Λ K μ l : ℝ) : hatLo Λ K μ l = barLo (Real.sqrt (Λ * l)) K μ := by rfl

/-- Unconstrained optimal contractor lead time on the `ol` branch. -/
def hatWo (Λ K μ_o lam_o : ℝ) : ℝ := hatLo Λ K μ_o lam_o / lam_o
/-- Unfolding lemma for `hatWo`. -/
theorem hatWo_def (Λ K μ_o lam_o : ℝ) :
    hatWo Λ K μ_o lam_o = hatLo Λ K μ_o lam_o / lam_o := by rfl

/-- Unconstrained optimal contractor queue length on the `sl` branch. -/
def checkLo (Λ K μ_o lam_o : ℝ) : ℝ :=
  barLo (lam_o * Real.sqrt (Λ / (2 * Λ - lam_o))) K μ_o
/-- Unfolding lemma for `checkLo`. -/
theorem checkLo_def (Λ K μ_o lam_o : ℝ) :
    checkLo Λ K μ_o lam_o = barLo (lam_o * Real.sqrt (Λ / (2 * Λ - lam_o))) K μ_o := by rfl

/-- Unconstrained optimal contractor lead time on the `sl` branch. -/
def checkWo (Λ K μ_o lam_o : ℝ) : ℝ := checkLo Λ K μ_o lam_o / lam_o
/-- Unfolding lemma for `checkWo`. -/
theorem checkWo_def (Λ K μ l : ℝ) : checkWo Λ K μ l = checkLo Λ K μ l / l := by rfl

/-- Constrained optimal contractor lead time on the `ol` branch as a function of `lam_o`. -/
def optWoOl (V Λ K w_s μ_s μ_o lam_o : ℝ) : ℝ := max (hatWo Λ K μ_o lam_o)
  (max (waitSOl Λ w_s μ_s lam_o) (min (waitSwitch Λ w_s μ_s lam_o)
    (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))))
/-- Unfolding lemma for `optWoOl`. -/
theorem optWoOl_def (V Λ K w_s μ_s μ_o lam_o : ℝ) : optWoOl V Λ K w_s μ_s μ_o lam_o =
    max (hatWo Λ K μ_o lam_o) (max (waitSOl Λ w_s μ_s lam_o)
      (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)))) := by rfl

/-- Constrained optimal contractor lead time on the `sl` branch as a function of `lam_o`. -/
def optWoSl (V Λ K w_s μ_s μ_o lam_o : ℝ) : ℝ := min (checkWo Λ K μ_o lam_o)
  (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)))
/-- Unfolding lemma for `optWoSl`. -/
theorem optWoSl_def (V Λ K w μs μo l : ℝ) : optWoSl V Λ K w μs μo l =
    min (checkWo Λ K μo l)
      (min (waitSwitch Λ w μs l) (Λ * (V - barCs Λ w μs) / (2 * l))) := by rfl

/-- Single-variable supremum on the `ol` branch. -/
def piHOl (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  sSup {π | ∃ lo, 0 < lo ∧ lo ≤ lamOMax V Λ w_s μ_s ∧
    π = piOlObj V Λ K w_s μ_s μ_o lo (optWoOl V Λ K w_s μ_s μ_o lo)}
/-- Unfolding lemma for `piHOl`. -/
theorem piHOl_def (V Λ K w_s μ_s μ_o : ℝ) : piHOl V Λ K w_s μ_s μ_o = sSup {π | ∃ lo, 0 < lo ∧
    lo ≤ lamOMax V Λ w_s μ_s ∧
    π = piOlObj V Λ K w_s μ_s μ_o lo (optWoOl V Λ K w_s μ_s μ_o lo)} := by rfl

/-- Single-variable supremum on the `sl` branch. -/
def piHSl (V Λ K w_s μ_s μ_o : ℝ) : ℝ := sSup {π | ∃ lo, 0 < lo ∧ lo < Λ ∧
  π = piSlObj V Λ K w_s μ_s μ_o lo (optWoSl V Λ K w_s μ_s μ_o lo)}
/-- Unfolding lemma for `piHSl`. -/
theorem piHSl_def (V Λ K w_s μ_s μ_o : ℝ) : piHSl V Λ K w_s μ_s μ_o = sSup {π | ∃ lo, 0 < lo ∧
    lo < Λ ∧ π = piSlObj V Λ K w_s μ_s μ_o lo (optWoSl V Λ K w_s μ_s μ_o lo)} := by rfl

/-- Single-variable reduced hybrid subproblem `max piHOl piHSl`. -/
def piHSub (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  max (piHOl V Λ K w_s μ_s μ_o) (piHSl V Λ K w_s μ_s μ_o)
/-- Unfolding lemma for `piHSub`. -/
theorem piHSub_def (V Λ K w_s μ_s μ_o : ℝ) : piHSub V Λ K w_s μ_s μ_o =
    max (piHOl V Λ K w_s μ_s μ_o) (piHSl V Λ K w_s μ_s μ_o) := by rfl

private lemma wo_cost_strict_mono_anti {A B lam_o a W₁ W₂ : ℝ} (hB : 0 < B) (hlo : 0 < lam_o)
    (ha : 0 < a) (hW1 : 0 < W₁) (hW2 : 0 < W₂) (hfoc : A = 2 * B * lam_o ^ 3 * (1 + a) / a ^ 3) :
    (a / lam_o ≤ W₁ → W₁ < W₂ → A * W₁ + B * (W₁⁻¹ + lam_o) ^ 2 < A * W₂ + B * (W₂⁻¹ + lam_o) ^ 2) ∧
    (W₁ < W₂ → W₂ ≤ a / lam_o →
      A * W₂ + B * (W₂⁻¹ + lam_o) ^ 2 < A * W₁ + B * (W₁⁻¹ + lam_o) ^ 2) := by
  let L₁ := lam_o * W₁; let L₂ := lam_o * W₂
  have hL1 : 0 < L₁ := mul_pos hlo hW1; have hL2 : 0 < L₂ := mul_pos hlo hW2
  have hdiff : (A * W₂ + B * (W₂⁻¹ + lam_o) ^ 2) - (A * W₁ + B * (W₁⁻¹ + lam_o) ^ 2) =
      B * lam_o ^ 2 * (L₂ - L₁) / (a ^ 3 * L₁ ^ 2 * L₂ ^ 2) *
        (2 * L₁ ^ 2 * L₂ ^ 2 - a ^ 3 * (L₁ + L₂) + 2 * a * L₁ * L₂ * (L₁ * L₂ - a ^ 2)) := by
    rw [hfoc]; dsimp [L₁, L₂]; field_simp; ring
  refine ⟨fun ha1 h12 ↦ ?_, fun h12 h2a ↦ ?_⟩
  · have hL1a : a ≤ L₁ := (div_le_iff₀' hlo).mp ha1
    have hL12 : L₁ < L₂ := mul_lt_mul_of_pos_left h12 hlo; have hL2a : a < L₂ := hL1a.trans_lt hL12
    have h1 : a ^ 3 < L₁ * L₂ ^ 2 := by
      nlinarith [pow_lt_pow_left₀ hL2a ha.le (by norm_num : 2 ≠ 0)]
    have hq1 : a ^ 3 * L₁ < L₁ ^ 2 * L₂ ^ 2 := by nlinarith
    have h2 : a ^ 3 ≤ L₁ ^ 2 * L₂ := by nlinarith [pow_le_pow_left₀ ha.le hL1a 2]
    have hq2 : a ^ 3 * L₂ ≤ L₁ ^ 2 * L₂ ^ 2 := by nlinarith
    have hq3 : a ^ 2 ≤ L₁ * L₂ := by nlinarith
    have : 0 < L₂ - L₁ := sub_pos.mpr hL12
    have hpos : 0 < B * lam_o ^ 2 * (L₂ - L₁) / (a ^ 3 * L₁ ^ 2 * L₂ ^ 2) := by positivity
    linarith [mul_pos hpos (show 0 < 2 * L₁ ^ 2 * L₂ ^ 2 - a ^ 3 * (L₁ + L₂) +
      2 * a * L₁ * L₂ * (L₁ * L₂ - a ^ 2) by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * a * L₁ * L₂) (sub_nonneg.mpr hq3)])]
  · have hL2a : L₂ ≤ a := (le_div_iff₀' hlo).mp h2a
    have hL12 : L₁ < L₂ := mul_lt_mul_of_pos_left h12 hlo; have hL1a : L₁ < a := hL12.trans_le hL2a
    have h1 : L₁ * L₂ ^ 2 < a ^ 3 := by
      nlinarith [pow_le_pow_left₀ hL2.le hL2a 2, mul_lt_mul_of_pos_right hL1a (sq_pos_of_pos ha)]
    have hq1 : L₁ ^ 2 * L₂ ^ 2 < a ^ 3 * L₁ := by nlinarith
    have h2 : L₁ ^ 2 * L₂ < a ^ 3 := by
      nlinarith [pow_lt_pow_left₀ hL1a hL1.le (by norm_num : 2 ≠ 0),
        mul_le_mul_of_nonneg_left hL2a (sq_nonneg a)]
    have hq2 : L₁ ^ 2 * L₂ ^ 2 < a ^ 3 * L₂ := by nlinarith
    have hq3 : L₁ * L₂ < a ^ 2 := by nlinarith
    have : 0 < L₂ - L₁ := sub_pos.mpr hL12
    have hpos : 0 < B * lam_o ^ 2 * (L₂ - L₁) / (a ^ 3 * L₁ ^ 2 * L₂ ^ 2) := by positivity
    have hneg : 2 * L₁ ^ 2 * L₂ ^ 2 - a ^ 3 * (L₁ + L₂) +
        2 * a * L₁ * L₂ * (L₁ * L₂ - a ^ 2) < 0 := by
      linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * a * L₁ * L₂) (sub_neg.mpr hq3)]
    linarith [mul_neg_of_pos_of_neg hpos hneg]

private lemma ol_wo_optimality {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o) :
    InRegionR1 V Λ w_s μ_s lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o) ∧
      piOlObj V Λ K w_s μ_s μ_o lam_o W_o ≤
        piOlObj V Λ K w_s μ_s μ_o lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o) ∧
      (W_o ≠ optWoOl V Λ K w_s μ_s μ_o lam_o → piOlObj V Λ K w_s μ_s μ_o lam_o W_o <
        piOlObj V Λ K w_s μ_s μ_o lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o)) := by
  obtain ⟨hlo0, hloMax, hWo_ge⟩ := inRegionR1_iff.mp hR1
  have hloΛ := hloMax.trans_lt (lamOMax_pos_and_lt hΛ hw hμs hV).2
  have hWmin := (waitSOl_pos hΛ hw hμs hlo0 hloΛ).trans_le (le_max_left _
    (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))))
  have hopt_ge : max (waitSOl Λ w_s μ_s lam_o)
      (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))) ≤
      optWoOl V Λ K w_s μ_s μ_o lam_o := by rw [optWoOl_def]; exact le_max_right _ _
  have ha_pos : 0 < hatLo Λ K μ_o lam_o := by
    rw [hatLo_def]; exact barLo_pos (Real.sqrt_pos.mpr (mul_pos hΛ hlo0)) hK hμo
  have hfoc : lam_o ^ 2 / Λ = 2 * (K * μ_o ^ 2)⁻¹ * lam_o ^ 3 * (1 + hatLo Λ K μ_o lam_o) /
      (hatLo Λ K μ_o lam_o) ^ 3 := by
    have heq := barLo_eq (Real.sqrt_pos.mpr (mul_pos hΛ hlo0)) hK hμo
    rw [← hatLo_def, Real.sq_sqrt (mul_pos hΛ hlo0).le] at heq
    have := add_pos zero_lt_one ha_pos; field_simp at heq ⊢; linear_combination heq
  have hstrict : W_o ≠ optWoOl V Λ K w_s μ_s μ_o lam_o → piOlObj V Λ K w_s μ_s μ_o lam_o W_o <
      piOlObj V Λ K w_s μ_s μ_o lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o) := fun hne ↦ by
    have hcost : lam_o ^ 2 / Λ * optWoOl V Λ K w_s μ_s μ_o lam_o +
          (K * μ_o ^ 2)⁻¹ * ((optWoOl V Λ K w_s μ_s μ_o lam_o)⁻¹ + lam_o) ^ 2 <
        lam_o ^ 2 / Λ * W_o + (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he : optWoOl V Λ K w_s μ_s μ_o lam_o = hatLo Λ K μ_o lam_o / lam_o := by
          rw [optWoOl_def] at hlt ⊢; rw [← hatWo_def]
          exact max_eq_left (le_of_not_ge fun hle ↦ by rw [max_eq_right hle] at hlt; linarith)
        exact (wo_cost_strict_mono_anti (by positivity) hlo0 ha_pos (hWmin.trans_le hWo_ge)
          (hWmin.trans_le hopt_ge) hfoc).2 hlt he.le
      · exact (wo_cost_strict_mono_anti (by positivity) hlo0 ha_pos (hWmin.trans_le hopt_ge)
          (hWmin.trans_le hWo_ge) hfoc).1
            (by rw [← hatWo_def, optWoOl_def]; exact le_max_left _ _) hgt
    rw [piOlObj_eq hΛ hw hμs hlo0 hloΛ ((le_max_left _ _).trans hWo_ge),
      piOlObj_eq hΛ hw hμs hlo0 hloΛ ((le_max_left _ _).trans hopt_ge)]
    linarith [show lam_o * (V - lam_o * W_o / Λ) = lam_o * V - lam_o ^ 2 / Λ * W_o by ring,
      show lam_o * (V - lam_o * optWoOl V Λ K w_s μ_s μ_o lam_o / Λ) =
        lam_o * V - lam_o ^ 2 / Λ * optWoOl V Λ K w_s μ_s μ_o lam_o by ring]
  exact ⟨inRegionR1_iff.mpr ⟨hlo0, hloMax, hopt_ge⟩,
    (eq_or_ne W_o _).elim (fun h ↦ by rw [h]) fun h ↦ (hstrict h).le, hstrict⟩

private lemma sl_wo_optimality {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hR2 : InRegionR2 V Λ w_s μ_s lam_o W_o) :
    InRegionR2 V Λ w_s μ_s lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o) ∧
      piSlObj V Λ K w_s μ_s μ_o lam_o W_o ≤
        piSlObj V Λ K w_s μ_s μ_o lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o) ∧
      (W_o ≠ optWoSl V Λ K w_s μ_s μ_o lam_o → piSlObj V Λ K w_s μ_s μ_o lam_o W_o <
        piSlObj V Λ K w_s μ_s μ_o lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o)) := by
  obtain ⟨hlo0, hloΛ, hWo_pos, hWo_le⟩ := inRegionR2_iff.mp hR2
  have h2Λ : 0 < 2 * Λ - lam_o := by linarith
  have harg := mul_pos hlo0 (Real.sqrt_pos.mpr (div_pos hΛ h2Λ))
  have ha_pos : 0 < checkLo Λ K μ_o lam_o := by rw [checkLo_def]; exact barLo_pos harg hK hμo
  have hopt_pos : 0 < optWoSl V Λ K w_s μ_s μ_o lam_o := by
    rw [optWoSl_def]
    exact lt_min (by rw [checkWo_def]; exact div_pos ha_pos hlo0) (hWo_pos.trans_le hWo_le)
  have hopt_le : optWoSl V Λ K w_s μ_s μ_o lam_o ≤ min (waitSwitch Λ w_s μ_s lam_o)
      (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) := by rw [optWoSl_def]; exact min_le_right _ _
  have hsw_w₂ := (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ).2
  have hfoc : lam_o * (2 * Λ - lam_o) / Λ =
      2 * (K * μ_o ^ 2)⁻¹ * lam_o ^ 3 * (1 + checkLo Λ K μ_o lam_o) /
        (checkLo Λ K μ_o lam_o) ^ 3 := by
    have heq := barLo_eq harg hK hμo
    rw [← checkLo_def, mul_pow, Real.sq_sqrt (div_pos hΛ h2Λ).le] at heq
    have := add_pos zero_lt_one ha_pos; field_simp at heq ⊢; linear_combination heq
  have hstrict : W_o ≠ optWoSl V Λ K w_s μ_s μ_o lam_o → piSlObj V Λ K w_s μ_s μ_o lam_o W_o <
      piSlObj V Λ K w_s μ_s μ_o lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o) := fun hne ↦ by
    have hcost : lam_o * (2 * Λ - lam_o) / Λ * optWoSl V Λ K w_s μ_s μ_o lam_o +
          (K * μ_o ^ 2)⁻¹ * ((optWoSl V Λ K w_s μ_s μ_o lam_o)⁻¹ + lam_o) ^ 2 <
        lam_o * (2 * Λ - lam_o) / Λ * W_o + (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (wo_cost_strict_mono_anti (by positivity) hlo0 ha_pos hWo_pos hopt_pos hfoc).2
          hlt (by rw [← checkWo_def, optWoSl_def]; exact min_le_left _ _)
      · have he : optWoSl V Λ K w_s μ_s μ_o lam_o = checkLo Λ K μ_o lam_o / lam_o := by
          rw [optWoSl_def] at hgt ⊢; rw [← checkWo_def]
          exact min_eq_left (le_of_not_ge fun hle ↦ by rw [min_eq_right hle] at hgt; linarith)
        exact (wo_cost_strict_mono_anti (by positivity) hlo0 ha_pos hopt_pos hWo_pos hfoc).1
          he.symm.le hgt
    rw [piSlObj_eq hΛ hw hμs hloΛ ((hWo_le.trans (min_le_left _ _)).trans hsw_w₂.le),
      piSlObj_eq hΛ hw hμs hloΛ ((hopt_le.trans (min_le_left _ _)).trans hsw_w₂.le)]
    linarith [show lam_o * (V - lam_o * W_o / Λ) + (Λ - lam_o) * (V - barCs Λ w_s μ_s -
        2 * lam_o * W_o / Λ) = lam_o * V + (Λ - lam_o) * (V - barCs Λ w_s μ_s) -
        lam_o * (2 * Λ - lam_o) / Λ * W_o by ring,
      show lam_o * (V - lam_o * optWoSl V Λ K w_s μ_s μ_o lam_o / Λ) + (Λ - lam_o) *
        (V - barCs Λ w_s μ_s - 2 * lam_o * optWoSl V Λ K w_s μ_s μ_o lam_o / Λ) =
        lam_o * V + (Λ - lam_o) * (V - barCs Λ w_s μ_s) -
        lam_o * (2 * Λ - lam_o) / Λ * optWoSl V Λ K w_s μ_s μ_o lam_o by ring]
  exact ⟨inRegionR2_iff.mpr ⟨hlo0, hloΛ, hopt_pos, hopt_le⟩,
    (eq_or_ne W_o _).elim (fun h ↦ by rw [h]) fun h ↦ (hstrict h).le, hstrict⟩

/-- Equality `piHSub = piH2` after eliminating `W_o` on both branches. -/
theorem piHSub_eq_piH2 {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    piHSub V Λ K w_s μ_s μ_o = piH2 V Λ K w_s μ_s μ_o := by
  obtain ⟨⟨l1, w1, hR1ne⟩, ⟨l2, w2, hR2ne⟩, hbddR1, hbddR2⟩ :=
    r12_nonempty_bdd hΛ hK hw hμs hμo hV
  have hR1ne' := inRegionR1_iff.mp hR1ne; have hR2ne' := inRegionR2_iff.mp hR2ne
  have hR1opt : ∀ lo, 0 < lo → lo ≤ lamOMax V Λ w_s μ_s →
      InRegionR1 V Λ w_s μ_s lo (optWoOl V Λ K w_s μ_s μ_o lo) := fun lo h0 hm ↦
    inRegionR1_iff.mpr ⟨h0, hm, by rw [optWoOl_def]; exact le_max_right _ _⟩
  have hR2opt : ∀ lo, 0 < lo → lo < Λ →
      InRegionR2 V Λ w_s μ_s lo (optWoSl V Λ K w_s μ_s μ_o lo) := fun lo h0 hΛl ↦
    (sl_wo_optimality hΛ hK hw hμs hμo (inRegionR2_iff.mpr ⟨h0, hΛl,
      lt_min ((waitSOl_pos hΛ hw hμs h0 hΛl).trans
        (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs h0 hΛl).1)
        (div_pos (mul_pos hΛ (sub_pos.mpr hV)) (mul_pos two_pos h0)), le_rfl⟩)).1
  have hbdd1 : BddAbove {π | ∃ lo, 0 < lo ∧ lo ≤ lamOMax V Λ w_s μ_s ∧
      π = piOlObj V Λ K w_s μ_s μ_o lo (optWoOl V Λ K w_s μ_s μ_o lo)} :=
    hbddR1.mono fun _ h ↦ by rcases h with ⟨lo, h0, hm, hπ⟩; exact ⟨lo, _, hR1opt lo h0 hm, hπ⟩
  have hbdd2 : BddAbove {π | ∃ lo, 0 < lo ∧ lo < Λ ∧
      π = piSlObj V Λ K w_s μ_s μ_o lo (optWoSl V Λ K w_s μ_s μ_o lo)} :=
    hbddR2.mono fun _ h ↦ by rcases h with ⟨lo, h0, hΛl, hπ⟩; exact ⟨lo, _, hR2opt lo h0 hΛl, hπ⟩
  rw [piHSub_def, piH2_def, piHOl_def, piHSl_def]; congr 1
  · refine le_antisymm (csSup_le_csSup hbddR1 ⟨_, l1, hR1ne'.1, hR1ne'.2.1, rfl⟩
        fun _ ⟨lo, h0, hm, hπ⟩ ↦ ⟨lo, _, hR1opt lo h0 hm, hπ⟩) ?_
    refine csSup_le ⟨_, l1, w1, hR1ne, rfl⟩ fun _ ⟨lo, wo, hR1, hπ⟩ ↦ hπ ▸ ?_
    have hR1' := inRegionR1_iff.mp hR1
    exact (ol_wo_optimality hΛ hK hw hμs hμo hV hR1).2.1.trans
      (le_csSup hbdd1 ⟨lo, hR1'.1, hR1'.2.1, rfl⟩)
  · refine le_antisymm (csSup_le_csSup hbddR2 ⟨_, l2, hR2ne'.1, hR2ne'.2.1, rfl⟩
        fun _ ⟨lo, h0, hΛl, hπ⟩ ↦ ⟨lo, _, hR2opt lo h0 hΛl, hπ⟩) ?_
    refine csSup_le ⟨_, l2, w2, hR2ne, rfl⟩ fun _ ⟨lo, wo, hR2, hπ⟩ ↦ hπ ▸ ?_
    have hR2' := inRegionR2_iff.mp hR2
    exact (sl_wo_optimality hΛ hK hw hμs hμo hR2).2.1.trans
      (le_csSup hbdd2 ⟨lo, hR2'.1, hR2'.2.1, rfl⟩)

/-- Elimination of `W_o` above `barCs`: optimal quadratic-cost hybrid profit reduces to `piHSub`. -/
theorem optProfitHQuad_eq_max_piHSub {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    optProfitHQuad V Λ K w_s μ_s μ_o =
      max (optProfitS V Λ w_s μ_s) (max (optProfitOQuad V Λ K μ_o) (piHSub V Λ K w_s μ_s μ_o)) := by
  rw [piHSub_eq_piH2 hΛ hK hw hμs hμo hV, optProfitHQuad_eq_max_piH2 hΛ hK hw hμs hμo hV]

/-- At any global `IsFeasibleHQuad` maximizer strictly outperforming both single-channel systems,
`W_o` equals `optWoOl` on the `ol` branch or `optWoSl` on the `sl` branch. -/
theorem maximizer_optWo_of_gt_single
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) :
    (InRegionR1 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSOl Λ w_s μ_s lam_o ∧
        W_o = optWoOl V Λ K w_s μ_s μ_o lam_o) ∨
      (InRegionR2 V Λ w_s μ_s lam_o W_o ∧ W_s = waitSSl Λ w_s μ_s lam_o ∧
        W_o = optWoSl V Λ K w_s μ_s μ_o lam_o) := by
  obtain ⟨_, _, hls, _, hbr⟩ := maximizer_structure_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  obtain ⟨_, hred_eq, _, _, _, _⟩ := maximizer_reduced_eq hΛ hK hw hμs hμo hV hfeas hopt hgt
  obtain ⟨_, _, hbddR1, hbddR2⟩ := r12_nonempty_bdd hΛ hK hw hμs hμo hV
  have hpi2_le : piH2 V Λ K w_s μ_s μ_o ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
    rw [optProfitHQuad_eq_max_piH2 hΛ hK hw hμs hμo hV]
    exact (le_max_right _ _).trans (le_max_right _ _)
  rw [piH2_def] at hpi2_le; rcases hbr with ⟨_, hR1, hWs_eq, _, _⟩ | ⟨_, hR2, hWs_eq, _, _⟩
  · refine Or.inl ⟨hR1, hWs_eq, ?_⟩; by_contra hne
    obtain ⟨hR1', _, hlt⟩ := ol_wo_optimality hΛ hK hw hμs hμo hV hR1
    have hlt' := hlt hne; rw [piOlObj_def, ← hls, ← hWs_eq, hred_eq] at hlt'
    linarith [((le_csSup hbddR1 ⟨lam_o, _, hR1', rfl⟩).trans (le_max_left _ _)).trans hpi2_le]
  · refine Or.inr ⟨hR2, hWs_eq, ?_⟩; by_contra hne
    obtain ⟨hR2', _, hlt⟩ := sl_wo_optimality hΛ hK hw hμs hμo hR2
    have hlt' := hlt hne; rw [piSlObj_def, ← hls, ← hWs_eq, hred_eq] at hlt'
    linarith [((le_csSup hbddR2 ⟨lam_o, _, hR2', rfl⟩).trans (le_max_right _ _)).trans hpi2_le]

/-- The reduced hybrid subproblem `piHSub` is monotone nondecreasing in `K`. -/
theorem piHSub_mono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    piHSub V Λ K₁ w_s μ_s μ_o ≤ piHSub V Λ K₂ w_s μ_s μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK
  rw [piHSub_eq_piH2 hΛ hK₁ hw hμs hμo hV, piHSub_eq_piH2 hΛ hK₂ hw hμs hμo hV, piH2_def, piH2_def]
  obtain ⟨⟨l1, w1, hR1ne⟩, ⟨l2, w2, hR2ne⟩, hbdd1, hbdd2⟩ :=
    r12_nonempty_bdd hΛ hK₂ hw hμs hμo hV
  have hstep : ∀ ls ws lo wo, profitHReduced V Λ K₁ w_s μ_s μ_o ls ws lo wo ≤
      profitHReduced V Λ K₂ w_s μ_s μ_o ls ws lo wo := fun ls ws lo wo ↦ by
    rw [profitHReduced_def, profitHReduced_def]; linarith [mul_le_mul_of_nonneg_right
      (inv_anti₀ (mul_pos hK₁ (sq_pos_of_pos hμo)) (mul_le_mul_of_nonneg_right hK (sq_nonneg _)))
      (sq_nonneg (wo⁻¹ + lo))]
  exact max_le_max (csSup_le ⟨_, l1, w1, hR1ne, rfl⟩ fun _ ⟨lo, wo, hR1, hπ⟩ ↦ hπ ▸ (by
      rw [piOlObj_def]
      exact (hstep _ _ _ _).trans (le_csSup hbdd1 ⟨lo, wo, hR1, (piOlObj_def ..).symm⟩)))
    (csSup_le ⟨_, l2, w2, hR2ne, rfl⟩ fun _ ⟨lo, wo, hR2, hπ⟩ ↦ hπ ▸ (by
      rw [piSlObj_def]
      exact (hstep _ _ _ _).trans (le_csSup hbdd2 ⟨lo, wo, hR2, (piSlObj_def ..).symm⟩)))

/-- The reduced hybrid subproblem `piHSub` is antitone (nonincreasing) in `w_s`. -/
theorem piHSub_antitone_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμs : 0 < μ_s)
    (hμo : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) (hV₂ : barCs Λ w₂ μ_s < V) :
    piHSub V Λ K w₂ μ_s μ_o ≤ piHSub V Λ K w₁ μ_s μ_o := by
  have hbar_le : barCs Λ w₁ μ_s ≤ barCs Λ w₂ μ_s :=
    hw.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (barCs_strictMono_w_s hΛ hμs hw₁.le h).le
  have hw₂ := hw₁.trans_le hw; have hV₁ := hbar_le.trans_lt hV₂
  rw [piHSub_eq_piH2 hΛ hK hw₂ hμs hμo hV₂, piHSub_eq_piH2 hΛ hK hw₁ hμs hμo hV₁,
    piH2_def, piH2_def]
  obtain ⟨_, _, hbdd1, hbdd2⟩ := r12_nonempty_bdd hΛ hK hw₁ hμs hμo hV₁
  obtain ⟨⟨l1, x1, hR1ne⟩, ⟨l2, x2, hR2ne⟩, _, _⟩ := r12_nonempty_bdd hΛ hK hw₂ hμs hμo hV₂
  have hlamMax : lamOMax V Λ w₂ μ_s ≤ lamOMax V Λ w₁ μ_s := by
    have hden2 : 0 < V * μ_s - w₂ :=
      (div_pos_iff_of_pos_right (mul_pos two_pos hμs)).mp (v_sub_ws_div_gt hΛ hw₂ hμs hV₂).2.1
    rw [lamOMax_def, lamOMax_def]; apply Real.sqrt_le_sqrt
    linarith [div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4 * Λ)) hμs.le) (sq_pos_of_pos hden2)
      (pow_le_pow_left₀ hden2.le (show V * μ_s - w₂ ≤ V * μ_s - w₁ by linarith) 2)]
  refine max_le (csSup_le ⟨_, l1, x1, hR1ne, rfl⟩ fun _ ⟨lo, wo, hR1, hπ⟩ ↦ ?_)
    (csSup_le ⟨_, l2, x2, hR2ne, rfl⟩ fun _ ⟨lo, wo, hR2, hπ⟩ ↦ ?_)
  · subst hπ; obtain ⟨hlo0, hloM2, hwo2⟩ := inRegionR1_iff.mp hR1
    have hloM1 := hloM2.trans hlamMax
    have hloΛ := hloM1.trans_lt (lamOMax_pos_and_lt hΛ hw₁ hμs hV₁).2
    have hsub : 0 < Λ - lo := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lo := by linarith
    have hw_ol_le : waitSOl Λ w₁ μ_s lo ≤ waitSOl Λ w₂ μ_s lo := by
      rw [waitSOl_def, waitSOl_def]; exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw hΛ.le) (by positivity))
    have hwo_w1 : waitSOl Λ w₁ μ_s lo ≤ wo := hw_ol_le.trans ((le_max_left _ _).trans hwo2)
    have hol_le : piOlObj V Λ K w₂ μ_s μ_o lo wo ≤ piOlObj V Λ K w₁ μ_s μ_o lo wo := by
      rw [piOlObj_eq hΛ hw₂ hμs hlo0 hloΛ ((le_max_left _ _).trans hwo2),
        piOlObj_eq hΛ hw₁ hμs hlo0 hloΛ hwo_w1]
      nlinarith [div_le_div_of_nonneg_right hw hμs.le, Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hadd.le) hsub.le)
          (mul_pos hΛ hμs).le)]
    rcases le_or_gt (min (waitSwitch Λ w₁ μ_s lo) (Λ * (V - barCs Λ w₁ μ_s) / (2 * lo))) wo
        with hge | hlt
    · have hR1' : InRegionR1 V Λ w₁ μ_s lo wo :=
        inRegionR1_iff.mpr ⟨hlo0, hloM1, max_le hwo_w1 hge⟩
      exact (hol_le.trans (le_csSup hbdd1 ⟨lo, wo, hR1', rfl⟩)).trans (le_max_left _ _)
    · have hsw := lt_of_lt_of_le hlt (min_le_left _ _); have hneg := mul_neg_of_pos_of_neg
        (by positivity : 0 < 2 * (Λ - lo) * lo / Λ) (sub_neg.mpr hsw)
      have hdiff := ol_minus_sl_formula (V := V) (W_o := wo) hΛ hw₁ hμs hlo0 hloΛ
      have hol_lt : piOlObj V Λ K w₁ μ_s μ_o lo wo < piSlObj V Λ K w₁ μ_s μ_o lo wo := by
        rw [piOlObj_eq hΛ hw₁ hμs hlo0 hloΛ hwo_w1, piSlObj_eq hΛ hw₁ hμs hloΛ
          (hsw.trans (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw₁ hμs hlo0 hloΛ).2).le]; linarith
      have hR2' : InRegionR2 V Λ w₁ μ_s lo wo := inRegionR2_iff.mpr
        ⟨hlo0, hloΛ, (waitSOl_pos hΛ hw₁ hμs hlo0 hloΛ).trans_le hwo_w1, hlt.le⟩
      exact ((hol_le.trans hol_lt.le).trans (le_csSup hbdd2 ⟨lo, wo, hR2', rfl⟩)).trans
        (le_max_right _ _)
  · subst hπ; obtain ⟨hlo0, hloΛ, hwo_pos, hwo2⟩ := inRegionR2_iff.mp hR2
    have hwo_L1 : wo ≤ Λ * (V - barCs Λ w₁ μ_s) / (2 * lo) := (hwo2.trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΛ.le) (by positivity))
    have hwo_w₂2 := (hwo2.trans (min_le_left _ _)).trans
      (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw₂ hμs hlo0 hloΛ).2.le
    rcases le_or_gt wo (waitSwitch Λ w₁ μ_s lo) with hle | hgt
    · have hsl_le : piSlObj V Λ K w₂ μ_s μ_o lo wo ≤ piSlObj V Λ K w₁ μ_s μ_o lo wo := by
        rw [piSlObj_eq hΛ hw₂ hμs hloΛ hwo_w₂2, piSlObj_eq hΛ hw₁ hμs hloΛ
          (hle.trans (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw₁ hμs hlo0 hloΛ).2.le)]
        nlinarith [show 0 < Λ - lo by linarith]
      have hR2' : InRegionR2 V Λ w₁ μ_s lo wo :=
        inRegionR2_iff.mpr ⟨hlo0, hloΛ, hwo_pos, le_min hle hwo_L1⟩
      exact (hsl_le.trans (le_csSup hbdd2 ⟨lo, wo, hR2', rfl⟩)).trans (le_max_right _ _)
    · have hloM1 := lam_o_lt_lamOMax_of_waitSwitch_lt hΛ hw₁ hμs hV₁ hlo0 hloΛ (hgt.trans_le hwo_L1)
      have hw₀_sw := (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw₁ hμs hlo0 hloΛ).1
      have hdiff := ol_minus_sl_formula (V := V) (W_o := wo) hΛ hw₁ hμs hlo0 hloΛ
      have hsl_lt : piSlObj V Λ K w₂ μ_s μ_o lo wo < piOlObj V Λ K w₁ μ_s μ_o lo wo := by
        rw [piSlObj_eq hΛ hw₂ hμs hloΛ hwo_w₂2,
          piOlObj_eq hΛ hw₁ hμs hlo0 hloΛ (hw₀_sw.trans hgt).le]
        have : 0 < Λ - lo := sub_pos.mpr hloΛ
        linarith [mul_pos (by positivity : 0 < 2 * (Λ - lo) * lo / Λ) (sub_pos.mpr hgt),
          mul_le_mul_of_nonneg_left (show V - barCs Λ w₂ μ_s - 2 * lo * wo / Λ ≤
            V - barCs Λ w₁ μ_s - 2 * lo * wo / Λ by linarith) this.le]
      have hR1' : InRegionR1 V Λ w₁ μ_s lo wo := inRegionR1_iff.mpr
        ⟨hlo0, hloM1.le, max_le (hw₀_sw.trans hgt).le ((min_le_left _ _).trans hgt.le)⟩
      exact (hsl_lt.le.trans (le_csSup hbdd1 ⟨lo, wo, hR1', rfl⟩)).trans (le_max_left _ _)

/-- Quadratic-cost hybrid optimal profit `optProfitHQuad` is monotone nondecreasing in `K`. -/
theorem optProfitHQuad_mono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (hw : 0 ≤ w_s) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    optProfitHQuad V Λ K₁ w_s μ_s μ_o ≤ optProfitHQuad V Λ K₂ w_s μ_s μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK; rw [optProfitHQuad_def, optProfitHQuad_def]
  refine csSup_le (feasibleProfitsHQuad_nonempty V Λ K₁ w_s μ_s μ_o) fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ :=
    mem_feasibleProfitsHQuad_iff.mp hm
  obtain ⟨hsp, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hf
  rcases hO with ⟨_, hko, hlto, hWo_eq, hsq⟩ | hshut
  · have hlo_p : 0 < lo := (hlo ▸ mul_nonneg hΛ (unifProb_nonneg Ao)).eq_or_lt.resolve_left
      fun h0 ↦ by rw [← h0, zero_mul, zero_mul] at hsq; linarith [sq_pos_of_pos hko]
    let wo' := ko ^ 2 / (lo * K₂)
    have hle : profitH w_s ps po ks wo ls lo ≤ profitH w_s ps po ks wo' ls lo := by
      rw [profitH_def, profitH_def, show lo * wo' = ko ^ 2 / K₂ from by dsimp [wo']; field_simp,
        show lo * wo = ko ^ 2 / K₁ from by rw [eq_div_iff hK₁.ne']; linarith]
      linarith [div_le_div_of_nonneg_left (sq_nonneg ko) hK₁ hK]
    exact hle.trans (le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw) ⟨ps, po, ks, wo', ko, ls, lo,
      Ws, Wo, As, Ao, isFeasibleHQuad_iff.mpr ⟨hsp, hls, hlo, hS,
        Or.inl ⟨by dsimp [wo']; positivity, hko, hlto, hWo_eq, by dsimp [wo']; field_simp⟩⟩, rfl⟩)
  · exact le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw) ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo,
      As, Ao, isFeasibleHQuad_iff.mpr ⟨hsp, hls, hlo, hS, Or.inr hshut⟩, rfl⟩

/-- Exact hybrid optimal profit `optProfitH` is monotone nondecreasing in `K`. -/
theorem optProfitH_mono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s)
    (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    optProfitH V Λ K₁ w_s μ_s μ_o ≤ optProfitH V Λ K₂ w_s μ_s μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK; rw [optProfitH_def, optProfitH_def]
  refine csSup_le (feasibleProfitsH_nonempty V Λ K₁ w_s μ_s μ_o) fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ := mem_feasibleProfitsH_iff.mp hm
  obtain ⟨hsp, hls, hlo, hS, hO⟩ := isFeasibleH_iff.mp hf
  rcases hO with ⟨hwo, hko, hlto, hWo_eq, heq⟩ | hshut
  · obtain ⟨hlo_p, hsq, _, _, _⟩ := contractor_quad_cost hK₁ hwo hko heq
    have hkK₁ : ko ≤ K₁ := by rw [heq]; exact mul_le_of_le_one_right hK₁.le (unifProb_le_one _)
    have hkK₂ : ko ≤ K₂ := hkK₁.trans hK
    let wo' := ko ^ 2 / (lo * K₂)
    have heq₂ : ko = K₂ * unifProb {r | r ≤ lo * wo' / ko} := by
      change ko = K₂ * unifProb (Iic _)
      rw [show lo * wo' / ko = ko / K₂ from by dsimp [wo']; field_simp, unifProb_Iic,
        min_eq_left ((div_le_one hK₂).mpr hkK₂), max_eq_right (div_nonneg hko.le hK₂.le)]
      field_simp
    have hle : profitH w_s ps po ks wo ls lo ≤ profitH w_s ps po ks wo' ls lo := by
      rw [profitH_def, profitH_def, show lo * wo' = ko ^ 2 / K₂ from by dsimp [wo']; field_simp]
      linarith [(div_le_div_of_nonneg_left (sq_nonneg ko) hK₁ hK).trans hsq]
    exact hle.trans (le_csSup (feasibleProfitsH_bddAbove hV hΛ hw) ⟨ps, po, ks, wo', ko, ls, lo,
      Ws, Wo, As, Ao, isFeasibleH_iff.mpr ⟨hsp, hls, hlo, hS,
        Or.inl ⟨by dsimp [wo']; positivity, hko, hlto, hWo_eq, heq₂⟩⟩, rfl⟩)
  · exact le_csSup (feasibleProfitsH_bddAbove hV hΛ hw) ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo,
      As, Ao, isFeasibleH_iff.mpr ⟨hsp, hls, hlo, hS, Or.inr hshut⟩, rfl⟩

/-- Quadratic-cost hybrid optimal profit `optProfitHQuad` is antitone in `w_s`. -/
theorem optProfitHQuad_antitone_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    optProfitHQuad V Λ K w₂ μ_s μ_o ≤ optProfitHQuad V Λ K w₁ μ_s μ_o := by
  rw [optProfitHQuad_def, optProfitHQuad_def]
  refine csSup_le (feasibleProfitsHQuad_nonempty V Λ K w₂ μ_s μ_o) fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ :=
    mem_feasibleProfitsHQuad_iff.mp hm
  have hks : 0 ≤ ks := by rcases (isFeasibleHQuad_iff.mp hf).2.2.2.1 with h | h <;> linarith
  exact (by rw [profitH_def, profitH_def]; nlinarith : profitH w₂ ps po ks wo ls lo ≤
    profitH w₁ ps po ks wo ls lo).trans (le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw₁)
      ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩)

/-- Exact hybrid optimal profit `optProfitH` is antitone in `w_s`. -/
theorem optProfitH_antitone_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    optProfitH V Λ K w₂ μ_s μ_o ≤ optProfitH V Λ K w₁ μ_s μ_o := by
  rw [optProfitH_def, optProfitH_def]
  refine csSup_le (feasibleProfitsH_nonempty V Λ K w₂ μ_s μ_o) fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ := mem_feasibleProfitsH_iff.mp hm
  have hks : 0 ≤ ks := by rcases (isFeasibleH_iff.mp hf).2.2.2.1 with h | h <;> linarith
  exact (by rw [profitH_def, profitH_def]; nlinarith : profitH w₂ ps po ks wo ls lo ≤
    profitH w₁ ps po ks wo ls lo).trans (le_csSup (feasibleProfitsH_bddAbove hV hΛ hw₁)
      ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩)

end Papers.arxiv_2411_06793
