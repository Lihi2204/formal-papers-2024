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

/-!
# Consumer Surplus, Labor Welfare, and Social Welfare

Formalizes Section 2 welfare metrics (`consumerSurplusS/O/H`, `laborWelfareS/O/H`,
`socialWelfareS/O/H`) of Lu, Weng, and Xiao (`arXiv:2411.06793`) and proves the decomposition
identity `SW = π + LW + CS` across all three service portfolios.

## Main declarations

- `consumerSurplusS`, `consumerSurplusO`, `consumerSurplusH`, `consumerSurplusS_eq_of_pos`:
  expected consumer surplus under Systems S, O, and Hybrid.
- `laborWelfareS`, `laborWelfareO`, `laborWelfareH`, `laborWelfareS_eq_of_mem_Icc`:
  expected labor welfare for employees and contractors.
- `socialWelfareS`, `socialWelfareO`, `socialWelfareH`, and
  `socialWelfare{S,O,H}_eq_profit_add_laborWelfare_add_consumerSurplus`: total social welfare and
  exact accounting identities.

## Source correspondence

- Section 2 (`sec-model`, `main.tex` lines 407–413) of `arXiv:2411.06793`.

## Formalization notes

- Equation `LW` (`main.tex` line 409) prints `w_o` rather than the hourly earning rate
  `lam_o * w_o / k_o` inside the first integral; `laborWelfareO` uses the hourly rate consistent
  with line 1433 so that `SW = π + LW + CS` holds identically.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- Consumer surplus under System S. -/
def consumerSurplusS (V Λ p_s W_s : ℝ) : ℝ :=
  Λ * unifIntegral (fun θ ↦ max (customerUtility V p_s W_s θ) 0)
/-- Unfolding lemma for `consumerSurplusS`. -/
theorem consumerSurplusS_def (V Λ p_s W_s : ℝ) :
    consumerSurplusS V Λ p_s W_s =
      Λ * unifIntegral (fun θ ↦ max (customerUtility V p_s W_s θ) 0) := rfl
/-- Consumer surplus under System O. -/
def consumerSurplusO (V Λ p_o W_o : ℝ) : ℝ :=
  Λ * unifIntegral (fun θ ↦ max (customerUtility V p_o W_o θ) 0)
/-- Unfolding lemma for `consumerSurplusO`. -/
theorem consumerSurplusO_def (V Λ p_o W_o : ℝ) :
    consumerSurplusO V Λ p_o W_o =
      Λ * unifIntegral (fun θ ↦ max (customerUtility V p_o W_o θ) 0) := rfl

/-- Closed-form evaluation of `consumerSurplusS` when `0 < W_s`. -/
theorem consumerSurplusS_eq_of_pos {V Λ p_s W_s : ℝ} (hW : 0 < W_s) :
    consumerSurplusS V Λ p_s W_s =
      Λ * W_s * ((V - p_s) / W_s * max 0 (min ((V - p_s) / W_s) 1) -
        (max 0 (min ((V - p_s) / W_s) 1)) ^ 2 / 2) := by
  have hfun : (fun θ ↦ max (customerUtility V p_s W_s θ) 0) =
      fun θ ↦ W_s * max ((V - p_s) / W_s - θ) 0 := by
    ext θ; rw [customerUtility_def, mul_max_of_nonneg _ _ hW.le, mul_zero]; congr 1; field_simp
  rw [consumerSurplusS_def, hfun, unifIntegral_def, integral_const_mul, ← unifIntegral_def,
    unifIntegral_sub_posPart]; ring

/-- Consumer surplus under the hybrid model. -/
def consumerSurplusH (V Λ p_s W_s p_o W_o : ℝ) : ℝ :=
  Λ * unifIntegral (fun θ ↦ max (max (customerUtility V p_s W_s θ) (customerUtility V p_o W_o θ)) 0)
/-- Unfolding lemma for `consumerSurplusH`. -/
theorem consumerSurplusH_def (V Λ p_s W_s p_o W_o : ℝ) :
    consumerSurplusH V Λ p_s W_s p_o W_o =
      Λ * unifIntegral
        (fun θ ↦ max (max (customerUtility V p_s W_s θ) (customerUtility V p_o W_o θ)) 0) := rfl

/-- Labor welfare for firm-scheduled employees under System S. -/
def laborWelfareS (w_s k_s : ℝ) : ℝ :=
  k_s * w_s - k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0)
/-- Unfolding lemma for `laborWelfareS`. -/
theorem laborWelfareS_def (w_s k_s : ℝ) :
    laborWelfareS w_s k_s = k_s * w_s - k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0) := rfl
/-- Closed-form evaluation of `laborWelfareS` when `w_s ∈ Set.Icc 0 1`. -/
theorem laborWelfareS_eq_of_mem_Icc {w_s k_s : ℝ} (hw : w_s ∈ Icc 0 1) :
    laborWelfareS w_s k_s = k_s * w_s * (1 - w_s / 2) := by
  rw [laborWelfareS_def, unifIntegral_id_le, min_eq_left hw.2, max_eq_right hw.1]; ring

/-- Labor welfare for self-scheduled contractors under System O. -/
def laborWelfareO (K w_o k_o lam_o : ℝ) : ℝ :=
  K * unifIntegral (fun r ↦ max (lam_o * w_o / k_o - r) 0)
/-- Unfolding lemma for `laborWelfareO`. -/
theorem laborWelfareO_def (K w_o k_o lam_o : ℝ) :
    laborWelfareO K w_o k_o lam_o = K * unifIntegral (fun r ↦ max (lam_o * w_o / k_o - r) 0) := rfl

/-- Total labor welfare under the hybrid model. -/
def laborWelfareH (K w_s k_s w_o k_o lam_o : ℝ) : ℝ :=
  laborWelfareS w_s k_s + laborWelfareO K w_o k_o lam_o
/-- Unfolding lemma for `laborWelfareH`. -/
theorem laborWelfareH_def (K w_s k_s w_o k_o lam_o : ℝ) :
    laborWelfareH K w_s k_s w_o k_o lam_o =
      laborWelfareS w_s k_s + laborWelfareO K w_o k_o lam_o := rfl

/-- Total social welfare under System S. -/
def socialWelfareS (V Λ p_s w_s k_s W_s : ℝ) : ℝ :=
  Λ * unifIntegral (fun θ ↦ if 0 ≤ customerUtility V p_s W_s θ then V - θ * W_s else 0) -
    k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0)
/-- Unfolding lemma for `socialWelfareS`. -/
theorem socialWelfareS_def (V Λ p_s w_s k_s W_s : ℝ) :
    socialWelfareS V Λ p_s w_s k_s W_s =
      Λ * unifIntegral (fun θ ↦ if 0 ≤ customerUtility V p_s W_s θ then V - θ * W_s else 0) -
        k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0) := rfl

/-- Total social welfare under System O. -/
def socialWelfareO (V Λ K p_o w_o k_o lam_o W_o : ℝ) : ℝ :=
  Λ * unifIntegral (fun θ ↦ if 0 ≤ customerUtility V p_o W_o θ then V - θ * W_o else 0) -
    K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0)
/-- Unfolding lemma for `socialWelfareO`. -/
theorem socialWelfareO_def (V Λ K p_o w_o k_o lam_o W_o : ℝ) :
    socialWelfareO V Λ K p_o w_o k_o lam_o W_o =
      Λ * unifIntegral (fun θ ↦ if 0 ≤ customerUtility V p_o W_o θ then V - θ * W_o else 0) -
        K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0) := rfl

/-- Total social welfare under the hybrid model. -/
def socialWelfareH (V Λ K w_s k_s w_o k_o lam_o W_s W_o : ℝ) (A_s A_o : Set ℝ) : ℝ :=
  Λ * unifIntegral (A_s.indicator fun θ ↦ V - θ * W_s) -
    k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0) +
  (Λ * unifIntegral (A_o.indicator fun θ ↦ V - θ * W_o) -
    K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0))
/-- Unfolding lemma for `socialWelfareH`. -/
theorem socialWelfareH_def (V Λ K w_s k_s w_o k_o lam_o W_s W_o : ℝ) (A_s A_o : Set ℝ) :
    socialWelfareH V Λ K w_s k_s w_o k_o lam_o W_s W_o A_s A_o =
      Λ * unifIntegral (A_s.indicator fun θ ↦ V - θ * W_s) -
        k_s * unifIntegral (fun r ↦ if r ≤ w_s then r else 0) +
      (Λ * unifIntegral (A_o.indicator fun θ ↦ V - θ * W_o) -
        K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0)) := rfl

private lemma integrable_unif_indicator_cu {s : Set ℝ} (hs : MeasurableSet s) (V p W : ℝ) :
    Integrable (s.indicator fun θ ↦ customerUtility V p W θ)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  rw [show (s.indicator fun θ ↦ customerUtility V p W θ) = s.indicator fun θ ↦ (V - p) - W * θ
    from by ext θ; by_cases hθ : θ ∈ s <;> simp [hθ, customerUtility_def, mul_comm]]
  exact integrable_unif_indicator_affine s hs (V - p) W

private lemma unifIntegral_indicator_sub_const (s : Set ℝ) (hs : MeasurableSet s) (V p W : ℝ) :
    unifIntegral (s.indicator fun θ ↦ V - θ * W) - p * unifProb s =
      unifIntegral (s.indicator fun θ ↦ customerUtility V p W θ) := by
  have hi1 := integrable_unif_indicator_affine s hs V W
  have hi2 := integrable_unif_indicator_affine s hs p 0
  have h1 : (s.indicator fun θ ↦ V - θ * W) = s.indicator fun θ ↦ V - W * θ := by
    ext θ; by_cases hθ : θ ∈ s <;> simp [hθ, mul_comm]
  have h2 : (s.indicator fun θ ↦ customerUtility V p W θ) =
      fun θ ↦ s.indicator (fun θ ↦ V - W * θ) θ - s.indicator (fun θ ↦ p - 0 * θ) θ := by
    ext θ; by_cases hθ : θ ∈ s <;> simp [hθ, customerUtility_def]; ring
  have hp : unifIntegral (s.indicator fun θ ↦ p - 0 * θ) = p * unifProb s := by
    rw [show (s.indicator fun θ ↦ p - 0 * θ) = s.indicator (fun _ ↦ p) from by ext θ; simp,
      unifIntegral_def, integral_indicator hs, setIntegral_const, smul_eq_mul, Measure.real,
      unifProb_def, mul_comm]; rfl
  rw [h1, ← hp, unifIntegral_def, unifIntegral_def, ← integral_sub hi1 hi2, ← h2]; rfl

private lemma laborWelfareO_eq_sub (K w_o k_o lam_o : ℝ)
    (hO : (k_o ≠ 0 ∧ k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨ (k_o = 0 ∧ lam_o = 0)) :
    laborWelfareO K w_o k_o lam_o =
      lam_o * w_o - K * unifIntegral (fun r ↦ if r ≤ lam_o * w_o / k_o then r else 0) := by
  rw [laborWelfareO_def, unifIntegral_sub_posPart]
  rcases hO with ⟨hk, heq⟩ | ⟨hk0, hlam0⟩
  · rw [unifIntegral_id_le]
    have hKterm : K * (lam_o * w_o / k_o * max 0 (min (lam_o * w_o / k_o) 1)) = lam_o * w_o := by
      have heq' : k_o = K * max 0 (min (lam_o * w_o / k_o) 1) := by
        rw [← unifProb_Iic]; exact heq
      calc K * (lam_o * w_o / k_o * max 0 (min (lam_o * w_o / k_o) 1))
          = (lam_o * w_o / k_o) * (K * max 0 (min (lam_o * w_o / k_o) 1)) := by ring
        _ = (lam_o * w_o / k_o) * k_o := by rw [← heq']
        _ = lam_o * w_o := by field_simp
    rw [mul_sub, hKterm, ← mul_div_assoc]
  · rw [hk0, hlam0, unifIntegral_id_le]; norm_num

private lemma cs_single_eq_indicator {V Λ p W : ℝ} :
    Λ * unifIntegral (fun θ ↦ max (customerUtility V p W θ) 0) =
      Λ * (unifIntegral (({θ | 0 ≤ customerUtility V p W θ}).indicator fun θ ↦ V - θ * W) -
        p * unifProb {θ | 0 ≤ customerUtility V p W θ}) := by
  let s := {θ | 0 ≤ customerUtility V p W θ}
  have hs : MeasurableSet s :=
    measurableSet_le measurable_const (by rw [show customerUtility V p W =
      fun θ ↦ V - p - θ * W from funext (customerUtility_def V p W)]; fun_prop)
  rw [unifIntegral_indicator_sub_const s hs V p W]; congr 1; refine unifIntegral_congr_ae ?_
  filter_upwards with θ; by_cases hθ : 0 ≤ customerUtility V p W θ
  · rw [indicator_of_mem hθ, max_eq_left hθ]
  · rw [indicator_of_notMem hθ, max_eq_right (not_le.mp hθ).le]

private lemma arr_eq_of_active_or_lt {V Λ p k lam W : ℝ}
    (h : lam = arrivalRateS V Λ p W ∨ (k = 0 ∧ lam = 0 ∧ W = 0)) (hact : 0 < k ∨ V < p) :
    lam = arrivalRateS V Λ p W := by
  rcases h with hlam | ⟨hk0, hlam0, hW0⟩
  · exact hlam
  · rcases hact with hkpos | hVp; · linarith
    · have hemp : {θ | 0 ≤ customerUtility V p W θ} = ∅ := by
        ext θ; simp [customerUtility_def, hW0]; linarith
      rw [hlam0, arrivalRateS_def, hemp, unifProb_empty, mul_zero]

/-- Social welfare in System S equals the sum of SP profit, labor welfare, and consumer surplus. -/
theorem socialWelfareS_eq_profit_add_laborWelfare_add_consumerSurplus
    {V Λ μ_s p_s k_s lam_s W_s w_s : ℝ}
    (hfeas : IsFeasibleS V Λ μ_s p_s k_s lam_s W_s) (hactive : 0 < k_s ∨ V < p_s) :
    socialWelfareS V Λ p_s w_s k_s W_s =
      profitS w_s p_s k_s lam_s + laborWelfareS w_s k_s + consumerSurplusS V Λ p_s W_s := by
  have harr := arr_eq_of_active_or_lt
    ((isFeasibleS_iff.mp hfeas).imp (fun h ↦ h.2.2.2) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)) hactive
  classical
  have hif : (fun θ ↦ if 0 ≤ customerUtility V p_s W_s θ then V - θ * W_s else 0) =
      ({θ | 0 ≤ customerUtility V p_s W_s θ}).indicator fun θ ↦ V - θ * W_s := by
    ext θ; simp [indicator_apply]
  rw [socialWelfareS_def, profitS_def, laborWelfareS_def, consumerSurplusS_def,
    cs_single_eq_indicator, harr, arrivalRateS_def, hif]; ring

/-- Social welfare in System O equals the sum of SP profit, labor welfare, and consumer surplus. -/
theorem socialWelfareO_eq_profit_add_laborWelfare_add_consumerSurplus
    {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ}
    (hfeas : IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o) (hactive : 0 < k_o ∨ V < p_o) :
    socialWelfareO V Λ K p_o w_o k_o lam_o W_o =
      profitO p_o w_o lam_o + laborWelfareO K w_o k_o lam_o + consumerSurplusO V Λ p_o W_o := by
  have harr := arr_eq_of_active_or_lt
    ((isFeasibleO_iff.mp hfeas).imp (fun h ↦ h.2.2.2.2.1) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩)) hactive
  have hlw := laborWelfareO_eq_sub K w_o k_o lam_o
    ((isFeasibleO_iff.mp hfeas).imp (fun h ↦ ⟨h.2.1.ne', h.2.2.2.2.2⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
  classical
  have hif : (fun θ ↦ if 0 ≤ customerUtility V p_o W_o θ then V - θ * W_o else 0) =
      ({θ | 0 ≤ customerUtility V p_o W_o θ}).indicator fun θ ↦ V - θ * W_o := by
    ext θ; simp [indicator_apply]
  rw [socialWelfareO_def, profitO_def, hlw, consumerSurplusO_def,
    cs_single_eq_indicator, harr, arrivalRateS_def, hif]; ring

/-- Social welfare in the hybrid model equals profit plus labor welfare plus consumer surplus. -/
theorem socialWelfareH_eq_profit_add_laborWelfare_add_consumerSurplus
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hfeas : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o) :
    socialWelfareH V Λ K w_s k_s w_o k_o lam_o W_s W_o A_s A_o =
      profitH w_s p_s p_o k_s w_o lam_s lam_o +
      laborWelfareH K w_s k_s w_o k_o lam_o + consumerSurplusH V Λ p_s W_s p_o W_o := by
  rcases isFeasibleH_iff.mp hfeas with ⟨hsplit, hls, hlo, _, hO⟩
  have hlw := laborWelfareO_eq_sub K w_o k_o lam_o
    (hO.imp (fun h ↦ ⟨h.2.1.ne', h.2.2.2.2⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
  have hae : (fun θ ↦ max (max (customerUtility V p_s W_s θ) (customerUtility V p_o W_o θ)) 0) =ᵐ[
      TauCeti.Probability.uniformMeasure 0 1] fun θ ↦
      A_s.indicator (fun θ ↦ customerUtility V p_s W_s θ) θ +
        A_o.indicator (fun θ ↦ customerUtility V p_o W_o θ) θ := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
    by_cases hθs : θ ∈ A_s
    · have hθo : θ ∉ A_o := disjoint_left.mp hsplit.2.2.1 hθs
      have hc := hsplit.2.2.2.1 θ hθs
      rw [indicator_of_mem hθs, indicator_of_notMem hθo, add_zero, max_eq_left hc.2,
        max_eq_left hc.1]
    · by_cases hθo : θ ∈ A_o
      · have hc := hsplit.2.2.2.2.1 θ hθo
        rw [indicator_of_notMem hθs, indicator_of_mem hθo, zero_add, max_eq_right hc.2,
          max_eq_left hc.1]
      · have hc := hsplit.2.2.2.2.2 θ (Ioc_subset_Icc_self hθ) hθs hθo
        rw [indicator_of_notMem hθs, indicator_of_notMem hθo, add_zero,
          max_eq_right (max_le hc.1 hc.2)]
  have hcs : consumerSurplusH V Λ p_s W_s p_o W_o =
      Λ * (unifIntegral (A_s.indicator fun θ ↦ V - θ * W_s) - p_s * unifProb A_s) +
      Λ * (unifIntegral (A_o.indicator fun θ ↦ V - θ * W_o) - p_o * unifProb A_o) := by
    rw [consumerSurplusH_def, unifIntegral_congr_ae hae, unifIntegral_def,
      integral_add (integrable_unif_indicator_cu hsplit.1 V p_s W_s)
        (integrable_unif_indicator_cu hsplit.2.1 V p_o W_o), ← unifIntegral_def, ← unifIntegral_def,
      ← unifIntegral_indicator_sub_const A_s hsplit.1 V p_s W_s,
      ← unifIntegral_indicator_sub_const A_o hsplit.2.1 V p_o W_o]; ring
  rw [socialWelfareH_def, profitH_def, laborWelfareH_def, laborWelfareS_def, hlw, hcs, hls, hlo]
  ring

end Papers.arxiv_2411_06793
