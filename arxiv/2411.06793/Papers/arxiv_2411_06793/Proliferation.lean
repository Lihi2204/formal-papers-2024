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

public import Papers.arxiv_2411_06793.HybridSubproblem
public import Papers.arxiv_2411_06793.ComparisonSO
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Service Proliferation: Impacts on Prices, Lead Times, and Consumer Surplus

Formalizes Section 4.2 (`pro:compareTS`, `pro:compareTO`, `main.tex:708-726, 1525-1767`) and
Online Appendix Section EC-1 (`prop-relation`, `main.tex:2040-2043, 2800-2815`) of Lu, Weng, and
Xiao (*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*,
`arXiv:2411.06793`) under standard Lean axioms (`proliferation_compareTS_{quad,exact}`,
`consumerSurplusH_gt_optCSS_of_ol{_exact}`, `proliferation_compareTO_{ol,sl}{_exact}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter MeasureTheory Set
open scoped Topology

/-! ### Exact-to-Quadratic Feasibility Bridge and Standard-Service Proliferation -/

/-- An exact hybrid feasible point with `lam_o * w_o ≤ k_o` satisfies `IsFeasibleHQuad`. -/
theorem IsFeasibleH.to_isFeasibleHQuad_of_le
    {V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hK : 0 < K) (hle : lam_o * w_o ≤ k_o)
    (hf : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o) :
    IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o := by
  obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleH_iff.mp hf
  refine isFeasibleHQuad_iff.mpr ⟨hsplit, hls, hlo, hS, hO.imp ?_ id⟩
  rintro ⟨hwo, hko, hlto, hWo_eq, heq⟩
  obtain ⟨hlo_pos, _, _, _, _⟩ := contractor_quad_cost hK hwo hko heq
  refine ⟨hwo, hko, hlto, hWo_eq, ?_⟩
  have h01 : 0 ≤ lam_o * w_o / k_o ∧ lam_o * w_o / k_o ≤ 1 :=
    ⟨div_nonneg (mul_nonneg hlo_pos.le hwo) hko.le, (div_le_one hko).mpr hle⟩
  change k_o = K * unifProb (Iic _) at heq
  rw [unifProb_Iic, min_eq_left h01.2, max_eq_right h01.1] at heq
  have hmul := congrArg (· * k_o) heq; field_simp at hmul ⊢; linarith

private lemma barCs_lt_of_gt_single {V Λ K w_s μ_s μ_o : ℝ} (hV0 : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hgt : max
      (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) :
    barCs Λ w_s μ_s < V := by
  by_contra hle
  rw [optProfitHQuad_eq_optProfitOQuad_of_le_barCs hV0 hΛ hK hw hμs hμo (not_lt.mp hle)] at hgt
  exact (le_max_right _ _).not_gt hgt

private lemma mul_sqrt_div_eq_sqrt_mul {Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) : Λ * Real.sqrt (w_s / (Λ * μ_s)) = Real.sqrt (Λ * w_s / μ_s) :=
  (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp)

/-- Optimal standard lead time is strictly smaller than the `ol`-branch lead time `waitSOl`. -/
theorem optWaitS_lt_waitSOl {V Λ w_s μ_s lo : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hV : barCs Λ w_s μ_s < V) (hlo0 : 0 < lo) (hloΛ : lo < Λ) :
    optWaitS V Λ w_s μ_s < waitSOl Λ w_s μ_s lo := by
  have hsub : 0 < Λ - lo := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lo := by linarith
  simp only [optWaitS_def, hV.le, ↓reduceIte, waitSOl_def]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (mul_pos hΛ hμs) (by positivity)]
  have hmul : Λ * w_s * (Λ * μ_s) - w_s * (μ_s * (Λ + lo) * (Λ - lo)) = w_s * μ_s * lo ^ 2 := by
    ring
  nlinarith [mul_pos (mul_pos hw hμs) (sq_pos_of_pos hlo0)]

/-- Optimal standard lead time is strictly smaller than the `sl`-branch lead time `waitSSl`. -/
theorem optWaitS_lt_waitSSl {V Λ w_s μ_s lo : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hV : barCs Λ w_s μ_s < V) (hlo0 : 0 < lo) (hloΛ : lo < Λ) :
    optWaitS V Λ w_s μ_s < waitSSl Λ w_s μ_s lo := by
  have hsub : 0 < Λ - lo := sub_pos.mpr hloΛ
  have hsqrt_pos : 0 < Real.sqrt (w_s / (Λ * μ_s)) := Real.sqrt_pos.mpr (by positivity)
  simp only [optWaitS_def, hV.le, ↓reduceIte, waitSSl_def]
  rw [← mul_sqrt_div_eq_sqrt_mul hΛ hw hμs]
  have hlt : 1 < (Λ - lo)⁻¹ * Λ := by rw [← div_eq_inv_mul, lt_div_iff₀ hsub]; linarith
  nlinarith

/-- Proposition `pro:compareTS` (quadratic-cost model): any global hybrid maximizer strictly
outperforming both single-channel optima lowers standard price and lengthens standard wait. -/
theorem proliferation_compareTS_quad
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) :
    p_s < optPriceS V Λ w_s μ_s ∧ optWaitS V Λ w_s μ_s < W_s := by
  have hV := barCs_lt_of_gt_single hV0 hΛ hK hw hμs hμo hgt
  obtain ⟨hlo0, hloΛ, hls_eq, _, hbr⟩ :=
    maximizer_structure_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  have hpS : optPriceS V Λ w_s μ_s = V - optWaitS V Λ w_s μ_s := by
    simp only [optPriceS_def, optWaitS_def, hV.le, ↓reduceIte]
  rcases hbr with ⟨_, _, hWs_eq, hps_eq, _⟩ | ⟨_, hR2, hWs_eq, _, hps_eq⟩
  · have hWlt := hWs_eq ▸ optWaitS_lt_waitSOl hΛ hw hμs hV hlo0 hloΛ; exact ⟨by linarith, hWlt⟩
  · obtain ⟨_, _, hWo0, _⟩ := inRegionR2_iff.mp hR2
    have hsub_ne : Λ - lam_o ≠ 0 := (sub_pos.mpr hloΛ).ne'
    have hlsWs : lam_s * W_s = Λ * optWaitS V Λ w_s μ_s := by
      simp only [hls_eq, hWs_eq, waitSSl_def, optWaitS_def, hV.le, ↓reduceIte]
      rw [← mul_sqrt_div_eq_sqrt_mul hΛ hw hμs]; field_simp
    have hps_rw : p_s = optPriceS V Λ w_s μ_s - lam_o * W_o / Λ := by
      rw [hps_eq, hlsWs, hpS]; field_simp; ring
    exact ⟨by linarith [show 0 < lam_o * W_o / Λ by positivity],
      hWs_eq ▸ optWaitS_lt_waitSSl hΛ hw hμs hV hlo0 hloΛ⟩

/-- Proposition `pro:compareTS` (exact uniform-reservation model). -/
theorem proliferation_compareTS_exact
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hle : lam_o * w_o ≤ k_o) (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) :
    p_s < optPriceS V Λ w_s μ_s ∧ optWaitS V Λ w_s μ_s < W_s :=
  proliferation_compareTS_quad hV0 hΛ hK hw hμs hμo (hfeas.to_isFeasibleHQuad_of_le hK hle) hopt hgt

/-! ### Consumer Surplus Improvement on the `ol` Branch (`prop-relation`) -/

/-- Exact closed-form evaluation of hybrid consumer surplus on the `ol` branch (`W_s < W_o`). -/
theorem consumerSurplusH_ol_eq {V Λ p_s W_s p_o W_o lo : ℝ} (hΛ : 0 < Λ) (hWs : 0 < W_s)
    (hW : W_s < W_o) (hlo0 : 0 < lo) (hloΛ : lo < Λ) (hps : p_s = V - W_s)
    (hpo : p_o = V - (lo * W_o + (Λ - lo) * W_s) / Λ) :
    consumerSurplusH V Λ p_s W_s p_o W_o = Λ * (W_s / 2 + (p_s - p_o) ^ 2 / (2 * (W_o - W_s))) := by
  let θ₁ : ℝ := lo / Λ
  have hθ0 : 0 ≤ θ₁ := (div_pos hlo0 hΛ).le; have hθ1 : θ₁ ≤ 1 := (div_le_one hΛ).mpr hloΛ.le
  have hdiff_pos : 0 < W_o - W_s := sub_pos.mpr hW
  have hp_diff : p_s - p_o = θ₁ * (W_o - W_s) := by rw [hps, hpo]; dsimp [θ₁]; field_simp; ring
  let f : ℝ → ℝ := fun θ ↦ max (max (customerUtility V p_s W_s θ) (customerUtility V p_o W_o θ)) 0
  have hcu (p W : ℝ) : Continuous (customerUtility V p W) := by
    rw [show customerUtility V p W = fun θ ↦ V - p - θ * W from funext (customerUtility_def V p W)]
    fun_prop
  have hf_cont : Continuous f := ((hcu p_s W_s).max (hcu p_o W_o)).max continuous_const
  have hf_split : ∫ θ in (0 : ℝ)..1, f θ = (∫ θ in (0 : ℝ)..θ₁, f θ) + ∫ θ in θ₁..1, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 θ₁) (hf_cont.intervalIntegrable θ₁ 1)).symm
  have hleft_eq : ∫ θ in (0 : ℝ)..θ₁, f θ = ∫ θ in (0 : ℝ)..θ₁, (V - p_o - θ * W_o) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_; rw [uIcc_of_le hθ0] at hθ
    have hθ_le1 : θ ≤ 1 := hθ.2.trans hθ1
    have hus : 0 ≤ customerUtility V p_s W_s θ := by rw [customerUtility_def, hps]; nlinarith
    have huo : customerUtility V p_s W_s θ ≤ customerUtility V p_o W_o θ := by
      rw [customerUtility_def, customerUtility_def]
      nlinarith [mul_le_mul_of_nonneg_right hθ.2 hdiff_pos.le]
    dsimp [f]; rw [max_eq_right huo, max_eq_left (hus.trans huo), customerUtility_def]
  have hright_eq : ∫ θ in θ₁..1, f θ = ∫ θ in θ₁..1, (V - p_s - θ * W_s) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_; rw [uIcc_of_le hθ1] at hθ
    have hus : 0 ≤ customerUtility V p_s W_s θ := by rw [customerUtility_def, hps]; nlinarith [hθ.2]
    have huo : customerUtility V p_o W_o θ ≤ customerUtility V p_s W_s θ := by
      rw [customerUtility_def, customerUtility_def]
      nlinarith [mul_le_mul_of_nonneg_right hθ.1 hdiff_pos.le]
    dsimp [f]; rw [max_eq_left huo, max_eq_left hus, customerUtility_def]
  have heval (a b c W : ℝ) :
      ∫ θ in a..b, (c - θ * W) = (b - a) * c - ((b ^ 2 - a ^ 2) / 2) * W := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun θ : ℝ ↦ θ * W) volume a b :=
      (continuous_id.mul continuous_const).intervalIntegrable a b
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_mul_const, integral_id]
  rw [consumerSurplusH_def, unifIntegral_eq_intervalIntegral]
  change Λ * ∫ θ in (0 : ℝ)..1, f θ = _
  rw [hf_split, hleft_eq, hright_eq, heval, heval,
    show (p_s - p_o) ^ 2 / (2 * (W_o - W_s)) = θ₁ ^ 2 * (W_o - W_s) / 2 by rw [hp_diff]; field_simp,
    show V - p_s = W_s by linarith, show V - p_o = W_s + θ₁ * (W_o - W_s) by linarith]
  ring

/-- Theorem `prop-relation` (quadratic-cost model): on the contractor-longer `ol` branch
(`W_s < W_o`), hybrid consumer surplus strictly exceeds System S optimal consumer surplus. -/
theorem consumerSurplusH_gt_optCSS_of_ol
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) (hWol : W_s < W_o) :
    optCSS V Λ w_s μ_s < consumerSurplusH V Λ p_s W_s p_o W_o := by
  have hV := barCs_lt_of_gt_single hV0 hΛ hK hw hμs hμo hgt
  obtain ⟨hlo0, hloΛ, hls_eq, _, hbr⟩ :=
    maximizer_structure_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  rcases hbr with ⟨_, _, hWs_eq, hps_eq, hpo_eq⟩ | ⟨hWgt, _⟩
  · have hcs_eq := consumerSurplusH_ol_eq hΛ (hWs_eq ▸ waitSOl_pos hΛ hw hμs hlo0 hloΛ) hWol
      hlo0 hloΛ hps_eq (hls_eq ▸ hpo_eq)
    have hcsS : optCSS V Λ w_s μ_s = Λ * (optWaitS V Λ w_s μ_s / 2) := by
      simp only [optCSS_eq_of_ge hΛ hw hμs hV.le, optWaitS_def, hV.le, ↓reduceIte]
      rw [show w_s * Λ / μ_s = Λ * w_s / μ_s from by ring, ← mul_sqrt_div_eq_sqrt_mul hΛ hw hμs]
      ring
    have hWlt := hWs_eq ▸ optWaitS_lt_waitSOl hΛ hw hμs hV hlo0 hloΛ
    have hterm : 0 ≤ (p_s - p_o) ^ 2 / (2 * (W_o - W_s)) := div_nonneg (sq_nonneg _) (by linarith)
    rw [hcs_eq, hcsS]; nlinarith
  · exact absurd hWgt (not_lt.mpr hWol.le)

/-- Theorem `prop-relation` (exact uniform-reservation model). -/
theorem consumerSurplusH_gt_optCSS_of_ol_exact
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hle : lam_o * w_o ≤ k_o) (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) (hWol : W_s < W_o) :
    optCSS V Λ w_s μ_s < consumerSurplusH V Λ p_s W_s p_o W_o :=
  consumerSurplusH_gt_optCSS_of_ol hV0 hΛ hK hw hμs hμo
    (hfeas.to_isFeasibleHQuad_of_le hK hle) hopt hgt hWol

/-! ### First-Order Conditions and Comparison Sets `T_1`, `T_2` (`pro:compareTO`) -/

/-- Interior `L_o = lam_o * W_o` equation on the `ol` branch. -/
def OlOptLoEq (Λ w_s μ_s lam_o L_o : ℝ) : Prop := L_o = Real.sqrt (1 + w_s * Λ / μ_s +
  2 * Real.sqrt (w_s * Λ / μ_s) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
/-- Unfolding lemma for `OlOptLoEq`. -/
theorem olOptLoEq_def (Λ w_s μ_s lam_o L_o : ℝ) : OlOptLoEq Λ w_s μ_s lam_o L_o = (L_o =
    Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1) := by rfl
/-- Simp unfolding characterization for `OlOptLoEq`. -/
@[simp] theorem olOptLoEq_iff {Λ w_s μ_s lam_o L_o : ℝ} : OlOptLoEq Λ w_s μ_s lam_o L_o ↔ L_o =
    Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1 := .rfl

/-- Interior `lam_o` first-order equation on the `ol` branch. -/
def OlOptLamEq (Λ K μ_o lam_o L_o : ℝ) : Prop :=
  L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o / (K * μ_o ^ 2)
/-- Unfolding lemma for `OlOptLamEq`. -/
theorem olOptLamEq_def (Λ K μ_o lam_o L_o : ℝ) :
    OlOptLamEq Λ K μ_o lam_o L_o = (L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o / (K * μ_o ^ 2)) := by rfl
/-- Simp unfolding characterization for `OlOptLamEq`. -/
@[simp] theorem olOptLamEq_iff {Λ K μ_o lam_o L_o : ℝ} :
    OlOptLamEq Λ K μ_o lam_o L_o ↔ L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o / (K * μ_o ^ 2) := .rfl

/-- Interior `L_o = lam_o * W_o` equation on the `sl` branch. -/
def SlOptLoEq (Λ w_s μ_s lam_o L_o : ℝ) : Prop :=
  L_o = (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
    (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o)
/-- Unfolding lemma for `SlOptLoEq`. -/
theorem slOptLoEq_def (Λ w_s μ_s lam_o L_o : ℝ) : SlOptLoEq Λ w_s μ_s lam_o L_o =
    (L_o = (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
      (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o)) := by rfl
/-- Simp unfolding characterization for `SlOptLoEq`. -/
@[simp] theorem slOptLoEq_iff {Λ w_s μ_s lam_o L_o : ℝ} : SlOptLoEq Λ w_s μ_s lam_o L_o ↔
    L_o = (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
      (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o) := .rfl

/-- Interior `lam_o` first-order equation on the `sl` branch. -/
def SlOptLamEq (Λ K μ_o lam_o L_o : ℝ) : Prop :=
  L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o ^ 2 / (K * μ_o ^ 2 * (2 * Λ - lam_o))
/-- Unfolding lemma for `SlOptLamEq`. -/
theorem slOptLamEq_def (Λ K μ_o lam_o L_o : ℝ) : SlOptLamEq Λ K μ_o lam_o L_o =
    (L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o ^ 2 / (K * μ_o ^ 2 * (2 * Λ - lam_o))) := by rfl
/-- Simp unfolding characterization for `SlOptLamEq`. -/
@[simp] theorem slOptLamEq_iff {Λ K μ_o lam_o L_o : ℝ} : SlOptLamEq Λ K μ_o lam_o L_o ↔
    L_o ^ 3 / (1 + L_o) = 2 * Λ * lam_o ^ 2 / (K * μ_o ^ 2 * (2 * Λ - lam_o)) := .rfl

/-- Pointwise condition defining the repaired `ol` comparison set `T_1` at arrival `lam_o`. -/
def InSetT1Cond (V Λ K w_s μ_s μ_o lam_o : ℝ) : Prop :=
  let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
    Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
  0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
  if K ≤ barK V Λ μ_o then let t := barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ)
    (L_o + 1) + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - Real.sqrt (V * Λ + 1)
      ≥ 0 ∧ 2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0
  else let t := barLo Λ K μ_o / Λ
    L_o + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - barLo Λ K μ_o ≥ 0 ∧
      2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0
/-- Unfolding lemma for `InSetT1Cond`. -/
theorem inSetT1Cond_def (V Λ K w_s μ_s μ_o lam_o : ℝ) : InSetT1Cond V Λ K w_s μ_s μ_o lam_o =
    (let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
    0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
    if K ≤ barK V Λ μ_o then let t := barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ)
      (L_o + 1) + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - Real.sqrt (V * Λ + 1)
        ≥ 0 ∧ 2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0
    else let t := barLo Λ K μ_o / Λ
      L_o + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - barLo Λ K μ_o ≥ 0 ∧
        2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0) := by rfl
/-- Simp unfolding characterization for `InSetT1Cond`. -/
@[simp] theorem inSetT1Cond_iff {V Λ K w_s μ_s μ_o lam_o : ℝ} : InSetT1Cond V Λ K w_s μ_s μ_o lam_o
    ↔ (let L_o := Real.sqrt (1 + w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s) * lam_o /
      Real.sqrt (Λ ^ 2 - lam_o ^ 2)) - 1
    0 < lam_o ∧ lam_o < Λ ∧ OlOptLamEq Λ K μ_o lam_o L_o ∧
    if K ≤ barK V Λ μ_o then let t := barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ)
      (L_o + 1) + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - Real.sqrt (V * Λ + 1)
        ≥ 0 ∧ 2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0
    else let t := barLo Λ K μ_o / Λ
      L_o + Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) - barLo Λ K μ_o ≥ 0 ∧
        2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0) := .rfl

/-- Pointwise condition defining the `sl` comparison set `T_2` at arrival `lam_o`. -/
def InSetT2Cond (V Λ K w_s μ_s μ_o lam_o : ℝ) : Prop :=
  let L_o := (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
    (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o)
  0 < lam_o ∧ lam_o < Λ ∧ SlOptLamEq Λ K μ_o lam_o L_o ∧
  if K ≤ barK V Λ μ_o then let t := (Real.sqrt (V * Λ + 1) - 1) / Λ
    2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0
  else let t := barLo Λ K μ_o / Λ
    2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0
/-- Unfolding lemma for `InSetT2Cond`. -/
theorem inSetT2Cond_def (V Λ K w_s μ_s μ_o lam_o : ℝ) : InSetT2Cond V Λ K w_s μ_s μ_o lam_o =
    (let L_o := (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
      (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o)
    0 < lam_o ∧ lam_o < Λ ∧ SlOptLamEq Λ K μ_o lam_o L_o ∧
    if K ≤ barK V Λ μ_o then let t := (Real.sqrt (V * Λ + 1) - 1) / Λ
      2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0
    else let t := barLo Λ K μ_o / Λ
      2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0) := by rfl
/-- Simp unfolding characterization for `InSetT2Cond`. -/
@[simp] theorem inSetT2Cond_iff {V Λ K w_s μ_s μ_o lam_o : ℝ} : InSetT2Cond V Λ K w_s μ_s μ_o lam_o
    ↔ (let L_o := (-(Λ - lam_o) + Real.sqrt ((Λ - lam_o) ^ 2 + (2 * Λ - lam_o) * lam_o *
      (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)))) / (2 * Λ - lam_o)
    0 < lam_o ∧ lam_o < Λ ∧ SlOptLamEq Λ K μ_o lam_o L_o ∧
    if K ≤ barK V Λ μ_o then let t := (Real.sqrt (V * Λ + 1) - 1) / Λ
      2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0
    else let t := barLo Λ K μ_o / Λ
      2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0) := .rfl

/-- Parameter belongs to `T_1` when some `lam_o` satisfies `InSetT1Cond`. -/
def InSetT1 (V Λ K w_s μ_s μ_o : ℝ) : Prop := ∃ lam_o, InSetT1Cond V Λ K w_s μ_s μ_o lam_o
/-- Unfolding lemma for `InSetT1`. -/
theorem inSetT1_def (V Λ K w_s μ_s μ_o : ℝ) :
    InSetT1 V Λ K w_s μ_s μ_o = ∃ lam_o, InSetT1Cond V Λ K w_s μ_s μ_o lam_o := by rfl
/-- Simp unfolding characterization for `InSetT1`. -/
@[simp] theorem inSetT1_iff {V Λ K w_s μ_s μ_o : ℝ} :
    InSetT1 V Λ K w_s μ_s μ_o ↔ ∃ lam_o, InSetT1Cond V Λ K w_s μ_s μ_o lam_o := .rfl

/-- Parameter belongs to `T_2` when some `lam_o` satisfies `InSetT2Cond`. -/
def InSetT2 (V Λ K w_s μ_s μ_o : ℝ) : Prop := ∃ lam_o, InSetT2Cond V Λ K w_s μ_s μ_o lam_o
/-- Unfolding lemma for `InSetT2`. -/
theorem inSetT2_def (V Λ K w_s μ_s μ_o : ℝ) :
    InSetT2 V Λ K w_s μ_s μ_o = ∃ lam_o, InSetT2Cond V Λ K w_s μ_s μ_o lam_o := by rfl
/-- Simp unfolding characterization for `InSetT2`. -/
@[simp] theorem inSetT2_iff {V Λ K w_s μ_s μ_o : ℝ} :
    InSetT2 V Λ K w_s μ_s μ_o ↔ ∃ lam_o, InSetT2Cond V Λ K w_s μ_s μ_o lam_o := .rfl

private lemma hasDerivAt_rev_wo {V Λ K μ_o lam_o W_o : ℝ} (hK : K ≠ 0) (hμo : μ_o ≠ 0)
    (hW0 : W_o ≠ 0) :
    HasDerivAt (fun wo ↦ lam_o * (V - lam_o * wo / Λ) - (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lam_o) ^ 2)
      (-lam_o ^ 2 / Λ + 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3)) W_o := by
  have hinv : W_o * W_o⁻¹ = 1 := mul_inv_cancel₀ hW0
  have h1 : HasDerivAt (fun wo ↦ lam_o * (V - lam_o * wo / Λ)) (-lam_o ^ 2 / Λ) W_o :=
    (((hasDerivAt_const W_o V).sub (((hasDerivAt_const W_o lam_o).mul
      (hasDerivAt_id W_o)).div_const Λ)).const_mul lam_o).congr_deriv (by ring)
  have h2 : HasDerivAt (fun wo ↦ (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lam_o) ^ 2)
      (-2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3)) W_o :=
    ((((hasDerivAt_id W_o).inv hW0).add_const lam_o).pow 2 |>.const_mul
      (K * μ_o ^ 2)⁻¹).congr_deriv (by
        simp only [id_eq, Pi.inv_apply]; field_simp
        linear_combination -2 * hinv - 2 * W_o * lam_o * hinv)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_rev_lo {V Λ K μ_o lam_o W_o : ℝ} (hK : K ≠ 0) (hμo : μ_o ≠ 0)
    (hW0 : W_o ≠ 0) :
    HasDerivAt (fun lo ↦ lo * (V - lo * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lo) ^ 2)
      (V - 2 * lam_o * W_o / Λ - 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o)) lam_o := by
  have hinv : W_o * W_o⁻¹ = 1 := mul_inv_cancel₀ hW0
  have h1 : HasDerivAt (fun lo ↦ lo * (V - lo * W_o / Λ)) (V - 2 * lam_o * W_o / Λ) lam_o :=
    ((hasDerivAt_id lam_o).mul ((hasDerivAt_const lam_o V).sub
      (((hasDerivAt_id lam_o).mul_const W_o).div_const Λ))).congr_deriv
        (by simp only [id_eq, Pi.sub_apply]; ring)
  have h2 : HasDerivAt (fun lo ↦ (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lo) ^ 2)
      (2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o)) lam_o :=
    ((((hasDerivAt_const lam_o W_o⁻¹).add (hasDerivAt_id lam_o)).pow 2).const_mul
      (K * μ_o ^ 2)⁻¹).congr_deriv (by
        simp only [id_eq, Pi.add_apply]; field_simp
        linear_combination 2 * hinv + 2 * W_o * lam_o * hinv)
  exact h1.sub h2

private lemma continuousAt_waitSOl {Λ w_s μ_s lo : ℝ} (hμs : 0 < μ_s) (hloΛ : lo < Λ)
    (hadd : 0 < Λ + lo) : ContinuousAt (waitSOl Λ w_s μ_s) lo := by
  rw [show waitSOl Λ w_s μ_s = fun l ↦ Real.sqrt (Λ * w_s / (μ_s * (Λ + l) * (Λ - l)))
    from funext (waitSOl_def Λ w_s μ_s)]
  exact (continuousAt_const.div ((continuousAt_const.mul (continuousAt_const.add
    continuousAt_id)).mul (continuousAt_const.sub continuousAt_id))
    (mul_pos (mul_pos hμs hadd) (sub_pos.mpr hloΛ)).ne').sqrt

private lemma continuousAt_waitSwitch {Λ w_s μ_s lo : ℝ} (hμs : 0 < μ_s) (hlo0 : 0 < lo)
    (hloΛ : lo < Λ) : ContinuousAt (waitSwitch Λ w_s μ_s) lo := by
  rw [show waitSwitch Λ w_s μ_s = fun l ↦ l⁻¹ * (Real.sqrt (Λ * w_s * (Λ + l) /
    (μ_s * (Λ - l))) - Real.sqrt (Λ * w_s / μ_s)) from funext (waitSwitch_def Λ w_s μ_s)]
  refine (continuousAt_id.inv₀ hlo0.ne').mul (ContinuousAt.sub ?_ continuousAt_const)
  exact ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    (mul_pos hμs (sub_pos.mpr hloΛ)).ne').sqrt

private lemma hasDerivAt_sqrt_of_pos {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (hgx : 0 < g x) :
    HasDerivAt (fun y ↦ Real.sqrt (g y)) (g' / (2 * Real.sqrt (g x))) x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcont : ContinuousAt (fun t ↦ g (x + t)) 0 :=
    (by simpa using hg.continuousAt : ContinuousAt g (x + 0)).comp
      (continuousAt_const.add continuousAt_id)
  have hden_lim : Tendsto (fun t ↦ Real.sqrt (g (x + t)) + Real.sqrt (g x))
      (𝓝[≠] 0) (𝓝 (2 * Real.sqrt (g x))) := by
    have ht : Tendsto (fun t ↦ Real.sqrt (g (x + t)) + Real.sqrt (g x)) (𝓝 0)
        (𝓝 (Real.sqrt (g x) + Real.sqrt (g x))) := by
      simpa using hcont.sqrt.tendsto.add tendsto_const_nhds
    rw [← two_mul] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hslope_lim : Tendsto (fun t : ℝ ↦ (t⁻¹ * (g (x + t) - g x)) /
      (Real.sqrt (g (x + t)) + Real.sqrt (g x))) (𝓝[≠] 0) (𝓝 (g' / (2 * Real.sqrt (g x)))) :=
    (hg.tendsto_slope_zero.congr fun t ↦ by simp [smul_eq_mul]).div hden_lim
      (by positivity : 2 * Real.sqrt (g x) ≠ 0)
  refine hslope_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by simpa using hgx)))]
    with t ht
  have hs1 := Real.sq_sqrt ht.le; have hs2 := Real.sq_sqrt hgx.le
  have hsum_ne : Real.sqrt (g (x + t)) + Real.sqrt (g x) ≠ 0 := by positivity
  rw [smul_eq_mul, show g (x + t) - g x = (Real.sqrt (g (x + t)) + Real.sqrt (g x)) *
    (Real.sqrt (g (x + t)) - Real.sqrt (g x)) by nlinarith [hs1, hs2],
    mul_div_assoc, mul_div_cancel_left₀ _ hsum_ne]

/-- Interior first-order optimality conditions on the `ol` branch (`main.tex` Case 1). -/
theorem ol_fod_derivs {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ)
    (hW : waitSOl Λ w_s μ_s lam_o < W_o)
    (hmaxW : IsLocalMax (fun wo ↦ piOlObj V Λ K w_s μ_s μ_o lam_o wo) W_o)
    (hmaxL : IsLocalMax (fun lo ↦ piOlObj V Λ K w_s μ_s μ_o lo W_o) lam_o) :
    (-lam_o ^ 2 / Λ + 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) = 0) ∧
    (-2 * lam_o * W_o / Λ - 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) + w_s / μ_s +
      2 * Real.sqrt (w_s / (Λ * μ_s)) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2) = 0) ∧
    OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
  have hWo0 : 0 < W_o := (waitSOl_pos hΛ hw hμs hlo0 hloΛ).trans hW
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hpi_wo : ∀ᶠ wo in 𝓝 W_o, piOlObj V Λ K w_s μ_s μ_o lam_o wo =
      lam_o * (V - lam_o * wo / Λ) - (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lam_o) ^ 2 +
        (Λ - lam_o) * (V - w_s / μ_s) -
        2 * Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) :=
    Filter.Eventually.mono (Ioi_mem_nhds hW) fun wo hwo ↦ piOlObj_eq hΛ hw hμs hlo0 hloΛ hwo.le
  have hfod1 : -lam_o ^ 2 / Λ + 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) = 0 :=
    hmaxW.hasDerivAt_eq_zero (((((hasDerivAt_rev_wo hK.ne' hμo.ne' hWo0.ne').add_const
      _).sub_const _).congr_deriv (by ring)).congr_of_eventuallyEq hpi_wo)
  have hpi_lo : ∀ᶠ lo in 𝓝 lam_o, piOlObj V Λ K w_s μ_s μ_o lo W_o =
      lo * (V - lo * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lo) ^ 2 + (Λ - lo) * (V - w_s / μ_s) -
        2 * Real.sqrt (w_s / (Λ * μ_s)) * Real.sqrt (Λ ^ 2 - lo ^ 2) := by
    filter_upwards [Ioo_mem_nhds hlo0 hloΛ,
      (continuousAt_waitSOl hμs hloΛ hadd).eventually (Iio_mem_nhds hW)] with lo ⟨hl0, hlΛ⟩ hwl
    rw [piOlObj_eq hΛ hw hμs hl0 hlΛ hwl.le,
      show w_s * (Λ + lo) * (Λ - lo) / (Λ * μ_s) = w_s / (Λ * μ_s) * (Λ ^ 2 - lo ^ 2) by ring,
      Real.sqrt_mul (by positivity), mul_assoc]
  have hd_lo : HasDerivAt (fun lo ↦ piOlObj V Λ K w_s μ_s μ_o lo W_o)
      (-2 * lam_o * W_o / Λ - 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) + w_s / μ_s +
        2 * Real.sqrt (w_s / (Λ * μ_s)) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2)) lam_o := by
    have h3 : HasDerivAt (fun lo ↦ (Λ - lo) * (V - w_s / μ_s)) (-(V - w_s / μ_s)) lam_o :=
      (((hasDerivAt_const lam_o Λ).sub (hasDerivAt_id lam_o)).mul_const _).congr_deriv (by ring)
    have hsq : HasDerivAt (fun lo ↦ Λ ^ 2 - lo ^ 2) (-2 * lam_o) lam_o :=
      ((hasDerivAt_const lam_o (Λ ^ 2)).sub ((hasDerivAt_id lam_o).pow 2)).congr_deriv
        (by simp only [id_eq]; ring)
    have h4 : HasDerivAt (fun lo ↦ 2 * Real.sqrt (w_s / (Λ * μ_s)) * Real.sqrt (Λ ^ 2 - lo ^ 2))
        (-2 * Real.sqrt (w_s / (Λ * μ_s)) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2)) lam_o :=
      ((hasDerivAt_sqrt_of_pos hsq (by nlinarith [mul_pos hsub hadd])).const_mul
        (2 * Real.sqrt (w_s / (Λ * μ_s)))).congr_deriv (by ring)
    exact ((((hasDerivAt_rev_lo hK.ne' hμo.ne' hWo0.ne').add h3).sub h4).congr_deriv
      (by ring)).congr_of_eventuallyEq hpi_lo
  have hfod2 := hmaxL.hasDerivAt_eq_zero hd_lo
  have h1 : 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) = lam_o ^ 2 / Λ := by
    rw [neg_div] at hfod1; linarith
  have hL1 : 1 + lam_o * W_o ≠ 0 := by positivity
  refine ⟨hfod1, hfod2, olOptLoEq_iff.mpr ?_, olOptLamEq_iff.mpr ?_⟩
  · have hsub1 : 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) = (lam_o * W_o) ^ 2 / Λ := by
      rw [show 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) =
        2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) * W_o ^ 2 by field_simp, h1]; ring
    have h_eq : -2 * lam_o * W_o / Λ - (lam_o * W_o) ^ 2 / Λ + w_s / μ_s +
        2 * Real.sqrt (w_s / (Λ * μ_s)) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2) = 0 := by
      linarith [hfod2, hsub1]
    have hrad_ne : Real.sqrt (Λ ^ 2 - lam_o ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by nlinarith [mul_pos hsub hadd])).ne'
    have hsq_eq : (lam_o * W_o + 1) ^ 2 = 1 + w_s * Λ / μ_s +
        2 * Real.sqrt (w_s * Λ / μ_s) * lam_o / Real.sqrt (Λ ^ 2 - lam_o ^ 2) := by
      rw [show Real.sqrt (w_s * Λ / μ_s) = Λ * Real.sqrt (w_s / (Λ * μ_s)) by
        rw [mul_comm w_s Λ, mul_sqrt_div_eq_sqrt_mul hΛ hw hμs]]
      field_simp at h_eq ⊢; linear_combination -h_eq
    rw [← hsq_eq, Real.sqrt_sq (by positivity)]; ring
  · field_simp at h1 ⊢; exact h1.symm

/-- Interior global maximizer on `InRegionR1` satisfies `OlOptLoEq` and `OlOptLamEq`. -/
theorem ol_fod_of_interior_globalMax {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hlo0 : 0 < lam_o) (hloMax : lam_o < lamOMax V Λ w_s μ_s)
    (hWo : max (waitSOl Λ w_s μ_s lam_o)
      (min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o))) < W_o)
    (hmax : ∀ lo wo, InRegionR1 V Λ w_s μ_s lo wo →
      piOlObj V Λ K w_s μ_s μ_o lo wo ≤ piOlObj V Λ K w_s μ_s μ_o lam_o W_o) :
    OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
  have hloΛ := hloMax.trans (lamOMax_pos_and_lt hΛ hw hμs hV).2
  have hmaxW : IsLocalMax (fun wo ↦ piOlObj V Λ K w_s μ_s μ_o lam_o wo) W_o :=
    Filter.Eventually.mono (Ioi_mem_nhds hWo) fun wo hwo ↦
      hmax lam_o wo (inRegionR1_iff.mpr ⟨hlo0, hloMax.le, hwo.le⟩)
  have hB_cont : ContinuousAt (fun lo ↦ max (waitSOl Λ w_s μ_s lo)
      (min (waitSwitch Λ w_s μ_s lo) (Λ * (V - barCs Λ w_s μ_s) / (2 * lo)))) lam_o :=
    (continuousAt_waitSOl hμs hloΛ (by linarith)).max ((continuousAt_waitSwitch hμs hlo0 hloΛ).min
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)))
  have hmaxL : IsLocalMax (fun lo ↦ piOlObj V Λ K w_s μ_s μ_o lo W_o) lam_o := by
    filter_upwards [Ioo_mem_nhds hlo0 hloMax, hB_cont.eventually (Iio_mem_nhds hWo)] with
      lo ⟨hl0, hlMax⟩ hBlo
    exact hmax lo W_o (inRegionR1_iff.mpr ⟨hl0, hlMax.le, hBlo.le⟩)
  exact (ol_fod_derivs hΛ hK hw hμs hμo hlo0 hloΛ (lt_of_le_of_lt (le_max_left _ _) hWo)
    hmaxW hmaxL).2.2

/-- Interior first-order optimality conditions on the `sl` branch (`main.tex` Case 2). -/
theorem sl_fod_derivs {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ)
    (hW0 : 0 < W_o) (hW : W_o < waitSSl Λ w_s μ_s lam_o)
    (hmaxW : IsLocalMax (fun wo ↦ piSlObj V Λ K w_s μ_s μ_o lam_o wo) W_o)
    (hmaxL : IsLocalMax (fun lo ↦ piSlObj V Λ K w_s μ_s μ_o lo W_o) lam_o) :
    (2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) - lam_o * (2 * Λ - lam_o) / Λ = 0) ∧
    (-2 * (Λ - lam_o) * W_o / Λ - 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) +
      w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)) = 0) ∧
    SlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ SlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have h2Λ : 0 < 2 * Λ - lam_o := by linarith
  have hpi_wo : ∀ᶠ wo in 𝓝 W_o, piSlObj V Λ K w_s μ_s μ_o lam_o wo =
      lam_o * (V - lam_o * wo / Λ) - (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lam_o) ^ 2 +
        (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * wo / Λ) :=
    Filter.Eventually.mono (Iio_mem_nhds hW) fun wo hwo ↦ piSlObj_eq hΛ hw hμs hloΛ hwo.le
  have hd_wo : HasDerivAt (fun wo ↦ piSlObj V Λ K w_s μ_s μ_o lam_o wo)
      (2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) - lam_o * (2 * Λ - lam_o) / Λ) W_o := by
    have h3 : HasDerivAt (fun wo ↦ (Λ - lam_o) * (V - barCs Λ w_s μ_s - 2 * lam_o * wo / Λ))
        (-2 * (Λ - lam_o) * lam_o / Λ) W_o :=
      (((hasDerivAt_const W_o _).sub (((hasDerivAt_const W_o (2 * lam_o)).mul
        (hasDerivAt_id W_o)).div_const Λ)).const_mul _).congr_deriv (by ring)
    exact (((hasDerivAt_rev_wo hK.ne' hμo.ne' hW0.ne').add h3).congr_deriv
      (by ring)).congr_of_eventuallyEq hpi_wo
  have hfod1 := hmaxW.hasDerivAt_eq_zero hd_wo
  have hwait_cont : ContinuousAt (waitSSl Λ w_s μ_s) lam_o := by
    rw [show waitSSl Λ w_s μ_s = fun l ↦ (Λ - l)⁻¹ * Real.sqrt (Λ * w_s / μ_s)
      from funext (waitSSl_def Λ w_s μ_s)]
    exact ((continuousAt_const.sub continuousAt_id).inv₀ hsub.ne').mul continuousAt_const
  have hpi_lo : ∀ᶠ lo in 𝓝 lam_o, piSlObj V Λ K w_s μ_s μ_o lo W_o =
      lo * (V - lo * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lo) ^ 2 +
        (Λ - lo) * (V - barCs Λ w_s μ_s - 2 * lo * W_o / Λ) := by
    filter_upwards [Iio_mem_nhds hloΛ, hwait_cont.eventually (Ioi_mem_nhds hW)] with lo hlΛ hwl
    exact piSlObj_eq hΛ hw hμs hlΛ hwl.le
  have hd_lo : HasDerivAt (fun lo ↦ piSlObj V Λ K w_s μ_s μ_o lo W_o)
      (-2 * (Λ - lam_o) * W_o / Λ - 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) +
        w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s))) lam_o := by
    have h3 : HasDerivAt (fun lo ↦ (Λ - lo) * (V - barCs Λ w_s μ_s - 2 * lo * W_o / Λ))
        (-(V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ) - 2 * (Λ - lam_o) * W_o / Λ) lam_o :=
      (((hasDerivAt_const lam_o Λ).sub (hasDerivAt_id lam_o)).mul ((hasDerivAt_const lam_o
        (V - barCs Λ w_s μ_s)).sub (((hasDerivAt_const lam_o 2).mul (hasDerivAt_id lam_o)).mul_const
          W_o |>.div_const Λ))).congr_deriv
        (by simp only [id_eq, Pi.sub_apply, Pi.mul_apply]; ring)
    exact (((hasDerivAt_rev_lo hK.ne' hμo.ne' hW0.ne').add h3).congr_deriv
      (by rw [barCs_def]; ring)).congr_of_eventuallyEq hpi_lo
  have hfod2 := hmaxL.hasDerivAt_eq_zero hd_lo
  have h1 : 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) = lam_o * (2 * Λ - lam_o) / Λ :=
    sub_eq_zero.mp hfod1
  have hL1 : 1 + lam_o * W_o ≠ 0 := by positivity
  refine ⟨hfod1, hfod2, slOptLoEq_iff.mpr ?_, slOptLamEq_iff.mpr ?_⟩
  · have hsub1 : 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) =
        (2 * Λ - lam_o) * (lam_o * W_o) ^ 2 / (Λ * lam_o) := by
      rw [show 2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o) =
        2 * (1 + lam_o * W_o) / (K * μ_o ^ 2 * W_o ^ 3) * W_o ^ 2 by field_simp, h1]; field_simp
    have h_eq : -2 * (Λ - lam_o) * W_o / Λ - (2 * Λ - lam_o) * (lam_o * W_o) ^ 2 / (Λ * lam_o) +
        w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)) = 0 := by linarith [hfod2, hsub1]
    have hsq_eq : ((2 * Λ - lam_o) * (lam_o * W_o) + (Λ - lam_o)) ^ 2 = (Λ - lam_o) ^ 2 +
        (2 * Λ - lam_o) * lam_o * (w_s * Λ / μ_s + 2 * Real.sqrt (w_s * Λ / μ_s)) := by
      rw [show Real.sqrt (w_s * Λ / μ_s) = Λ * Real.sqrt (w_s / (Λ * μ_s)) by
        rw [mul_comm w_s Λ, mul_sqrt_div_eq_sqrt_mul hΛ hw hμs]]
      field_simp at h_eq ⊢
      have h_eq' := congrArg (lam_o * (2 * Λ - lam_o) * ·) h_eq
      linear_combination -h_eq'
    rw [← hsq_eq, Real.sqrt_sq (by positivity), eq_div_iff h2Λ.ne']; ring
  · field_simp at h1 ⊢; exact h1.symm

/-- Interior global maximizer on `InRegionR2` satisfies `SlOptLoEq` and `SlOptLamEq`. -/
theorem sl_fod_of_interior_globalMax {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o)
    (hloΛ : lam_o < Λ) (hWo0 : 0 < W_o)
    (hWo : W_o < min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)))
    (hmax : ∀ lo wo, InRegionR2 V Λ w_s μ_s lo wo →
      piSlObj V Λ K w_s μ_s μ_o lo wo ≤ piSlObj V Λ K w_s μ_s μ_o lam_o W_o) :
    SlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ SlOptLamEq Λ K μ_o lam_o (lam_o * W_o) := by
  have hW_lt : W_o < waitSSl Λ w_s μ_s lam_o := (lt_of_lt_of_le hWo (min_le_left _ _)).trans
    (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ).2
  have hmaxW : IsLocalMax (fun wo ↦ piSlObj V Λ K w_s μ_s μ_o lam_o wo) W_o :=
    Filter.Eventually.mono (Ioo_mem_nhds hWo0 hWo) fun wo ⟨h0, hlt⟩ ↦
      hmax lam_o wo (inRegionR2_iff.mpr ⟨hlo0, hloΛ, h0, hlt.le⟩)
  have hB_cont : ContinuousAt (fun lo ↦ min (waitSwitch Λ w_s μ_s lo)
      (Λ * (V - barCs Λ w_s μ_s) / (2 * lo))) lam_o :=
    (continuousAt_waitSwitch hμs hlo0 hloΛ).min
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity))
  have hmaxL : IsLocalMax (fun lo ↦ piSlObj V Λ K w_s μ_s μ_o lo W_o) lam_o := by
    filter_upwards [Ioo_mem_nhds hlo0 hloΛ, hB_cont.eventually (Ioi_mem_nhds hWo)] with
      lo ⟨hl0, hlΛ⟩ hBlo
    exact hmax lo W_o (inRegionR2_iff.mpr ⟨hl0, hlΛ, hWo0, hBlo.le⟩)
  exact (sl_fod_derivs hΛ hK hw hμs hμo hlo0 hloΛ hWo0 hW_lt hmaxW hmaxL).2.2

/-- Equivalence between `p_o ≤ optPriceO ∧ optWaitO ≤ W_o` and `InSetT1Cond` on the interior
`ol` branch (`main.tex` lines 1666–1687, with Erratum 6 repaired). -/
theorem compareTO_ol_iff {V Λ K w_s μ_s μ_o p_o lam_o W_s W_o : ℝ} (hV0 : 0 < V)
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o)
    (hloΛ : lam_o < Λ) (hWs : W_s = waitSOl Λ w_s μ_s lam_o) (hW : W_s < W_o)
    (hpo : p_o = V - (lam_o * W_o + (Λ - lam_o) * W_s) / Λ)
    (hLo : OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o))
    (hLam : OlOptLamEq Λ K μ_o lam_o (lam_o * W_o)) :
    (p_o ≤ optPriceO V Λ K μ_o ∧ optWaitO V Λ K μ_o ≤ W_o) ↔ InSetT1Cond V Λ K w_s μ_s μ_o lam_o :=
by
  have hsub : 0 < Λ - lam_o := sub_pos.mpr hloΛ; have hadd : 0 < Λ + lam_o := by linarith
  have hWo0 : 0 < W_o := (hWs ▸ waitSOl_pos hΛ hw hμs hlo0 hloΛ).trans hW
  have hrad : (Λ - lam_o) * W_s = Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o))) := by
    rw [hWs, waitSOl_def]; exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp)
  have hpo' : p_o = V - (lam_o * W_o +
      Real.sqrt (w_s * Λ * (Λ - lam_o) / (μ_s * (Λ + lam_o)))) / Λ := by rw [hpo, hrad]
  have hwait_eq (t : ℝ) (ht : 0 ≤ t) :
      t ≤ W_o ↔ 2 * Λ / (K * μ_o ^ 2) - lam_o ^ 2 * t ^ 3 / (lam_o * t + 1) ≥ 0 := by
    have ht_eq : t ≤ W_o ↔ lam_o * t ≤ lam_o * W_o :=
      ⟨fun h ↦ mul_le_mul_of_nonneg_left h hlo0.le, fun h ↦ le_of_mul_le_mul_left h hlo0⟩
    rw [ht_eq, ← barLo_ratio_strictMono.le_iff_le (mul_nonneg hlo0.le ht)
      (mul_pos hlo0 hWo0).le, olOptLamEq_iff.mp hLam, ge_iff_le, sub_nonneg,
      show (lam_o * t) ^ 3 / (1 + lam_o * t) = lam_o * (lam_o ^ 2 * t ^ 3 / (lam_o * t + 1)) by
        ring, show 2 * Λ * lam_o / (K * μ_o ^ 2) = lam_o * (2 * Λ / (K * μ_o ^ 2)) by ring]
    exact ⟨fun h ↦ le_of_mul_le_mul_left h hlo0, fun h ↦ mul_le_mul_of_nonneg_left h hlo0.le⟩
  have h1 (a b : ℝ) : V - a / Λ ≤ V - b / Λ ↔ b ≤ a := by
    rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right hΛ]
  rw [inSetT1Cond_iff]; dsimp only; rw [← olOptLoEq_iff.mp hLo]
  simp only [hlo0, hloΛ, hLam, true_and]
  split_ifs with hKbar
  · have ht_nn : 0 ≤ barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ) := by
      have := (barK_pos hV0 hΛ hμo).le; have := (one_lt_sqrt_mul_add_one hV0 hΛ).le; positivity
    rw [optPriceO_eq_of_le hV0 hΛ hμo hKbar, hpo', optWaitO_eq_barK_of_le hV0 hΛ hμo hKbar,
      hwait_eq _ ht_nn, h1]
    exact ⟨fun ⟨hp, hw'⟩ ↦ ⟨by linarith, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨by linarith, hw'⟩⟩
  · have hbarK : barK V Λ μ_o ≤ K := (not_le.mp hKbar).le
    rw [optPriceO_eq_of_ge hbarK, hpo', optWaitO_eq_of_ge hbarK,
      hwait_eq _ (div_pos (barLo_pos hΛ hK hμo) hΛ).le, h1]
    exact ⟨fun ⟨hp, hw'⟩ ↦ ⟨by linarith, hw'⟩, fun ⟨hp, hw'⟩ ↦ ⟨by linarith, hw'⟩⟩

/-- Equivalence between `optPriceO ≤ p_o ∧ W_o ≤ optWaitO` and `InSetT2Cond` on the interior
`sl` branch (`main.tex` lines 1736–1763). -/
theorem compareTO_sl_iff {V Λ K w_s μ_s μ_o p_o lam_o W_o : ℝ} (hV0 : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) (hWo0 : 0 < W_o)
    (hpo : p_o = V - W_o) (hLo : SlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o))
    (hLam : SlOptLamEq Λ K μ_o lam_o (lam_o * W_o)) :
    (optPriceO V Λ K μ_o ≤ p_o ∧ W_o ≤ optWaitO V Λ K μ_o) ↔ InSetT2Cond V Λ K w_s μ_s μ_o lam_o :=
by
  have h2Λ : 0 < 2 * Λ - lam_o := by linarith
  have hwait_eq (t : ℝ) (ht : 0 ≤ t) :
      W_o ≤ t ↔ 2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o)) - lam_o * t ^ 3 / (lam_o * t + 1) ≤ 0 := by
    have ht_eq : W_o ≤ t ↔ lam_o * W_o ≤ lam_o * t :=
      ⟨fun h ↦ mul_le_mul_of_nonneg_left h hlo0.le, fun h ↦ le_of_mul_le_mul_left h hlo0⟩
    rw [ht_eq, ← barLo_ratio_strictMono.le_iff_le (mul_pos hlo0 hWo0).le
      (mul_nonneg hlo0.le ht), slOptLamEq_iff.mp hLam, sub_nonpos,
      show (lam_o * t) ^ 3 / (1 + lam_o * t) = lam_o ^ 2 * (lam_o * t ^ 3 / (lam_o * t + 1)) by
        ring, show 2 * Λ * lam_o ^ 2 / (K * μ_o ^ 2 * (2 * Λ - lam_o)) =
        lam_o ^ 2 * (2 * Λ / (K * μ_o ^ 2 * (2 * Λ - lam_o))) by ring]
    exact ⟨fun h ↦ le_of_mul_le_mul_left h (sq_pos_of_pos hlo0),
      fun h ↦ mul_le_mul_of_nonneg_left h (sq_nonneg lam_o)⟩
  rw [inSetT2Cond_iff]; dsimp only; rw [← slOptLoEq_iff.mp hLo]
  simp only [hlo0, hloΛ, hLam, true_and]
  split_ifs with hKbar
  · have ht_nn : 0 ≤ (Real.sqrt (V * Λ + 1) - 1) / Λ :=
      div_nonneg (sub_pos.mpr (one_lt_sqrt_mul_add_one hV0 hΛ)).le hΛ.le
    rw [optPriceO_eq_of_le hV0 hΛ hμo hKbar, hpo, optWaitO_eq_barK_of_le hV0 hΛ hμo hKbar,
      ← hwait_eq _ ht_nn]
    refine ⟨fun ⟨hp, _⟩ ↦ by linarith, fun hle ↦ ⟨by linarith, hle.trans ?_⟩⟩
    rw [show barK V Λ μ_o * (Real.sqrt (V * Λ + 1) - 1) / (K * Λ) =
      (barK V Λ μ_o / K) * ((Real.sqrt (V * Λ + 1) - 1) / Λ) from by ring]
    exact le_mul_of_one_le_left ht_nn ((one_le_div hK).mpr hKbar)
  · have hbarK : barK V Λ μ_o ≤ K := (not_le.mp hKbar).le
    rw [optPriceO_eq_of_ge hbarK, hpo, optWaitO_eq_of_ge hbarK,
      ← hwait_eq _ (div_pos (barLo_pos hΛ hK hμo) hΛ).le]
    exact ⟨fun ⟨hp, _⟩ ↦ by linarith, fun hle ↦ ⟨by linarith, hle⟩⟩

private lemma checkLo_lt_hatLo {Λ K μ_o lam_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hμo : 0 < μ_o) (hlo0 : 0 < lam_o) (hloΛ : lam_o < Λ) :
    checkLo Λ K μ_o lam_o < hatLo Λ K μ_o lam_o := by
  have h2Λ : 0 < 2 * Λ - lam_o := by linarith
  have ha1 : 0 < lam_o * Real.sqrt (Λ / (2 * Λ - lam_o)) := by positivity
  have ha2 : 0 < Real.sqrt (Λ * lam_o) := by positivity
  have hcheck_pos : 0 < checkLo Λ K μ_o lam_o := by rw [checkLo_def]; exact barLo_pos ha1 hK hμo
  rw [hatLo_def, ← barLo_lt_iff ha2 hK hμo hcheck_pos.le, checkLo_def, barLo_eq ha1 hK hμo,
    mul_pow, Real.sq_sqrt (div_nonneg hΛ.le h2Λ.le), Real.sq_sqrt (mul_pos hΛ hlo0).le]
  refine div_lt_div_of_pos_right ?_ (mul_pos hK (sq_pos_of_pos hμo))
  rw [mul_lt_mul_iff_right₀ two_pos, mul_div_assoc', div_lt_iff₀ h2Λ]; nlinarith [mul_pos hΛ hlo0]

private lemma barLo_hfoc {Λ K μ_o lam_o d arg : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμo : 0 < μ_o)
    (hlo : 0 < lam_o) (hd : 0 < d) (harg : 0 < arg) (harg2 : arg ^ 2 = lam_o ^ 2 * Λ / d) :
    lam_o * d / Λ = 2 * (K * μ_o ^ 2)⁻¹ * lam_o ^ 3 * (1 + barLo arg K μ_o) /
      (barLo arg K μ_o) ^ 3 := by
  have ha_pos := barLo_pos harg hK hμo; have ha_eq := barLo_eq harg hK hμo
  rw [harg2] at ha_eq; have : 1 + barLo arg K μ_o ≠ 0 := by linarith
  field_simp at ha_eq ⊢; linear_combination ha_eq

private lemma wo_quad_gt_opt {A B lam_o a W : ℝ} (hB : 0 < B) (hlo : 0 < lam_o) (ha : 0 < a)
    (hW : 0 < W) (hne : W ≠ a / lam_o) (hfoc : A = 2 * B * lam_o ^ 3 * (1 + a) / a ^ 3) :
    A * (a / lam_o) + B * ((a / lam_o)⁻¹ + lam_o) ^ 2 < A * W + B * (W⁻¹ + lam_o) ^ 2 := by
  have hne' : lam_o * W - a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne ((eq_div_iff hlo.ne').mpr (by linarith))
  have hdiff : (A * W + B * (W⁻¹ + lam_o) ^ 2) -
      (A * (a / lam_o) + B * ((a / lam_o)⁻¹ + lam_o) ^ 2) =
      B * lam_o ^ 2 * (lam_o * W - a) ^ 2 * (2 * (1 + a) * (lam_o * W) + a) /
        (a ^ 3 * (lam_o * W) ^ 2) := by rw [hfoc]; field_simp; ring
  have hnum : 0 < B * lam_o ^ 2 * (lam_o * W - a) ^ 2 * (2 * (1 + a) * (lam_o * W) + a) := by
    positivity
  linarith [div_pos hnum (by positivity : 0 < a ^ 3 * (lam_o * W) ^ 2)]

private lemma piOlObj_eq_lin {V Λ K w_s μ_s μ_o lo wo : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hlo0 : 0 < lo) (hloΛ : lo < Λ) (hwo : waitSOl Λ w_s μ_s lo ≤ wo) :
    piOlObj V Λ K w_s μ_s μ_o lo wo = lo * V + (Λ - lo) * (V - w_s / μ_s) -
      2 * Real.sqrt (w_s * (Λ + lo) * (Λ - lo) / (Λ * μ_s)) -
      (lo ^ 2 / Λ * wo + (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lo) ^ 2) := by
  rw [piOlObj_eq hΛ hw hμs hlo0 hloΛ hwo]; ring

private lemma piSlObj_eq_lin {V Λ K w_s μ_s μ_o lo wo : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hloΛ : lo < Λ) (hwo : wo ≤ waitSSl Λ w_s μ_s lo) :
    piSlObj V Λ K w_s μ_s μ_o lo wo = lo * V + (Λ - lo) * (V - barCs Λ w_s μ_s) -
      (lo * (2 * Λ - lo) / Λ * wo + (K * μ_o ^ 2)⁻¹ * (wo⁻¹ + lo) ^ 2) := by
  rw [piSlObj_eq hΛ hw hμs hloΛ hwo]; ring

private lemma piOlObj_sub_piSlObj {V Λ K w_s μ_s μ_o lo wo : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hlo0 : 0 < lo) (hloΛ : lo < Λ) (h1 : waitSOl Λ w_s μ_s lo ≤ wo)
    (h2 : wo ≤ waitSSl Λ w_s μ_s lo) :
    piOlObj V Λ K w_s μ_s μ_o lo wo - piSlObj V Λ K w_s μ_s μ_o lo wo =
      2 * (Λ - lo) * lo / Λ * (wo - waitSwitch Λ w_s μ_s lo) := by
  rw [piOlObj_eq hΛ hw hμs hlo0 hloΛ h1, piSlObj_eq hΛ hw hμs hloΛ h2]
  linarith [ol_minus_sl_formula (V := V) (W_o := wo) hΛ hw hμs hlo0 hloΛ]

private lemma piOlObj_le_optProfitHQuad {V Λ K w_s μ_s μ_o lo wo : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hR1 : InRegionR1 V Λ w_s μ_s lo wo) :
    piOlObj V Λ K w_s μ_s μ_o lo wo ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
  rw [optProfitHQuad_eq_max_piH2 hΛ hK hw hμs hμo hV, piH2_def]
  exact (le_csSup (r12_nonempty_bdd hΛ hK hw hμs hμo hV).2.2.1 ⟨lo, wo, hR1, rfl⟩).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma piSlObj_le_optProfitHQuad {V Λ K w_s μ_s μ_o lo wo : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V)
    (hR2 : InRegionR2 V Λ w_s μ_s lo wo) :
    piSlObj V Λ K w_s μ_s μ_o lo wo ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
  rw [optProfitHQuad_eq_max_piH2 hΛ hK hw hμs hμo hV, piH2_def]
  exact (le_csSup (r12_nonempty_bdd hΛ hK hw hμs hμo hV).2.2.2 ⟨lo, wo, hR2, rfl⟩).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private lemma ol_maximizer_interior {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hV0 : 0 < V)
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V) (hR1 : InRegionR1 V Λ w_s μ_s lam_o W_o)
    (hWo_eq : W_o = optWoOl V Λ K w_s μ_s μ_o lam_o) (hmax : piOlObj V Λ K w_s μ_s μ_o lam_o W_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) :
    lam_o < lamOMax V Λ w_s μ_s ∧
      min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) < W_o := by
  obtain ⟨hlo0, hloMax, hWo_ge⟩ := inRegionR1_iff.mp hR1
  have hloΛ := hloMax.trans_lt (lamOMax_pos_and_lt hΛ hw hμs hV).2
  have hWo0 : 0 < W_o := (waitSOl_pos hΛ hw hμs hlo0 hloΛ).trans_le ((le_max_left _ _).trans hWo_ge)
  have hgtO : optProfitOQuad V Λ K μ_o < piOlObj V Λ K w_s μ_s μ_o lam_o W_o :=
    hmax ▸ (le_max_right _ _).trans_lt hgt
  have hpi2 := pi2_le_optProfitOQuad hV0.le hΛ hK hμo hlo0 hloΛ.le hWo0
  refine ⟨lt_of_le_of_ne hloMax fun heq ↦ ?_, lt_of_le_of_ne ((le_max_right _ _).trans hWo_ge)
    fun heq ↦ ?_⟩
  · have hden : 0 < V * μ_s - w_s :=
      (div_pos_iff_of_pos_right (mul_pos two_pos hμs)).mp (v_sub_ws_div_gt hΛ hw hμs hV).2.1
    set D := V * μ_s - w_s; have hD_ne : D ≠ 0 := hden.ne'
    have hpos := (lamOMax_pos_and_lt hΛ hw hμs hV).1; rw [lamOMax_def, Real.sqrt_pos] at hpos
    have hdiff_eq : Λ ^ 2 - lam_o ^ 2 = 4 * Λ * w_s * μ_s / D ^ 2 := by
      rw [heq, lamOMax_def, Real.sq_sqrt hpos.le]; ring
    have hsq : w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s) = (2 * w_s / D) ^ 2 := by
      rw [show w_s * (Λ + lam_o) * (Λ - lam_o) = w_s * (Λ ^ 2 - lam_o ^ 2) by ring, hdiff_eq]
      field_simp; ring
    have hmul : ((Λ - lam_o) * D / μ_s - 2 * (2 * w_s / D)) * ((Λ + lam_o) * (μ_s * D)) =
        -4 * lam_o * w_s * μ_s := by
      have : (Λ ^ 2 - lam_o ^ 2) * D ^ 2 = 4 * Λ * w_s * μ_s := by
        rw [hdiff_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hD_ne)]
      calc _ = (Λ ^ 2 - lam_o ^ 2) * D ^ 2 - 4 * w_s * μ_s * (Λ + lam_o) := by field_simp; ring
        _ = -4 * lam_o * w_s * μ_s := by rw [this]; ring
    have hneg : (Λ - lam_o) * (V - w_s / μ_s) -
        2 * Real.sqrt (w_s * (Λ + lam_o) * (Λ - lam_o) / (Λ * μ_s)) < 0 := by
      rw [hsq, Real.sqrt_sq (by positivity),
        show (Λ - lam_o) * (V - w_s / μ_s) = (Λ - lam_o) * D / μ_s by dsimp [D]; field_simp]
      have h4 : 0 < 4 * lam_o * w_s * μ_s := by positivity
      exact neg_of_mul_neg_left (by rw [hmul]; linarith) (by positivity)
    rw [piOlObj_eq hΛ hw hμs hlo0 hloΛ ((le_max_left _ _).trans hWo_ge)] at hgtO; linarith
  · have hR2 : InRegionR2 V Λ w_s μ_s lam_o W_o :=
      inRegionR2_iff.mpr ⟨hlo0, hloΛ, hWo0, heq.symm.le⟩
    have hW_sw : W_o ≤ waitSwitch Λ w_s μ_s lam_o := heq.symm.le.trans (min_le_left _ _)
    have hW_w2 : W_o ≤ waitSSl Λ w_s μ_s lam_o :=
      hW_sw.trans (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ).2.le
    have hdiff := piOlObj_sub_piSlObj (V := V) (K := K) (μ_o := μ_o) hΛ hw hμs hlo0 hloΛ
      ((le_max_left _ _).trans hWo_ge) hW_w2
    rcases hW_sw.eq_or_lt with hsw_eq | hsw_lt
    · have heq_obj : piOlObj V Λ K w_s μ_s μ_o lam_o W_o = piSlObj V Λ K w_s μ_s μ_o lam_o W_o := by
        rw [← hsw_eq] at hdiff; linarith
      have hlt_sl : checkWo Λ K μ_o lam_o < W_o :=
        (show checkWo Λ K μ_o lam_o < hatWo Λ K μ_o lam_o by
          rw [checkWo_def, hatWo_def]
          exact div_lt_div_of_pos_right (checkLo_lt_hatLo hΛ hK hμo hlo0 hloΛ) hlo0).trans_le
          (by rw [hWo_eq, optWoOl_def]; exact le_max_left _ _)
      have h2Λ : 0 < 2 * Λ - lam_o := by linarith
      have ha1 : 0 < lam_o * Real.sqrt (Λ / (2 * Λ - lam_o)) := by positivity
      have ha_pos : 0 < checkLo Λ K μ_o lam_o := by rw [checkLo_def]; exact barLo_pos ha1 hK hμo
      have hopt_eq : optWoSl V Λ K w_s μ_s μ_o lam_o = checkLo Λ K μ_o lam_o / lam_o := by
        rw [optWoSl_def, heq, ← checkWo_def]; exact min_eq_left hlt_sl.le
      have hopt_lt : optWoSl V Λ K w_s μ_s μ_o lam_o < W_o := by
        rw [hopt_eq, ← checkWo_def]; exact hlt_sl
      have hfoc := barLo_hfoc hΛ hK hμo hlo0 h2Λ ha1 (by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hΛ.le h2Λ.le)]; ring)
      rw [← checkLo_def] at hfoc
      have hcost := wo_quad_gt_opt (by positivity) hlo0 ha_pos hWo0
        (by rw [← hopt_eq]; exact hopt_lt.ne') hfoc
      rw [← hopt_eq] at hcost
      have h_imp : piSlObj V Λ K w_s μ_s μ_o lam_o W_o <
          piSlObj V Λ K w_s μ_s μ_o lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o) := by
        rw [piSlObj_eq_lin hΛ hw hμs hloΛ hW_w2,
          piSlObj_eq_lin hΛ hw hμs hloΛ (hopt_lt.le.trans hW_w2)]; linarith
      have hR2_opt : InRegionR2 V Λ w_s μ_s lam_o (optWoSl V Λ K w_s μ_s μ_o lam_o) :=
        inRegionR2_iff.mpr ⟨hlo0, hloΛ, hopt_eq ▸ div_pos ha_pos hlo0,
          by rw [optWoSl_def]; exact min_le_right _ _⟩
      linarith [piSlObj_le_optProfitHQuad hΛ hK hw hμs hμo hV hR2_opt]
    · have hlt_obj : piOlObj V Λ K w_s μ_s μ_o lam_o W_o < piSlObj V Λ K w_s μ_s μ_o lam_o W_o := by
        linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * (Λ - lam_o) * lam_o / Λ)
          (sub_neg.mpr hsw_lt)]
      linarith [piSlObj_le_optProfitHQuad hΛ hK hw hμs hμo hV hR2]

private lemma sl_maximizer_interior {V Λ K w_s μ_s μ_o lam_o W_o : ℝ} (hV0 : 0 < V)
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V) (hR2 : InRegionR2 V Λ w_s μ_s lam_o W_o)
    (hWo_eq : W_o = optWoSl V Λ K w_s μ_s μ_o lam_o) (hmax : piSlObj V Λ K w_s μ_s μ_o lam_o W_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) :
    W_o < min (waitSwitch Λ w_s μ_s lam_o) (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) := by
  obtain ⟨hlo0, hloΛ, hWo0, hWo_le⟩ := inRegionR2_iff.mp hR2
  refine lt_of_le_of_ne hWo_le fun heq ↦ ?_
  have hgtO : optProfitOQuad V Λ K μ_o < piSlObj V Λ K w_s μ_s μ_o lam_o W_o :=
    hmax ▸ (le_max_right _ _).trans_lt hgt
  have hpi2 := pi2_le_optProfitOQuad hV0.le hΛ hK hμo hlo0 hloΛ.le hWo0
  have hW_w2 : W_o ≤ waitSSl Λ w_s μ_s lam_o := (hWo_le.trans (min_le_left _ _)).trans
    (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ).2.le
  rcases lt_or_ge W_o (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) with hlt_L | hge_L
  · have hW_sw : W_o = waitSwitch Λ w_s μ_s lam_o :=
      le_antisymm (hWo_le.trans (min_le_left _ _)) (by
        rcases min_cases (waitSwitch Λ w_s μ_s lam_o)
          (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · linarith
        · exfalso; linarith)
    have hsw_lt := hW_sw ▸ hlt_L
    have hloMax := lam_o_lt_lamOMax_of_waitSwitch_lt hΛ hw hμs hV hlo0 hloΛ hsw_lt
    have hw0_sw := (waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ).1
    have hdiff := piOlObj_sub_piSlObj (V := V) (K := K) (μ_o := μ_o) hΛ hw hμs hlo0 hloΛ
      (hW_sw ▸ hw0_sw.le) hW_w2
    have heq_obj : piSlObj V Λ K w_s μ_s μ_o lam_o W_o = piOlObj V Λ K w_s μ_s μ_o lam_o W_o := by
      rw [← hW_sw] at hdiff; linarith
    have hlt_hat : W_o < hatWo Λ K μ_o lam_o :=
      (show W_o ≤ checkWo Λ K μ_o lam_o by
        rw [hWo_eq, optWoSl_def]; exact min_le_left _ _).trans_lt (by
          rw [checkWo_def, hatWo_def]; exact div_lt_div_of_pos_right
            (checkLo_lt_hatLo hΛ hK hμo hlo0 hloΛ) hlo0)
    have hmin_eq : min (waitSwitch Λ w_s μ_s lam_o)
        (Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o)) = W_o := heq.symm
    have hmax1 : max (waitSOl Λ w_s μ_s lam_o) W_o = W_o := max_eq_right (hW_sw ▸ hw0_sw.le)
    have hopt_eq : optWoOl V Λ K w_s μ_s μ_o lam_o = hatLo Λ K μ_o lam_o / lam_o := by
      rw [optWoOl_def, hmin_eq, hmax1, max_eq_left hlt_hat.le, hatWo_def]
    have hopt_gt : W_o < optWoOl V Λ K w_s μ_s μ_o lam_o := by
      rw [hopt_eq, ← hatWo_def]; exact hlt_hat
    have ha2 : 0 < Real.sqrt (Λ * lam_o) := by positivity
    have ha_pos : 0 < hatLo Λ K μ_o lam_o := by rw [hatLo_def]; exact barLo_pos ha2 hK hμo
    have hopt_ge_w0 : waitSOl Λ w_s μ_s lam_o ≤ optWoOl V Λ K w_s μ_s μ_o lam_o := by
      rw [optWoOl_def]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hfoc := barLo_hfoc hΛ hK hμo hlo0 hlo0 ha2
      (by rw [Real.sq_sqrt (mul_pos hΛ hlo0).le]; field_simp)
    rw [← hatLo_def, show lam_o * lam_o / Λ = lam_o ^ 2 / Λ by ring] at hfoc
    have hcost := wo_quad_gt_opt (by positivity) hlo0 ha_pos hWo0
      (by rw [← hopt_eq]; exact hopt_gt.ne) hfoc
    rw [← hopt_eq] at hcost
    have h_imp : piOlObj V Λ K w_s μ_s μ_o lam_o W_o <
        piOlObj V Λ K w_s μ_s μ_o lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o) := by
      rw [piOlObj_eq_lin hΛ hw hμs hlo0 hloΛ (hW_sw ▸ hw0_sw.le),
        piOlObj_eq_lin hΛ hw hμs hlo0 hloΛ hopt_ge_w0]; linarith
    have hR1_opt : InRegionR1 V Λ w_s μ_s lam_o (optWoOl V Λ K w_s μ_s μ_o lam_o) :=
      inRegionR1_iff.mpr ⟨hlo0, hloMax.le, by rw [optWoOl_def]; exact le_max_right _ _⟩
    linarith [piOlObj_le_optProfitHQuad hΛ hK hw hμs hμo hV hR1_opt]
  · have hEqL : W_o = Λ * (V - barCs Λ w_s μ_s) / (2 * lam_o) :=
      le_antisymm (hWo_le.trans (min_le_right _ _)) hge_L
    rw [piSlObj_eq hΛ hw hμs hloΛ hW_w2] at hgtO
    rw [show V - barCs Λ w_s μ_s - 2 * lam_o * W_o / Λ = 0 by rw [hEqL]; field_simp; ring,
      mul_zero, add_zero] at hgtO; linarith

/-- Theorem `pro:compareTO` (part a, quadratic-cost model): any global hybrid maximizer on the
`ol` branch (`W_s < W_o`) strictly beating single-channel optima satisfies the interior `ol`
first-order conditions and reduces the on-demand price while lengthening its lead time iff
`InSetT1Cond` holds. -/
theorem proliferation_compareTO_ol
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) (hWol : W_s < W_o) :
    OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      ((p_o ≤ optPriceO V Λ K μ_o ∧ optWaitO V Λ K μ_o ≤ W_o) ↔
        InSetT1Cond V Λ K w_s μ_s μ_o lam_o) := by
  have hV := barCs_lt_of_gt_single hV0 hΛ hK hw hμs hμo hgt
  obtain ⟨hlo0, hloΛ, hls_eq, _, hbr⟩ :=
    maximizer_structure_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  obtain ⟨_, hred_eq, _, _, _, _⟩ := maximizer_reduced_eq hΛ hK hw hμs hμo hV hfeas hopt hgt
  have hopt_wo := maximizer_optWo_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  rcases hbr with ⟨_, hR1, hWs_eq, _, hpo_eq⟩ | ⟨hWgt, _⟩
  · have hWo_eq : W_o = optWoOl V Λ K w_s μ_s μ_o lam_o := by
      rcases hopt_wo with ⟨_, _, h⟩ | ⟨_, hWs', _⟩
      · exact h
      · have hwait := waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ
        exfalso; linarith [hWs_eq, hWs', hwait.1, hwait.2]
    have hpi_eq : piOlObj V Λ K w_s μ_s μ_o lam_o W_o = optProfitHQuad V Λ K w_s μ_s μ_o := by
      rw [piOlObj_def, ← hls_eq, ← hWs_eq, hred_eq]
    obtain ⟨hloMax, hmin_lt⟩ := ol_maximizer_interior hV0 hΛ hK hw hμs hμo hV hR1 hWo_eq hpi_eq hgt
    obtain ⟨hLo, hLam⟩ := ol_fod_of_interior_globalMax hΛ hK hw hμs hμo hV hlo0 hloMax
      (max_lt (hWs_eq ▸ hWol) hmin_lt) fun lo wo hR1' ↦
        (piOlObj_le_optProfitHQuad hΛ hK hw hμs hμo hV hR1').trans_eq hpi_eq.symm
    exact ⟨hLo, hLam, compareTO_ol_iff hV0 hΛ hK hw hμs hμo hlo0 hloΛ hWs_eq hWol
      (hls_eq ▸ hpo_eq) hLo hLam⟩
  · exact absurd hWgt (not_lt.mpr hWol.le)

/-- Theorem `pro:compareTO` (part a, exact uniform-reservation model). -/
theorem proliferation_compareTO_ol_exact
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hle : lam_o * w_o ≤ k_o) (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) (hWol : W_s < W_o) :
    OlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ OlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      ((p_o ≤ optPriceO V Λ K μ_o ∧ optWaitO V Λ K μ_o ≤ W_o) ↔
        InSetT1Cond V Λ K w_s μ_s μ_o lam_o) :=
  proliferation_compareTO_ol hV0 hΛ hK hw hμs hμo
    (hfeas.to_isFeasibleHQuad_of_le hK hle) hopt hgt hWol

/-- Theorem `pro:compareTO` (part b, quadratic-cost model): any global hybrid maximizer on the
`sl` branch (`W_o < W_s`) strictly beating single-channel optima satisfies the interior `sl`
first-order conditions and increases the on-demand price while shortening its lead time iff
`InSetT2Cond` holds. -/
theorem proliferation_compareTO_sl
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o = optProfitHQuad V Λ K w_s μ_s μ_o)
    (hgt : max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
      optProfitHQuad V Λ K w_s μ_s μ_o) (hWsl : W_o < W_s) :
    SlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ SlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      ((optPriceO V Λ K μ_o ≤ p_o ∧ W_o ≤ optWaitO V Λ K μ_o) ↔
        InSetT2Cond V Λ K w_s μ_s μ_o lam_o) := by
  have hV := barCs_lt_of_gt_single hV0 hΛ hK hw hμs hμo hgt
  obtain ⟨hlo0, hloΛ, hls_eq, _, hbr⟩ :=
    maximizer_structure_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  obtain ⟨_, hred_eq, _, _, _, _⟩ := maximizer_reduced_eq hΛ hK hw hμs hμo hV hfeas hopt hgt
  have hopt_wo := maximizer_optWo_of_gt_single hΛ hK hw hμs hμo hV hfeas hopt hgt
  rcases hbr with ⟨hWgt, _⟩ | ⟨_, hR2, hWs_eq, hpo_eq, _⟩
  · exact absurd hWgt (not_lt.mpr hWsl.le)
  · have hWo_eq : W_o = optWoSl V Λ K w_s μ_s μ_o lam_o := by
      rcases hopt_wo with ⟨_, hWs', _⟩ | ⟨_, _, h⟩
      · have hwait := waitSOl_lt_waitSwitch_lt_waitSSl hΛ hw hμs hlo0 hloΛ
        exfalso; linarith [hWs_eq, hWs', hwait.1, hwait.2]
      · exact h
    have hWo0 : 0 < W_o := (inRegionR2_iff.mp hR2).2.2.1
    have hpi_eq : piSlObj V Λ K w_s μ_s μ_o lam_o W_o = optProfitHQuad V Λ K w_s μ_s μ_o := by
      rw [piSlObj_def, ← hls_eq, ← hWs_eq, hred_eq]
    obtain ⟨hLo, hLam⟩ := sl_fod_of_interior_globalMax hΛ hK hw hμs hμo hlo0 hloΛ hWo0
      (sl_maximizer_interior hV0 hΛ hK hw hμs hμo hV hR2 hWo_eq hpi_eq hgt) fun lo wo hR2' ↦
        (piSlObj_le_optProfitHQuad hΛ hK hw hμs hμo hV hR2').trans_eq hpi_eq.symm
    exact ⟨hLo, hLam, compareTO_sl_iff hV0 hΛ hK hμo hlo0 hloΛ hWo0 hpo_eq hLo hLam⟩

/-- Theorem `pro:compareTO` (part b, exact uniform-reservation model). -/
theorem proliferation_compareTO_sl_exact
    {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV0 : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hfeas : IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o)
    (hle : lam_o * w_o ≤ k_o) (hopt : profitH w_s p_s p_o k_s w_o lam_s lam_o =
      optProfitHQuad V Λ K w_s μ_s μ_o) (hgt : max (optProfitS V Λ w_s μ_s)
      (optProfitOQuad V Λ K μ_o) < optProfitHQuad V Λ K w_s μ_s μ_o) (hWsl : W_o < W_s) :
    SlOptLoEq Λ w_s μ_s lam_o (lam_o * W_o) ∧ SlOptLamEq Λ K μ_o lam_o (lam_o * W_o) ∧
      ((optPriceO V Λ K μ_o ≤ p_o ∧ W_o ≤ optWaitO V Λ K μ_o) ↔
        InSetT2Cond V Λ K w_s μ_s μ_o lam_o) :=
  proliferation_compareTO_sl hV0 hΛ hK hw hμs hμo
    (hfeas.to_isFeasibleHQuad_of_le hK hle) hopt hgt hWsl

end Papers.arxiv_2411_06793
