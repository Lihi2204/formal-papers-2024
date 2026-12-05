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

public import Papers.arxiv_2411_06793.UniformAux

/-!
# Service Deployment Feasibility, Profits, and Customer Splitting

Formalizes the optimization models of Section 2 and Online Appendix Section EC-2 of Lu, Weng,
and Xiao (*Service Deployment in the On-Demand Economy: Employees, Contractors, or Both?*,
`arXiv:2411.06793`): System S (firm-scheduled employees), System O (self-scheduled contractors),
the Hybrid model, and the Flexible-server extension, in both exact uniform-reservation and
quadratic-cost formulations.

## Main declarations

- `IsFeasibleS`, `profitS`, `optProfitS`: System S feasibility and optimal profit.
- `IsFeasibleO`, `IsFeasibleOQuad`, `profitO`, `optProfitO`, `optProfitOQuad`: System O
  feasibility, quadratic-cost relaxation, and `optProfitO_le_optProfitOQuad`.
- `IsCustomerSplit`, `exists_isCustomerSplit`, `IsCustomerSplit.unifProb_of_lt`,
  `IsCustomerSplit.unifProb_of_gt`: rational two-channel customer splitting on `[0, 1]`.
- `IsFeasibleH`, `IsFeasibleHQuad`, `profitH`, `optProfitH`, `optProfitHQuad`,
  `profitHReduced`: dedicated hybrid feasibility, optimal profit, and reduced-form objective.
- `IsFeasibleFlexible`, `IsFeasibleFlexibleQuad`, `profitFlexible`, `optProfitFlexible`,
  `optProfitFlexibleQuad`, `optProfitH_le_optProfitFlexible`: flexible-server extension.

## Source correspondence

- Section 2 (`sec-model`, `eq-model-S`/`model-S`, `model-O`, `opt`) and Online Appendix
  Section EC-2 (`ec-sec-flexible`, `model-flexible`). Both exact (`IsFeasibleO`, `IsFeasibleH`,
  `IsFeasibleFlexible`, enforcing `k_o ≤ K`) and quadratic-cost (`*Quad`) models are tracked
  explicitly.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### System S and System O Formulations -/

/-- Feasibility predicate for System S (firm-scheduled employees only). -/
def IsFeasibleS (V Λ μ_s p_s k_s lam_s W_s : ℝ) : Prop :=
  (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s ∧
    lam_s = arrivalRateS V Λ p_s W_s) ∨ (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0 ∧ V ≤ p_s)
/-- Unfolding lemma for `IsFeasibleS`. -/
theorem isFeasibleS_iff {V Λ μ_s p_s k_s lam_s W_s : ℝ} :
    IsFeasibleS V Λ μ_s p_s k_s lam_s W_s ↔
      (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s ∧
        lam_s = arrivalRateS V Λ p_s W_s) ∨ (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0 ∧ V ≤ p_s) := Iff.rfl
/-- Platform profit under System S. -/
def profitS (w_s p_s k_s lam_s : ℝ) : ℝ := p_s * lam_s - w_s * k_s
/-- Unfolding lemma for `profitS`. -/
theorem profitS_def (w_s p_s k_s lam_s : ℝ) :
    profitS w_s p_s k_s lam_s = p_s * lam_s - w_s * k_s := rfl
/-- Set of achievable profits under System S. -/
def feasibleProfitsS (V Λ w_s μ_s : ℝ) : Set ℝ :=
  {π | ∃ p_s k_s lam_s W_s, IsFeasibleS V Λ μ_s p_s k_s lam_s W_s ∧ π = profitS w_s p_s k_s lam_s}
/-- Membership characterization for `feasibleProfitsS`. -/
@[simp] theorem mem_feasibleProfitsS_iff {V Λ w_s μ_s π : ℝ} :
    π ∈ feasibleProfitsS V Λ w_s μ_s ↔ ∃ p_s k_s lam_s W_s,
      IsFeasibleS V Λ μ_s p_s k_s lam_s W_s ∧ π = profitS w_s p_s k_s lam_s := Iff.rfl
/-- Optimal profit under System S. -/
def optProfitS (V Λ w_s μ_s : ℝ) : ℝ := sSup (feasibleProfitsS V Λ w_s μ_s)
/-- Unfolding lemma for `optProfitS`. -/
theorem optProfitS_def (V Λ w_s μ_s : ℝ) :
    optProfitS V Λ w_s μ_s = sSup (feasibleProfitsS V Λ w_s μ_s) := rfl
/-- Zero profit is always achievable in System S via shutdown. -/
theorem zero_mem_feasibleProfitsS (V Λ w_s μ_s : ℝ) : (0 : ℝ) ∈ feasibleProfitsS V Λ w_s μ_s :=
  ⟨V, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl⟩, by rw [profitS_def]; ring⟩
/-- `feasibleProfitsS` is always nonempty. -/
theorem feasibleProfitsS_nonempty (V Λ w_s μ_s : ℝ) : (feasibleProfitsS V Λ w_s μ_s).Nonempty :=
  ⟨0, zero_mem_feasibleProfitsS V Λ w_s μ_s⟩

/-- Single-channel revenue upper bound `p * lam ≤ V * Λ` when `0 ≤ V, Λ` and `0 < W`. -/
theorem single_channel_rev_le {V Λ p W lam : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (hW : 0 < W) (hlam : lam = arrivalRateS V Λ p W) : p * lam ≤ V * Λ := by
  rcases eq_or_lt_of_le (hlam ▸ arrivalRateS_nonneg hΛ) with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hV hΛ
  · rw [arrivalRateS_eq_of_pos hW] at hlam
    have hdiv : 0 < (V - p) / W := by
      by_contra hcon
      rw [max_eq_left (le_trans (min_le_left _ _) (not_lt.mp hcon)), mul_zero] at hlam; linarith
    have hpV : p ≤ V := by have : 0 < V - p := (div_pos_iff_of_pos_right hW).mp hdiv; linarith
    exact (mul_le_mul_of_nonneg_right hpV hpos.le).trans
      (mul_le_mul_of_nonneg_left (hlam ▸ mul_le_of_le_one_right hΛ (by simp)) hV)

private lemma profitS_le_of_feasible {V Λ w_s μ_s p_s k_s lam_s W_s : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) (hfeas : IsFeasibleS V Λ μ_s p_s k_s lam_s W_s) :
    profitS w_s p_s k_s lam_s ≤ V * Λ := by
  rw [profitS_def]
  rcases hfeas with ⟨hk, hlamk, hW, hlam⟩ | ⟨hk0, hlam0, _, _⟩
  · linarith [single_channel_rev_le hV hΛ (hW ▸ leadTime_pos hlamk) hlam, mul_nonneg hw hk.le]
  · rw [hk0, hlam0]; simp [mul_nonneg hV hΛ]

/-- Achievable profits in System S are bounded above by `V * Λ` when `0 ≤ V, Λ, w_s`. -/
theorem feasibleProfitsS_bddAbove {V Λ w_s μ_s : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    BddAbove (feasibleProfitsS V Λ w_s μ_s) :=
  ⟨V * Λ, fun _ ⟨_, _, _, _, hfeas, hπ⟩ ↦ hπ ▸ profitS_le_of_feasible hV hΛ hw hfeas⟩
/-- Optimal profit under System S is non-negative when `0 ≤ V, Λ, w_s`. -/
theorem optProfitS_nonneg {V Λ w_s μ_s : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    0 ≤ optProfitS V Λ w_s μ_s :=
  le_csSup (feasibleProfitsS_bddAbove hV hΛ hw) (zero_mem_feasibleProfitsS V Λ w_s μ_s)
/-- Optimal profit under System S is at most `V * Λ` when `0 ≤ V, Λ, w_s`. -/
theorem optProfitS_le {V Λ w_s μ_s : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitS V Λ w_s μ_s ≤ V * Λ :=
  csSup_le (feasibleProfitsS_nonempty V Λ w_s μ_s)
    fun _ ⟨_, _, _, _, hfeas, hπ⟩ ↦ hπ ▸ profitS_le_of_feasible hV hΛ hw hfeas

/-- Feasibility predicate for System O (self-scheduled contractors only). -/
def IsFeasibleO (V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ) : Prop :=
  (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    lam_o = arrivalRateS V Λ p_o W_o ∧ k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨
  (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ V ≤ p_o ∧ 0 ≤ w_o)
/-- Unfolding lemma for `IsFeasibleO`. -/
theorem isFeasibleO_iff {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ} :
    IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o ↔
      (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        lam_o = arrivalRateS V Λ p_o W_o ∧ k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨
      (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ V ≤ p_o ∧ 0 ≤ w_o) := Iff.rfl
/-- Quadratic-cost relaxation of System O feasibility. -/
def IsFeasibleOQuad (V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ) : Prop :=
  (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    lam_o = arrivalRateS V Λ p_o W_o ∧ k_o ^ 2 = lam_o * K * w_o) ∨
  (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ V ≤ p_o ∧ 0 ≤ w_o)
/-- Unfolding lemma for `IsFeasibleOQuad`. -/
theorem isFeasibleOQuad_iff {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ} :
    IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o ↔
      (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        lam_o = arrivalRateS V Λ p_o W_o ∧ k_o ^ 2 = lam_o * K * w_o) ∨
      (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ V ≤ p_o ∧ 0 ≤ w_o) := Iff.rfl
/-- Platform profit under System O. -/
def profitO (p_o w_o lam_o : ℝ) : ℝ := p_o * lam_o - lam_o * w_o
/-- Unfolding lemma for `profitO`. -/
theorem profitO_def (p_o w_o lam_o : ℝ) : profitO p_o w_o lam_o = p_o * lam_o - lam_o * w_o := rfl
/-- Set of achievable profits under System O. -/
def feasibleProfitsO (V Λ K μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_o w_o k_o lam_o W_o,
    IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o ∧ π = profitO p_o w_o lam_o}
/-- Membership characterization for `feasibleProfitsO`. -/
@[simp] theorem mem_feasibleProfitsO_iff {V Λ K μ_o π : ℝ} :
    π ∈ feasibleProfitsO V Λ K μ_o ↔ ∃ p_o w_o k_o lam_o W_o,
      IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o ∧ π = profitO p_o w_o lam_o := Iff.rfl
/-- Optimal profit under System O. -/
def optProfitO (V Λ K μ_o : ℝ) : ℝ := sSup (feasibleProfitsO V Λ K μ_o)
/-- Unfolding lemma for `optProfitO`. -/
theorem optProfitO_def (V Λ K μ_o : ℝ) :
    optProfitO V Λ K μ_o = sSup (feasibleProfitsO V Λ K μ_o) := rfl
/-- Set of achievable profits under the quadratic-cost relaxation of System O. -/
def feasibleProfitsOQuad (V Λ K μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_o w_o k_o lam_o W_o,
    IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o ∧ π = profitO p_o w_o lam_o}
/-- Membership characterization for `feasibleProfitsOQuad`. -/
@[simp] theorem mem_feasibleProfitsOQuad_iff {V Λ K μ_o π : ℝ} :
    π ∈ feasibleProfitsOQuad V Λ K μ_o ↔ ∃ p_o w_o k_o lam_o W_o,
      IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o ∧ π = profitO p_o w_o lam_o := Iff.rfl
/-- Optimal profit under the quadratic-cost relaxation of System O. -/
def optProfitOQuad (V Λ K μ_o : ℝ) : ℝ := sSup (feasibleProfitsOQuad V Λ K μ_o)
/-- Unfolding lemma for `optProfitOQuad`. -/
theorem optProfitOQuad_def (V Λ K μ_o : ℝ) :
    optProfitOQuad V Λ K μ_o = sSup (feasibleProfitsOQuad V Λ K μ_o) := rfl

/-- Relaxation of contractor equilibrium `k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}` to
the quadratic lower bound `k_o ^ 2 / K ≤ lam_o * w_o`. -/
theorem contractor_quad_cost {K w_o k_o lam_o : ℝ} (hK : 0 < K) (hw : 0 ≤ w_o)
    (hk : 0 < k_o) (heq : k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) :
    0 < lam_o ∧ k_o ^ 2 / K ≤ lam_o * w_o ∧ (0 ≤ k_o ^ 2 / (lam_o * K) ∧
      k_o ^ 2 = lam_o * K * (k_o ^ 2 / (lam_o * K)) ∧
      lam_o * (k_o ^ 2 / (lam_o * K)) ≤ lam_o * w_o) := by
  have hrpos : 0 < lam_o * w_o / k_o := by
    by_contra hle
    have h0 : unifProb {r | r ≤ lam_o * w_o / k_o} = 0 := by
      change unifProb (Iic _) = 0; rw [unifProb_Iic,
        min_eq_left (le_trans (not_lt.mp hle) zero_le_one), max_eq_left (not_lt.mp hle)]
    rw [h0, mul_zero] at heq; linarith
  have hlam : 0 < lam_o := by
    by_contra hle; linarith [div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hw) hk.le]
  have hk_le : k_o ≤ K * (lam_o * w_o / k_o) := by
    conv_lhs => rw [heq]
    exact mul_le_mul_of_nonneg_left (unifProb_le_of_nonneg hrpos.le) hK.le
  have hsq : k_o ^ 2 / K ≤ lam_o * w_o := by
    rw [div_le_iff₀ hK]
    have hmul := mul_le_mul_of_nonneg_right hk_le hk.le
    have hsimp : K * (lam_o * w_o / k_o) * k_o = K * (lam_o * w_o) := by field_simp
    nlinarith
  refine ⟨hlam, hsq, div_nonneg (sq_nonneg k_o) (mul_pos hlam hK).le, by field_simp, ?_⟩
  rw [show lam_o * (k_o ^ 2 / (lam_o * K)) = k_o ^ 2 / K from by field_simp]; exact hsq

/-- Any System O feasible point satisfies `k_o ^ 2 / K ≤ lam_o * w_o`. -/
theorem IsFeasibleO.to_quad_cost {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ} (hK : 0 < K)
    (hfeas : IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o) : k_o ^ 2 / K ≤ lam_o * w_o := by
  rcases hfeas with ⟨hw, hk, _, _, _, heq⟩ | ⟨hk0, hlam0, _, _, _⟩
  · exact (contractor_quad_cost hK hw hk heq).2.1
  · rw [hk0, hlam0]; simp

/-- A quadratic-cost feasible point with `k_o ≤ K` is feasible in the exact System O model. -/
theorem IsFeasibleOQuad.to_isFeasibleO_of_le {V Λ K μ_o p_o w_o k_o lam_o W_o : ℝ}
    (hK : 0 < K) (hkK : k_o ≤ K) (hfeas : IsFeasibleOQuad V Λ K μ_o p_o w_o k_o lam_o W_o) :
    IsFeasibleO V Λ K μ_o p_o w_o k_o lam_o W_o := by
  rcases hfeas with ⟨hw, hk, hlamk, hW, hlam, hsq⟩ | hshut
  · refine Or.inl ⟨hw, hk, hlamk, hW, hlam, ?_⟩
    have hr : lam_o * w_o / k_o = k_o / K := by field_simp; linarith
    change k_o = K * unifProb (Iic _)
    rw [hr, unifProb_Iic, min_eq_left ((div_le_one hK).mpr hkK),
      max_eq_right (div_nonneg hk.le hK.le)]
    field_simp
  · exact Or.inr hshut

/-- `feasibleProfitsO` is always nonempty. -/
theorem feasibleProfitsO_nonempty (V Λ K μ_o : ℝ) : (feasibleProfitsO V Λ K μ_o).Nonempty :=
  ⟨0, ⟨V, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩, by rw [profitO_def]; ring⟩⟩

private lemma feasibleO_profit_le {V Λ p_o w_o k_o lam_o W_o μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ)
    (h : (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        lam_o = arrivalRateS V Λ p_o W_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ V ≤ p_o ∧ 0 ≤ w_o)) :
    profitO p_o w_o lam_o ≤ V * Λ := by
  rw [profitO_def]
  rcases h with ⟨hw, _, hlamk, hW, hlam⟩ | ⟨_, hlam0, _, _, _⟩
  · linarith [single_channel_rev_le hV hΛ (hW ▸ leadTime_pos hlamk) hlam,
      mul_nonneg (hlam ▸ arrivalRateS_nonneg hΛ) hw]
  · rw [hlam0]; simp [mul_nonneg hV hΛ]

/-- Achievable profits in `feasibleProfitsOQuad` are bounded above by `V * Λ`. -/
theorem feasibleProfitsOQuad_bddAbove {V Λ K μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) :
    BddAbove (feasibleProfitsOQuad V Λ K μ_o) :=
  ⟨V * Λ, fun _ ⟨_, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸ feasibleO_profit_le hV hΛ
    (hfeas.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) id)⟩

/-- Optimal profit under System O is non-negative when `0 ≤ V, Λ`. -/
theorem optProfitO_nonneg {V Λ K μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) :
    0 ≤ optProfitO V Λ K μ_o :=
  le_csSup ⟨V * Λ, fun _ ⟨_, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸ feasibleO_profit_le hV hΛ
    (hfeas.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) id)⟩
    ⟨V, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩, by rw [profitO_def]; ring⟩

/-- Optimal profit under the quadratic relaxation of System O is at most `V * Λ`. -/
theorem optProfitOQuad_le {V Λ K μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) :
    optProfitOQuad V Λ K μ_o ≤ V * Λ :=
  csSup_le ⟨0, ⟨V, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩, by rw [profitO_def]; ring⟩⟩
    fun _ ⟨_, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸ feasibleO_profit_le hV hΛ
      (hfeas.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) id)

/-- Optimal profit in System O is at most the quadratic-cost relaxation optimal profit. -/
theorem optProfitO_le_optProfitOQuad {V Λ K μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hK : 0 < K) :
    optProfitO V Λ K μ_o ≤ optProfitOQuad V Λ K μ_o := by
  refine csSup_le (feasibleProfitsO_nonempty V Λ K μ_o) ?_
  rintro π ⟨p_o, w_o, k_o, lam_o, W_o, hfeas, rfl⟩
  rcases hfeas with ⟨hw, hk, hlamk, hW, hlam, heq⟩ | hshut
  · obtain ⟨_, _, hw', hq, hcost⟩ := contractor_quad_cost hK hw hk heq
    exact le_trans (by rw [profitO_def, profitO_def]; linarith)
      (le_csSup (feasibleProfitsOQuad_bddAbove hV hΛ)
        ⟨p_o, k_o ^ 2 / (lam_o * K), k_o, lam_o, W_o, Or.inl ⟨hw', hk, hlamk, hW, hlam, hq⟩, rfl⟩)
  · exact le_csSup (feasibleProfitsOQuad_bddAbove hV hΛ)
      ⟨p_o, w_o, k_o, lam_o, W_o, Or.inr hshut, rfl⟩

/-! ### Hybrid Model and Customer Splitting -/

/-- Measurable partition of joining customers into standard (`A_s`) and on-demand (`A_o`)
channels under rational utility maximization. -/
def IsCustomerSplit (V p_s W_s p_o W_o : ℝ) (A_s A_o : Set ℝ) : Prop :=
  MeasurableSet A_s ∧ MeasurableSet A_o ∧ Disjoint A_s A_o ∧
  (∀ θ ∈ A_s, 0 ≤ customerUtility V p_s W_s θ ∧
    customerUtility V p_o W_o θ ≤ customerUtility V p_s W_s θ) ∧
  (∀ θ ∈ A_o, 0 ≤ customerUtility V p_o W_o θ ∧
    customerUtility V p_s W_s θ ≤ customerUtility V p_o W_o θ) ∧
  (∀ θ ∈ Icc (0 : ℝ) 1, θ ∉ A_s → θ ∉ A_o →
    customerUtility V p_s W_s θ ≤ 0 ∧ customerUtility V p_o W_o θ ≤ 0)
/-- Unfolding lemma for `IsCustomerSplit`. -/
theorem isCustomerSplit_iff {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ} :
    IsCustomerSplit V p_s W_s p_o W_o A_s A_o ↔
      MeasurableSet A_s ∧ MeasurableSet A_o ∧ Disjoint A_s A_o ∧
      (∀ θ ∈ A_s, 0 ≤ customerUtility V p_s W_s θ ∧
        customerUtility V p_o W_o θ ≤ customerUtility V p_s W_s θ) ∧
      (∀ θ ∈ A_o, 0 ≤ customerUtility V p_o W_o θ ∧
        customerUtility V p_s W_s θ ≤ customerUtility V p_o W_o θ) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, θ ∉ A_s → θ ∉ A_o →
        customerUtility V p_s W_s θ ≤ 0 ∧ customerUtility V p_o W_o θ ≤ 0) := Iff.rfl

/-- Total market share of the two channels is at most `1`. -/
theorem IsCustomerSplit.unifProb_add_le_one {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) : unifProb A_s + unifProb A_o ≤ 1 := by
  rw [← unifProb_union_of_disjoint h.2.1 h.2.2.1]; exact unifProb_le_one _

/-- Every choice of `(V, p_s, W_s, p_o, W_o)` admits a canonical customer split. -/
theorem exists_isCustomerSplit (V p_s W_s p_o W_o : ℝ) :
    ∃ A_s A_o : Set ℝ, IsCustomerSplit V p_s W_s p_o W_o A_s A_o := by
  let A_s : Set ℝ := {θ | 0 ≤ customerUtility V p_s W_s θ ∧
    customerUtility V p_o W_o θ ≤ customerUtility V p_s W_s θ}
  let A_o : Set ℝ := {θ | 0 ≤ customerUtility V p_o W_o θ ∧
    customerUtility V p_s W_s θ < customerUtility V p_o W_o θ}
  have hm_s : Measurable (customerUtility V p_s W_s) := by
    rw [show customerUtility V p_s W_s = fun θ ↦ V - p_s - θ * W_s from
      funext (customerUtility_def V p_s W_s)]
    fun_prop
  have hm_o : Measurable (customerUtility V p_o W_o) := by
    rw [show customerUtility V p_o W_o = fun θ ↦ V - p_o - θ * W_o from
      funext (customerUtility_def V p_o W_o)]
    fun_prop
  refine ⟨A_s, A_o, (measurableSet_le measurable_const hm_s).inter (measurableSet_le hm_o hm_s),
    (measurableSet_le measurable_const hm_o).inter (measurableSet_lt hm_s hm_o),
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.2], fun _ h ↦ h,
    fun _ h ↦ ⟨h.1, h.2.le⟩, fun θ _ hns hno ↦ ?_⟩
  simp only [A_s, A_o, mem_ofPred_eq, not_and, not_le, not_lt] at hns hno
  rcases le_or_gt (customerUtility V p_o W_o θ) (customerUtility V p_s W_s θ) with hle | hgt
  · have hus := lt_of_not_ge fun h0 ↦ absurd hle (not_le.mpr (hns h0))
    exact ⟨hus.le, le_trans hle hus.le⟩
  · have huo := lt_of_not_ge fun h0 ↦ absurd hgt (not_lt.mpr (hno h0))
    exact ⟨le_trans hgt.le huo.le, huo.le⟩

private lemma ae_eq_of_ae_bounds {A S T : Set ℝ}
    (h1 : A ∩ Ioc (0 : ℝ) 1 ⊆ S) (h2 : T ∩ Ioc (0 : ℝ) 1 ⊆ A) (hST : (S \ T).Finite) :
    A =ᵐ[TauCeti.Probability.uniformMeasure 0 1] S := by
  have hnull : TauCeti.Probability.uniformMeasure 0 1 (S \ T) = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null inter_subset_left (hST.measure_zero (μ := volume))]
  have hcompl : ∀ᵐ θ ∂TauCeti.Probability.uniformMeasure 0 1, θ ∉ S \ T := by
    rw [ae_iff, show {θ | ¬ θ ∉ S \ T} = S \ T from by ext θ; simp]; exact hnull
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure, hcompl] with θ hθI hθn
  exact ⟨fun hθA ↦ h1 ⟨hθA, hθI⟩,
    fun hθS ↦ h2 ⟨by by_contra hT; exact hθn ⟨hθS, hT⟩, hθI⟩⟩

/-- Almost-everywhere characterization of `A_s` and `A_o` when `0 < W_s < W_o`. -/
theorem IsCustomerSplit.ae_eq_of_lt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hWs : 0 < W_s) (hW : W_s < W_o) :
    A_s =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Icc ((p_s - p_o) / (W_o - W_s)) ((V - p_s) / W_s) ∧
    A_o =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Iic (min ((V - p_o) / W_o) ((p_s - p_o) / (W_o - W_s))) := by
  have hWo : 0 < W_o := hWs.trans hW; have hdiff : 0 < W_o - W_s := sub_pos.mpr hW
  let θ₁ := (p_s - p_o) / (W_o - W_s); let θs := (V - p_s) / W_s; let θo := (V - p_o) / W_o
  have hc1 (θ : ℝ) : customerUtility V p_o W_o θ ≤ customerUtility V p_s W_s θ ↔ θ₁ ≤ θ := by
    rw [customerUtility_def, customerUtility_def, div_le_iff₀ hdiff]
    exact ⟨fun a ↦ by linarith, fun a ↦ by linarith⟩
  have hc2 (θ : ℝ) : customerUtility V p_s W_s θ ≤ customerUtility V p_o W_o θ ↔ θ ≤ θ₁ := by
    rw [customerUtility_def, customerUtility_def, le_div_iff₀ hdiff]
    exact ⟨fun a ↦ by linarith, fun a ↦ by linarith⟩
  refine ⟨ae_eq_of_ae_bounds (T := Ioo θ₁ θs) ?_ ?_ ?_,
      ae_eq_of_ae_bounds (T := Iio (min θo θ₁)) ?_ ?_ ?_⟩
  · rintro θ ⟨hθA, _⟩; have h1 := h.2.2.2.1 θ hθA
    exact ⟨(hc1 θ).mp h1.2, (le_div_iff₀ hWs).mpr (by rw [customerUtility_def] at h1; linarith)⟩
  · rintro θ ⟨⟨_, h2⟩, hθI⟩
    have hθo : θ ∉ A_o := fun hm ↦ by linarith [(hc2 θ).mp (h.2.2.2.2.1 θ hm).2]
    by_contra hθs; have hc := (h.2.2.2.2.2 θ (Ioc_subset_Icc_self hθI) hθs hθo).1
    rw [customerUtility_def] at hc; linarith [(lt_div_iff₀ hWs).mp h2]
  · refine (Set.finite_singleton θ₁ |>.union (Set.finite_singleton θs)).subset ?_
    rintro θ ⟨⟨h1, h2⟩, hnot⟩; simp only [mem_Ioo, not_and, not_lt] at hnot
    exact (eq_or_ne θ θ₁).imp id fun hne ↦ le_antisymm h2 (hnot (lt_of_le_of_ne h1 hne.symm))
  · rintro θ ⟨hθA, _⟩; have h1 := h.2.2.2.2.1 θ hθA
    exact le_min ((le_div_iff₀ hWo).mpr (by rw [customerUtility_def] at h1; linarith))
      ((hc2 θ).mp h1.2)
  · rintro θ ⟨h1, hθI⟩
    have hθs : θ ∉ A_s := fun hm ↦ by
      linarith [(hc1 θ).mp (h.2.2.2.1 θ hm).2, lt_of_lt_of_le h1 (min_le_right θo θ₁)]
    by_contra hθo; have hc := (h.2.2.2.2.2 θ (Ioc_subset_Icc_self hθI) hθs hθo).2
    rw [customerUtility_def] at hc
    linarith [(lt_div_iff₀ hWo).mp (lt_of_lt_of_le h1 (min_le_left _ _))]
  · refine (Set.finite_singleton (min θo θ₁)).subset ?_
    rintro θ ⟨h1, h2⟩; exact mem_singleton_iff.mpr (le_antisymm h1 (not_lt.mp h2))

/-- Exact channel probabilities when `0 < W_s < W_o`. -/
theorem IsCustomerSplit.unifProb_of_lt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hWs : 0 < W_s) (hW : W_s < W_o) :
    unifProb A_s = max 0 (min ((V - p_s) / W_s) 1 - max 0 ((p_s - p_o) / (W_o - W_s))) ∧
    unifProb A_o = max 0 (min (min ((V - p_o) / W_o) ((p_s - p_o) / (W_o - W_s))) 1) := by
  obtain ⟨hs, ho⟩ := h.ae_eq_of_lt hWs hW
  exact ⟨(unifProb_congr_ae hs).trans (unifProb_Icc _ _),
    (unifProb_congr_ae ho).trans (unifProb_Iic _)⟩

/-- Symmetry of `IsCustomerSplit` under channel swapping. -/
theorem IsCustomerSplit.swap {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) :
    IsCustomerSplit V p_o W_o p_s W_s A_o A_s :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1, h.2.2.2.1,
    fun θ hθ hno hns ↦ (h.2.2.2.2.2 θ hθ hns hno).symm⟩

/-- Almost-everywhere characterization of `A_s` and `A_o` when `0 < W_o < W_s`. -/
theorem IsCustomerSplit.ae_eq_of_gt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hWo : 0 < W_o) (hW : W_o < W_s) :
    A_s =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Iic (min ((V - p_s) / W_s) ((p_o - p_s) / (W_s - W_o))) ∧
    A_o =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Icc ((p_o - p_s) / (W_s - W_o)) ((V - p_o) / W_o) :=
  (h.swap.ae_eq_of_lt hWo hW).symm

/-- Exact channel probabilities when `0 < W_o < W_s`. -/
theorem IsCustomerSplit.unifProb_of_gt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hWo : 0 < W_o) (hW : W_o < W_s) :
    unifProb A_s = max 0 (min (min ((V - p_s) / W_s) ((p_o - p_s) / (W_s - W_o))) 1) ∧
    unifProb A_o = max 0 (min ((V - p_o) / W_o) 1 - max 0 ((p_o - p_s) / (W_s - W_o))) :=
  (h.swap.unifProb_of_lt hWo hW).symm

/-- Exact channel probabilities when `W_s = W_o` and `p_s < p_o`. -/
theorem IsCustomerSplit.unifProb_of_eq_of_lt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hW : W_s = W_o)
    (hWs : 0 < W_s) (hp : p_s < p_o) :
    unifProb A_s = max 0 (min ((V - p_s) / W_s) 1) ∧ unifProb A_o = 0 := by
  have hAo : A_o = ∅ := by
    ext θ; simp only [mem_empty_iff_false, iff_false]; intro hθ
    have h1 := (h.2.2.2.2.1 θ hθ).2; rw [customerUtility_def, customerUtility_def, hW] at h1
    linarith
  have hs : A_s =ᵐ[TauCeti.Probability.uniformMeasure 0 1] Iic ((V - p_s) / W_s) := by
    refine ae_eq_of_ae_bounds (T := Iio ((V - p_s) / W_s)) ?_ ?_ ?_
    · rintro θ ⟨hθA, _⟩; rw [mem_Iic, le_div_iff₀ hWs]
      have := (h.2.2.2.1 θ hθA).1; rw [customerUtility_def] at this; linarith
    · rintro θ ⟨h1, hθI⟩
      have hθo : θ ∉ A_o := by rw [hAo]; exact notMem_empty θ
      by_contra hθs; have hc := (h.2.2.2.2.2 θ (Ioc_subset_Icc_self hθI) hθs hθo).1
      rw [customerUtility_def] at hc; linarith [(lt_div_iff₀ hWs).mp h1]
    · refine (Set.finite_singleton ((V - p_s) / W_s)).subset ?_
      rintro θ ⟨h1, h2⟩; exact mem_singleton_iff.mpr (le_antisymm h1 (not_lt.mp h2))
  exact ⟨(unifProb_congr_ae hs).trans (unifProb_Iic _), by rw [hAo, unifProb_empty]⟩

/-- Exact channel probabilities when `W_s = W_o` and `p_o < p_s`. -/
theorem IsCustomerSplit.unifProb_of_eq_of_gt {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hW : W_s = W_o)
    (hWo : 0 < W_o) (hp : p_o < p_s) :
    unifProb A_s = 0 ∧ unifProb A_o = max 0 (min ((V - p_o) / W_o) 1) :=
  (h.swap.unifProb_of_eq_of_lt hW.symm hWo hp).symm

/-- Total joining probability when `W_s = W_o` and `0 < W_s`. -/
theorem IsCustomerSplit.unifProb_add_of_eq {V p_s W_s p_o W_o : ℝ} {A_s A_o : Set ℝ}
    (h : IsCustomerSplit V p_s W_s p_o W_o A_s A_o) (hW : W_s = W_o) (hWs : 0 < W_s) :
    unifProb A_s + unifProb A_o = max 0 (min ((V - min p_s p_o) / W_s) 1) := by
  rw [← unifProb_union_of_disjoint h.2.1 h.2.2.1]
  have heq : A_s ∪ A_o =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
      Iic ((V - min p_s p_o) / W_s) := by
    refine ae_eq_of_ae_bounds (T := Iio ((V - min p_s p_o) / W_s)) ?_ ?_ ?_
    · rintro θ ⟨hθU, _⟩; rw [mem_Iic, le_div_iff₀ hWs]
      rcases hθU with hθs | hθo
      · have := (h.2.2.2.1 θ hθs).1; rw [customerUtility_def] at this
        linarith [min_le_left p_s p_o]
      · have := (h.2.2.2.2.1 θ hθo).1; rw [customerUtility_def, ← hW] at this
        linarith [min_le_right p_s p_o]
    · rintro θ ⟨h1, hθI⟩; by_contra hθU; rw [mem_union, not_or] at hθU
      have hc := h.2.2.2.2.2 θ (Ioc_subset_Icc_self hθI) hθU.1 hθU.2
      have hlt : θ * W_s < V - min p_s p_o := (lt_div_iff₀ hWs).mp h1
      rw [customerUtility_def] at hc; rw [customerUtility_def, ← hW] at hc
      rcases min_cases p_s p_o with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    · refine (Set.finite_singleton ((V - min p_s p_o) / W_s)).subset ?_
      rintro θ ⟨h1, h2⟩; exact mem_singleton_iff.mpr (le_antisymm h1 (not_lt.mp h2))
  exact (unifProb_congr_ae heq).trans (unifProb_Iic _)

/-! ### Hybrid and Flexible Models -/

/-- Feasibility predicate for the hybrid model with dedicated employees and contractors. -/
def IsFeasibleH (V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ)
    (A_s A_o : Set ℝ) : Prop :=
  IsCustomerSplit V p_s W_s p_o W_o A_s A_o ∧
  lam_s = Λ * unifProb A_s ∧ lam_o = Λ * unifProb A_o ∧
  ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
    (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0)) ∧
  ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨
    (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o))
/-- Unfolding lemma for `IsFeasibleH`. -/
theorem isFeasibleH_iff {V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ}
    {A_s A_o : Set ℝ} :
    IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ↔
      IsCustomerSplit V p_s W_s p_o W_o A_s A_o ∧
      lam_s = Λ * unifProb A_s ∧ lam_o = Λ * unifProb A_o ∧
      ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
        (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0)) ∧
      ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨
        (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o)) := Iff.rfl

/-- Quadratic-cost relaxation of the hybrid model feasibility predicate. -/
def IsFeasibleHQuad (V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ)
    (A_s A_o : Set ℝ) : Prop :=
  IsCustomerSplit V p_s W_s p_o W_o A_s A_o ∧
  lam_s = Λ * unifProb A_s ∧ lam_o = Λ * unifProb A_o ∧
  ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
    (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0)) ∧
  ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    k_o ^ 2 = lam_o * K * w_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o))
/-- Unfolding lemma for `IsFeasibleHQuad`. -/
theorem isFeasibleHQuad_iff {V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ}
    {A_s A_o : Set ℝ} :
    IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ↔
      IsCustomerSplit V p_s W_s p_o W_o A_s A_o ∧
      lam_s = Λ * unifProb A_s ∧ lam_o = Λ * unifProb A_o ∧
      ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
        (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0)) ∧
      ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        k_o ^ 2 = lam_o * K * w_o) ∨
        (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o)) := Iff.rfl

/-- Total platform profit under the hybrid model. -/
def profitH (w_s p_s p_o k_s w_o lam_s lam_o : ℝ) : ℝ :=
  p_s * lam_s - w_s * k_s + p_o * lam_o - lam_o * w_o
/-- Unfolding lemma for `profitH`. -/
theorem profitH_def (w_s p_s p_o k_s w_o lam_s lam_o : ℝ) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o =
      p_s * lam_s - w_s * k_s + p_o * lam_o - lam_o * w_o := rfl
/-- Set of achievable profits under the hybrid model. -/
def feasibleProfitsH (V Λ K w_s μ_s μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o,
    IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
    π = profitH w_s p_s p_o k_s w_o lam_s lam_o}
/-- Membership characterization for `feasibleProfitsH`. -/
@[simp] theorem mem_feasibleProfitsH_iff {V Λ K w_s μ_s μ_o π : ℝ} :
    π ∈ feasibleProfitsH V Λ K w_s μ_s μ_o ↔
      ∃ p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o,
        IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
        π = profitH w_s p_s p_o k_s w_o lam_s lam_o := Iff.rfl
/-- Optimal profit under the hybrid model. -/
def optProfitH (V Λ K w_s μ_s μ_o : ℝ) : ℝ := sSup (feasibleProfitsH V Λ K w_s μ_s μ_o)
/-- Unfolding lemma for `optProfitH`. -/
theorem optProfitH_def (V Λ K w_s μ_s μ_o : ℝ) :
    optProfitH V Λ K w_s μ_s μ_o = sSup (feasibleProfitsH V Λ K w_s μ_s μ_o) := rfl
/-- Set of achievable profits under the quadratic-cost relaxation of the hybrid model. -/
def feasibleProfitsHQuad (V Λ K w_s μ_s μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o,
    IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
    π = profitH w_s p_s p_o k_s w_o lam_s lam_o}
/-- Membership characterization for `feasibleProfitsHQuad`. -/
@[simp] theorem mem_feasibleProfitsHQuad_iff {V Λ K w_s μ_s μ_o π : ℝ} :
    π ∈ feasibleProfitsHQuad V Λ K w_s μ_s μ_o ↔
      ∃ p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o,
        IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
        π = profitH w_s p_s p_o k_s w_o lam_s lam_o := Iff.rfl
/-- Optimal profit under the quadratic-cost relaxation of the hybrid model. -/
def optProfitHQuad (V Λ K w_s μ_s μ_o : ℝ) : ℝ := sSup (feasibleProfitsHQuad V Λ K w_s μ_s μ_o)
/-- Unfolding lemma for `optProfitHQuad`. -/
theorem optProfitHQuad_def (V Λ K w_s μ_s μ_o : ℝ) :
    optProfitHQuad V Λ K w_s μ_s μ_o = sSup (feasibleProfitsHQuad V Λ K w_s μ_s μ_o) := rfl

private lemma shutdown_split (V : ℝ) : IsCustomerSplit V (V + 1) 0 (V + 1) 0 ∅ ∅ := by
  refine ⟨MeasurableSet.empty, MeasurableSet.empty, disjoint_empty ∅,
    fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun θ _ _ _ ↦ ?_⟩
  rw [customerUtility_def]; constructor <;> linarith

private lemma zero_mem_H (V Λ K w_s μ_s μ_o : ℝ) :
    (0 : ℝ) ∈ feasibleProfitsH V Λ K w_s μ_s μ_o ∧
    (0 : ℝ) ∈ feasibleProfitsHQuad V Λ K w_s μ_s μ_o :=
  ⟨⟨V + 1, V + 1, 0, 0, 0, 0, 0, 0, 0, ∅, ∅, ⟨shutdown_split V, by simp, by simp,
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, by rw [profitH_def]; ring⟩,
   ⟨V + 1, V + 1, 0, 0, 0, 0, 0, 0, 0, ∅, ∅, ⟨shutdown_split V, by simp, by simp,
    Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, by rw [profitH_def]; ring⟩⟩

/-- `feasibleProfitsH` is always nonempty. -/
theorem feasibleProfitsH_nonempty (V Λ K w_s μ_s μ_o : ℝ) :
    (feasibleProfitsH V Λ K w_s μ_s μ_o).Nonempty := ⟨0, (zero_mem_H V Λ K w_s μ_s μ_o).1⟩

/-- `feasibleProfitsHQuad` is always nonempty. -/
theorem feasibleProfitsHQuad_nonempty (V Λ K w_s μ_s μ_o : ℝ) :
    (feasibleProfitsHQuad V Λ K w_s μ_s μ_o).Nonempty := ⟨0, (zero_mem_H V Λ K w_s μ_s μ_o).2⟩

private lemma split_rev_le {V Λ p_s W_s p_o W_o lam_s1 lam_o1 : ℝ} {A_s A_o : Set ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (_hWs : 0 ≤ W_s) (_hWo : 0 ≤ W_o)
    (hsplit : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hs : lam_s1 = Λ * unifProb A_s) (ho : lam_o1 = Λ * unifProb A_o) :
    p_s * lam_s1 + p_o * lam_o1 ≤ V * Λ := by
  have hchan {p W lam : ℝ} {A : Set ℝ} (hW : 0 ≤ W) (hlam : lam = Λ * unifProb A)
      (hA : ∀ θ ∈ A, 0 ≤ customerUtility V p W θ) : p * lam ≤ V * lam := by
    rcases eq_or_lt_of_le (hlam ▸ mul_nonneg hΛ (unifProb_nonneg _)) with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · have hp_pos : 0 < unifProb A := by
        by_contra hcon; rw [le_antisymm (not_lt.mp hcon) (unifProb_nonneg _), mul_zero] at hlam
        linarith
      obtain ⟨θ, hθA, hθI⟩ := exists_mem_Ioc_of_unifProb_pos hp_pos
      have hu := hA θ hθA; rw [customerUtility_def] at hu
      exact mul_le_mul_of_nonneg_right (by nlinarith [hθI.1]) hpos.le
  calc p_s * lam_s1 + p_o * lam_o1
      ≤ V * lam_s1 + V * lam_o1 :=
        add_le_add (hchan _hWs hs fun θ h ↦ (hsplit.2.2.2.1 θ h).1)
          (hchan _hWo ho fun θ h ↦ (hsplit.2.2.2.2.1 θ h).1)
    _ = V * (Λ * (unifProb A_s + unifProb A_o)) := by rw [hs, ho]; ring
    _ ≤ V * Λ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hΛ hsplit.unifProb_add_le_one) hV

private lemma hybrid_profit_le {V Λ w_s μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ}
    {A_s A_o : Set ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s)
    (hsplit : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hls : lam_s = Λ * unifProb A_s) (hlo : lam_o = Λ * unifProb A_o)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0))
    (hO : (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o) ∨
      (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o)) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ V * Λ := by
  have hks : 0 ≤ k_s := by rcases hS with h | h <;> linarith
  have hWs : 0 ≤ W_s := by
    rcases hS with h | h <;> [exact h.2.2 ▸ (leadTime_pos h.2.1).le; exact h.2.2.2.ge]
  have hWo : 0 ≤ W_o := by
    rcases hO with h | h <;> [exact h.2.2.2 ▸ (leadTime_pos h.2.2.1).le; exact h.2.2.2.1.ge]
  have hwo : 0 ≤ w_o := by rcases hO with h | h <;> linarith
  have hrev := split_rev_le hV hΛ hWs hWo hsplit hls hlo
  rw [profitH_def]
  nlinarith [mul_nonneg hw hks, mul_nonneg (hlo ▸ mul_nonneg hΛ (unifProb_nonneg _)) hwo]

/-- Achievable profits in `feasibleProfitsHQuad` are bounded above by `V * Λ`. -/
theorem feasibleProfitsHQuad_bddAbove {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) : BddAbove (feasibleProfitsHQuad V Λ K w_s μ_s μ_o) :=
  ⟨V * Λ, fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸
    hybrid_profit_le hV hΛ hw hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      (hfeas.2.2.2.2.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id)⟩

/-- Achievable profits in `feasibleProfitsH` are bounded above by `V * Λ`. -/
theorem feasibleProfitsH_bddAbove {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) : BddAbove (feasibleProfitsH V Λ K w_s μ_s μ_o) :=
  ⟨V * Λ, fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸
    hybrid_profit_le hV hΛ hw hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
      (hfeas.2.2.2.2.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id)⟩

/-- Optimal hybrid profit is non-negative when `0 ≤ V, Λ, w_s`. -/
theorem optProfitH_nonneg {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    0 ≤ optProfitH V Λ K w_s μ_s μ_o :=
  le_csSup (feasibleProfitsH_bddAbove hV hΛ hw) (zero_mem_H V Λ K w_s μ_s μ_o).1

/-- Optimal hybrid profit is at most `V * Λ` when `0 ≤ V, Λ, w_s`. -/
theorem optProfitH_le {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitH V Λ K w_s μ_s μ_o ≤ V * Λ :=
  csSup_le (feasibleProfitsH_nonempty V Λ K w_s μ_s μ_o)
    fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸
      hybrid_profit_le hV hΛ hw hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
        (hfeas.2.2.2.2.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id)

/-- Optimal quadratic-cost hybrid profit is at most `V * Λ` when `0 ≤ V, Λ, w_s`. -/
theorem optProfitHQuad_le {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitHQuad V Λ K w_s μ_s μ_o ≤ V * Λ :=
  csSup_le (feasibleProfitsHQuad_nonempty V Λ K w_s μ_s μ_o)
    fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, hfeas, hπ⟩ ↦ hπ ▸
      hybrid_profit_le hV hΛ hw hfeas.1 hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2.1
        (hfeas.2.2.2.2.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) id)

/-- Optimal hybrid profit is at most the quadratic-cost relaxation optimal profit. -/
theorem optProfitH_le_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) (hK : 0 < K) :
    optProfitH V Λ K w_s μ_s μ_o ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
  refine csSup_le (feasibleProfitsH_nonempty V Λ K w_s μ_s μ_o) ?_
  rintro π ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o, hfeas, rfl⟩
  rcases hfeas with ⟨hsplit, hls, hlo, hS, hO⟩
  rcases hO with ⟨hwo, hk, hlamk, hW, heq⟩ | hshut
  · obtain ⟨_, _, hw', hq, hcost⟩ := contractor_quad_cost hK hwo hk heq
    exact le_trans (by rw [profitH_def, profitH_def]; linarith)
      (le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw)
        ⟨p_s, p_o, k_s, k_o ^ 2 / (lam_o * K), k_o, lam_s, lam_o, W_s, W_o, A_s, A_o,
          ⟨hsplit, hls, hlo, hS, Or.inl ⟨hw', hk, hlamk, hW, hq⟩⟩, rfl⟩)
  · exact le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw)
      ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o,
        ⟨hsplit, hls, hlo, hS, Or.inr hshut⟩, rfl⟩

/-- Canonical single-channel customer split placing all joining customers in the first channel. -/
theorem customerSplit_single_left {V p W : ℝ} :
    IsCustomerSplit V p W (V + 1) 0 {θ | 0 ≤ customerUtility V p W θ} ∅ := by
  have hm : Measurable (customerUtility V p W) := by
    rw [show customerUtility V p W = fun θ ↦ V - p - θ * W from
      funext (customerUtility_def V p W)]
    fun_prop
  refine ⟨measurableSet_le measurable_const hm, MeasurableSet.empty, disjoint_empty _,
    fun θ hθ ↦ ⟨hθ, by rw [customerUtility_def]; linarith [mem_ofPred_eq.mp hθ]⟩,
    fun _ h ↦ False.elim h, fun θ _ hns _ ↦ ?_⟩
  rw [mem_ofPred_eq, not_le] at hns; exact ⟨hns.le, by rw [customerUtility_def]; linarith⟩

private lemma feasibleProfitsS_subset_H (V Λ K w_s μ_s μ_o : ℝ) :
    feasibleProfitsS V Λ w_s μ_s ⊆ feasibleProfitsH V Λ K w_s μ_s μ_o ∧
    feasibleProfitsS V Λ w_s μ_s ⊆ feasibleProfitsHQuad V Λ K w_s μ_s μ_o := by
  refine ⟨?_, ?_⟩ <;> rintro π ⟨p_s, k_s, lam_s, W_s, hfeas, rfl⟩
  · rcases hfeas with ⟨hk, hlamk, hW, hlam⟩ | ⟨hk0, hlam0, _, _⟩
    · exact ⟨p_s, V + 1, k_s, 0, 0, lam_s, 0, W_s, 0, {θ | 0 ≤ customerUtility V p_s W_s θ}, ∅,
        ⟨customerSplit_single_left, hlam, by simp, Or.inl ⟨hk, hlamk, hW⟩,
          Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, by rw [profitS_def, profitH_def]; ring⟩
    · rw [hk0, hlam0, profitS_def, mul_zero, mul_zero, sub_zero]
      exact (zero_mem_H V Λ K w_s μ_s μ_o).1
  · rcases hfeas with ⟨hk, hlamk, hW, hlam⟩ | ⟨hk0, hlam0, _, _⟩
    · exact ⟨p_s, V + 1, k_s, 0, 0, lam_s, 0, W_s, 0, {θ | 0 ≤ customerUtility V p_s W_s θ}, ∅,
        ⟨customerSplit_single_left, hlam, by simp, Or.inl ⟨hk, hlamk, hW⟩,
          Or.inr ⟨rfl, rfl, rfl, rfl, le_rfl⟩⟩, by rw [profitS_def, profitH_def]; ring⟩
    · rw [hk0, hlam0, profitS_def, mul_zero, mul_zero, sub_zero]
      exact (zero_mem_H V Λ K w_s μ_s μ_o).2

/-- System S optimal profit is bounded above by Hybrid optimal profit. -/
theorem optProfitS_le_optProfitH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitS V Λ w_s μ_s ≤ optProfitH V Λ K w_s μ_s μ_o :=
  csSup_le_csSup (feasibleProfitsH_bddAbove hV hΛ hw) (feasibleProfitsS_nonempty V Λ w_s μ_s)
    (feasibleProfitsS_subset_H V Λ K w_s μ_s μ_o).1

/-- System S optimal profit is bounded above by the quadratic-cost Hybrid optimal profit. -/
theorem optProfitS_le_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitS V Λ w_s μ_s ≤ optProfitHQuad V Λ K w_s μ_s μ_o :=
  csSup_le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw) (feasibleProfitsS_nonempty V Λ w_s μ_s)
    (feasibleProfitsS_subset_H V Λ K w_s μ_s μ_o).2

/-- System O optimal profit is bounded above by Hybrid optimal profit. -/
theorem optProfitO_le_optProfitH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitO V Λ K μ_o ≤ optProfitH V Λ K w_s μ_s μ_o := by
  refine csSup_le (feasibleProfitsO_nonempty V Λ K μ_o) ?_
  rintro π ⟨p_o, w_o, k_o, lam_o, W_o, hfeas, rfl⟩
  rcases hfeas with ⟨hwo, hk, hlamk, hW, hlam, heq⟩ | ⟨_, hlam0, _, _, _⟩
  · rw [show profitO p_o w_o lam_o = profitH w_s (V + 1) p_o 0 w_o 0 lam_o from by
      rw [profitO_def, profitH_def]; ring]
    exact le_csSup (feasibleProfitsH_bddAbove hV hΛ hw)
      ⟨V + 1, p_o, 0, w_o, k_o, 0, lam_o, 0, W_o, ∅, {θ | 0 ≤ customerUtility V p_o W_o θ},
        ⟨customerSplit_single_left.swap, by simp, hlam, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
          Or.inl ⟨hwo, hk, hlamk, hW, heq⟩⟩, rfl⟩
  · rw [hlam0, profitO_def]; simp only [mul_zero, zero_mul, sub_zero]
    exact le_csSup (feasibleProfitsH_bddAbove hV hΛ hw) (zero_mem_H V Λ K w_s μ_s μ_o).1

/-- Quadratic System O optimal profit is bounded above by quadratic Hybrid optimal profit. -/
theorem optProfitOQuad_le_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitOQuad V Λ K μ_o ≤ optProfitHQuad V Λ K w_s μ_s μ_o := by
  refine csSup_le ⟨0, ⟨V, 0, 0, 0, 0, Or.inr ⟨rfl, rfl, rfl, le_rfl, le_rfl⟩,
    by rw [profitO_def]; ring⟩⟩ ?_
  rintro π ⟨p_o, w_o, k_o, lam_o, W_o, hfeas, rfl⟩
  rcases hfeas with ⟨hwo, hk, hlamk, hW, hlam, hsq⟩ | ⟨_, hlam0, _, _, _⟩
  · rw [show profitO p_o w_o lam_o = profitH w_s (V + 1) p_o 0 w_o 0 lam_o from by
      rw [profitO_def, profitH_def]; ring]
    exact le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw)
      ⟨V + 1, p_o, 0, w_o, k_o, 0, lam_o, 0, W_o, ∅, {θ | 0 ≤ customerUtility V p_o W_o θ},
        ⟨customerSplit_single_left.swap, by simp, hlam, Or.inr ⟨rfl, rfl, rfl, rfl⟩,
          Or.inl ⟨hwo, hk, hlamk, hW, hsq⟩⟩, rfl⟩
  · rw [hlam0, profitO_def]; simp only [mul_zero, zero_mul, sub_zero]
    exact le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ hw) (zero_mem_H V Λ K w_s μ_s μ_o).2

/-- Reduced-form hybrid profit as a function of arrival rates and lead times. -/
def profitHReduced (V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o : ℝ) : ℝ :=
  V * (lam_s + lam_o) -
    (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ -
    (w_s / μ_s) * (W_s⁻¹ + lam_s) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2
/-- Unfolding lemma for `profitHReduced`. -/
theorem profitHReduced_def (V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o : ℝ) :
    profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o =
      V * (lam_s + lam_o) -
        (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ -
        (w_s / μ_s) * (W_s⁻¹ + lam_s) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := rfl

/-! ### Flexible Servers Model -/

/-- Feasibility predicate for the flexible-servers model. -/
def IsFeasibleFlexible (V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
    lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ) (A_s A_o : Set ℝ) : Prop :=
  q_s ∈ Icc 0 1 ∧ q_o ∈ Icc 0 1 ∧ IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
    p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o ∧
  lam_s1 = Λ * unifProb A_s ∧ lam_o1 = Λ * unifProb A_o ∧
  lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1 ∧ lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1 ∧
  ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
    (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0)) ∧
  ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨ (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ 0 ≤ w_o))
/-- Unfolding lemma for `IsFeasibleFlexible`. -/
theorem isFeasibleFlexible_iff {V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
    lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ} :
    IsFeasibleFlexible V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
        lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ↔
      q_s ∈ Icc 0 1 ∧ q_o ∈ Icc 0 1 ∧ IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
        p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o ∧
      lam_s1 = Λ * unifProb A_s ∧ lam_o1 = Λ * unifProb A_o ∧
      lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1 ∧ lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1 ∧
      ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
        (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0)) ∧
      ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o}) ∨
        (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ 0 ≤ w_o)) := Iff.rfl

/-- Quadratic-cost relaxation of the flexible-servers feasibility predicate. -/
def IsFeasibleFlexibleQuad (V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
    lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ) (A_s A_o : Set ℝ) : Prop :=
  q_s ∈ Icc 0 1 ∧ q_o ∈ Icc 0 1 ∧ IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
    p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o ∧
  lam_s1 = Λ * unifProb A_s ∧ lam_o1 = Λ * unifProb A_o ∧
  lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1 ∧ lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1 ∧
  ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
    (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0)) ∧
  ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
    k_o ^ 2 = lam_o * K * w_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ 0 ≤ w_o))
/-- Unfolding lemma for `IsFeasibleFlexibleQuad`. -/
theorem isFeasibleFlexibleQuad_iff {V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
    lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ} :
    IsFeasibleFlexibleQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
        lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ↔
      q_s ∈ Icc 0 1 ∧ q_o ∈ Icc 0 1 ∧ IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
        p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o ∧
      lam_s1 = Λ * unifProb A_s ∧ lam_o1 = Λ * unifProb A_o ∧
      lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1 ∧ lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1 ∧
      ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
        (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0)) ∧
      ((0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        k_o ^ 2 = lam_o * K * w_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ W_o = 0 ∧ 0 ≤ w_o)) := Iff.rfl

/-- Platform profit under the flexible-servers model. -/
def profitFlexible (w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o : ℝ) : ℝ :=
  p_s * lam_s1 + p_o * lam_o1 - w_s * k_s - lam_o * w_o
/-- Unfolding lemma for `profitFlexible`. -/
theorem profitFlexible_def (w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o : ℝ) :
    profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o =
      p_s * lam_s1 + p_o * lam_o1 - w_s * k_s - lam_o * w_o := rfl

/-- Equivalence between forward assignment equations and inverse arrival formulas
when `q_s + q_o ≠ 1`. -/
theorem flexible_arrival_iff {q_s q_o lam_s1 lam_o1 lam_s lam_o : ℝ} (hq : q_s + q_o ≠ 1) :
    (lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1 ∧ lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1) ↔
    (lam_s1 = (lam_s - q_o * (lam_s + lam_o)) / (1 - q_s - q_o) ∧
      lam_o1 = (lam_o - q_s * (lam_s + lam_o)) / (1 - q_s - q_o)) := by
  have hne : 1 - q_s - q_o ≠ 0 := fun h0 ↦ hq (by linarith)
  constructor
  · rintro ⟨hs, ho⟩; constructor <;> { rw [hs, ho]; field_simp; ring }
  · rintro ⟨hs1, ho1⟩; constructor <;> { rw [hs1, ho1]; field_simp; ring }

/-- Rewrites `profitFlexible` in terms of `(lam_s, lam_o)` when `q_s + q_o ≠ 1`. -/
theorem profitFlexible_eq_of_add_ne_one {w_s p_s p_o k_s w_o q_s q_o lam_s1 lam_o1 lam_s lam_o : ℝ}
    (hq : q_s + q_o ≠ 1) (hs : lam_s = (1 - q_s) * lam_s1 + q_o * lam_o1)
    (ho : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1) :
    profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o =
      p_s * ((lam_s - q_o * (lam_s + lam_o)) / (1 - q_s - q_o)) +
      p_o * ((lam_o - q_s * (lam_s + lam_o)) / (1 - q_s - q_o)) - w_s * k_s - lam_o * w_o := by
  obtain ⟨hs1, ho1⟩ := (flexible_arrival_iff hq).mp ⟨hs, ho⟩; rw [profitFlexible_def, hs1, ho1]

/-- Set of achievable profits under the flexible-servers model. -/
def feasibleProfitsFlexible (V Λ K w_s μ_s μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_s p_o k_s w_o k_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o,
    IsFeasibleFlexible V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
      lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ∧
    π = profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o}
/-- Membership characterization for `feasibleProfitsFlexible`. -/
@[simp] theorem mem_feasibleProfitsFlexible_iff {V Λ K w_s μ_s μ_o π : ℝ} :
    π ∈ feasibleProfitsFlexible V Λ K w_s μ_s μ_o ↔
      ∃ p_s p_o k_s w_o k_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o,
        IsFeasibleFlexible V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
          lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ∧
        π = profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o := Iff.rfl
/-- Optimal profit under the flexible-servers model. -/
def optProfitFlexible (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  sSup (feasibleProfitsFlexible V Λ K w_s μ_s μ_o)
/-- Unfolding lemma for `optProfitFlexible`. -/
theorem optProfitFlexible_def (V Λ K w_s μ_s μ_o : ℝ) :
    optProfitFlexible V Λ K w_s μ_s μ_o = sSup (feasibleProfitsFlexible V Λ K w_s μ_s μ_o) := rfl

/-- Set of achievable profits under the quadratic-cost flexible-servers relaxation. -/
def feasibleProfitsFlexibleQuad (V Λ K w_s μ_s μ_o : ℝ) : Set ℝ :=
  {π | ∃ p_s p_o k_s w_o k_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o,
    IsFeasibleFlexibleQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
      lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ∧
    π = profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o}
/-- Membership characterization for `feasibleProfitsFlexibleQuad`. -/
@[simp] theorem mem_feasibleProfitsFlexibleQuad_iff {V Λ K w_s μ_s μ_o π : ℝ} :
    π ∈ feasibleProfitsFlexibleQuad V Λ K w_s μ_s μ_o ↔
      ∃ p_s p_o k_s w_o k_o q_s q_o lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o,
        IsFeasibleFlexibleQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o q_s q_o
          lam_s1 lam_o1 lam_s lam_o W_s W_o A_s A_o ∧
        π = profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o := Iff.rfl
/-- Optimal profit under the quadratic-cost flexible-servers relaxation. -/
def optProfitFlexibleQuad (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  sSup (feasibleProfitsFlexibleQuad V Λ K w_s μ_s μ_o)
/-- Unfolding lemma for `optProfitFlexibleQuad`. -/
theorem optProfitFlexibleQuad_def (V Λ K w_s μ_s μ_o : ℝ) :
    optProfitFlexibleQuad V Λ K w_s μ_s μ_o =
      sSup (feasibleProfitsFlexibleQuad V Λ K w_s μ_s μ_o) := rfl

private lemma flexible_bddAbove_aux {V Λ w_s μ_s p_s p_o k_s w_o q_s q_o
    lam_s1 lam_o1 lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) (hq_s : q_s ∈ Icc 0 1) (hq_o : q_o ∈ Icc 0 1)
    (hsplit : IsCustomerSplit V p_s ((1 - q_s) * W_s + q_s * W_o)
      p_o (q_o * W_s + (1 - q_o) * W_o) A_s A_o)
    (hls1 : lam_s1 = Λ * unifProb A_s) (hlo1 : lam_o1 = Λ * unifProb A_o)
    (hlo : lam_o = q_s * lam_s1 + (1 - q_o) * lam_o1)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0))
    (hO : (0 ≤ w_o ∧ 0 < W_o) ∨ (0 ≤ w_o ∧ W_o = 0)) :
    profitFlexible w_s p_s p_o k_s w_o lam_s1 lam_o1 lam_o ≤ V * Λ := by
  have hks : 0 ≤ k_s := by rcases hS with h | h <;> linarith
  have hWs : 0 ≤ W_s := by
    rcases hS with h | h <;> [exact h.2.2 ▸ (leadTime_pos h.2.1).le; exact h.2.2.ge]
  have hwo : 0 ≤ w_o := by rcases hO with h | h <;> exact h.1
  have hWo : 0 ≤ W_o := by rcases hO with h | h <;> linarith [h.2]
  have hrev := split_rev_le hV hΛ
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hq_s.2) hWs) (mul_nonneg hq_s.1 hWo))
    (add_nonneg (mul_nonneg hq_o.1 hWs) (mul_nonneg (sub_nonneg.mpr hq_o.2) hWo)) hsplit hls1 hlo1
  have hlo_nn : 0 ≤ lam_o := hlo ▸ add_nonneg
    (mul_nonneg hq_s.1 (hls1 ▸ mul_nonneg hΛ (unifProb_nonneg _)))
    (mul_nonneg (sub_nonneg.mpr hq_o.2) (hlo1 ▸ mul_nonneg hΛ (unifProb_nonneg _)))
  rw [profitFlexible_def]; nlinarith [mul_nonneg hw hks, mul_nonneg hlo_nn hwo]

private lemma hybrid_to_flexible_profit {V Λ w_s μ_s p_s p_o k_s w_o lam_s lam_o W_s W_o : ℝ}
    {A_s A_o : Set ℝ} (hs : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hls : lam_s = Λ * unifProb A_s) (hlo : lam_o = Λ * unifProb A_o)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0)) :
    (0 : ℝ) ∈ Icc 0 1 ∧
    IsCustomerSplit V p_s ((1 - 0) * W_s + 0 * W_o) p_o (0 * W_s + (1 - 0) * W_o) A_s A_o ∧
    lam_s = Λ * unifProb A_s ∧ lam_o = Λ * unifProb A_o ∧
    lam_s = (1 - 0) * lam_s + 0 * lam_o ∧ lam_o = 0 * lam_s + (1 - 0) * lam_o ∧
    ((0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ W_s = 0)) ∧
    profitH w_s p_s p_o k_s w_o lam_s lam_o =
      profitFlexible w_s p_s p_o k_s w_o lam_s lam_o lam_o :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using hs, hls, hlo, by ring, by ring,
    hS.imp id fun h ↦ ⟨h.1, h.2.1, h.2.2.2⟩, by rw [profitH_def, profitFlexible_def]; ring⟩

/-- `feasibleProfitsFlexible` and `feasibleProfitsFlexibleQuad` are bounded above by `V * Λ`. -/
theorem flexible_bddAbove_pair {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    BddAbove (feasibleProfitsFlexible V Λ K w_s μ_s μ_o) ∧
    BddAbove (feasibleProfitsFlexibleQuad V Λ K w_s μ_s μ_o) := by
  refine ⟨⟨V * Λ, ?_⟩, ⟨V * Λ, ?_⟩⟩ <;>
  · rintro π ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨hq_s, hq_o, hsplit, hls1, hlo1, _, hlo, hS, hO⟩, rfl⟩
    refine flexible_bddAbove_aux hV hΛ hw hq_s hq_o hsplit hls1 hlo1 hlo hS ?_
    rcases hO with ⟨hwo, _, hlt, hW, _⟩ | ⟨_, _, hW, hwo⟩
    · exact Or.inl ⟨hwo, hW ▸ leadTime_pos hlt⟩
    · exact Or.inr ⟨hwo, hW⟩

/-- Hybrid optimal profit is at most Flexible optimal profit (`q_s = q_o = 0` embedding). -/
theorem optProfitH_le_optProfitFlexible {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitH V Λ K w_s μ_s μ_o ≤ optProfitFlexible V Λ K w_s μ_s μ_o := by
  refine csSup_le (feasibleProfitsH_nonempty V Λ K w_s μ_s μ_o) ?_
  rintro π ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o, ⟨hs, hls, hlo, hS, hO⟩, rfl⟩
  obtain ⟨hq0, hsp, h1, h2, h3, h4, hS', hpeq⟩ := hybrid_to_flexible_profit hs hls hlo hS
  rw [hpeq]
  exact le_csSup (flexible_bddAbove_pair hV hΛ hw).1 ⟨p_s, p_o, k_s, w_o, k_o, 0, 0, lam_s, lam_o,
    lam_s, lam_o, W_s, W_o, A_s, A_o, ⟨hq0, hq0, hsp, h1, h2, h3, h4, hS',
      hO.imp id fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩, rfl⟩

/-- Quadratic Hybrid optimal profit is at most quadratic Flexible optimal profit. -/
theorem optProfitHQuad_le_optProfitFlexibleQuad {V Λ K w_s μ_s μ_o : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w_s) :
    optProfitHQuad V Λ K w_s μ_s μ_o ≤ optProfitFlexibleQuad V Λ K w_s μ_s μ_o := by
  refine csSup_le ⟨0, (zero_mem_H V Λ K w_s μ_s μ_o).2⟩ ?_
  rintro π ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o, ⟨hs, hls, hlo, hS, hO⟩, rfl⟩
  obtain ⟨hq0, hsp, h1, h2, h3, h4, hS', hpeq⟩ := hybrid_to_flexible_profit hs hls hlo hS
  rw [hpeq]
  exact le_csSup (flexible_bddAbove_pair hV hΛ hw).2 ⟨p_s, p_o, k_s, w_o, k_o, 0, 0, lam_s, lam_o,
    lam_s, lam_o, W_s, W_o, A_s, A_o, ⟨hq0, hq0, hsp, h1, h2, h3, h4, hS',
      hO.imp id fun h ↦ ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩, rfl⟩

end Papers.arxiv_2411_06793
