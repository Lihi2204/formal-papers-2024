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

public import Papers.arxiv_2411_06793.SystemS
public import Papers.arxiv_2411_06793.SystemO
import Papers.arxiv_2411_06793.Flexible

/-!
# Hybrid Variable Reductions: Single-Channel Dominance and Full-Coverage Elimination

Formalizes the first half of Online Appendix Section EC-1 of Lu, Weng, and Xiao (*Service
Deployment in the On-Demand Economy: Employees, Contractors, or Both?*, `arXiv:2411.06793v1`)
under standard Lean axioms: dominance of System O when `V ≤ barCs`, reduction of the hybrid
optimization problem to the four-variable subproblem `piH4` (`lem-subproblem`), and elimination of
`lam_s` to the full-coverage three-variable problem `piH3` (`lem-solve-ls`).

## Main declarations

- `optProfitHQuad_eq_optProfitOQuad_of_le_barCs`, `optProfitH_eq_optProfitO_of_le_barCs`:
  System O coincides with the hybrid optimum whenever `V ≤ barCs Λ w_s μ_s`.
- `IsHybridReduced4`, `piH4`, `exists_isFeasibleHQuad_of_reduced4`,
  `optProfitHQuad_eq_max_piH4`: reduction of `optProfitHQuad` to `max pi^S (max pi^O piH4)`.
- `InRegionD3`, `InRegionD6`, `piH3`, `optProfitHQuad_eq_max_piH3`: elimination of `lam_s` to
  the full-coverage regions `InRegionD3 ∪ InRegionD6` when `barCs Λ w_s μ_s < V`.

## Source correspondence

- Online Appendix Section EC-1 (`lem-subproblem`, `lem-solve-ls`, `main.tex` lines 1989–2007 and
  2396–2630) of `arXiv:2411.06793`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Set

/-! ### Section 1: Single-Channel Bounds and Dominance of System O Below `barCs` -/

private lemma price_le_of_prob_pos {V p W : ℝ} {A : Set ℝ} (hW : 0 < W) (hpos : 0 < unifProb A)
    (hA : ∀ θ ∈ A, 0 ≤ customerUtility V p W θ) : p ≤ V - unifProb A * W := by
  obtain ⟨θ₀, hθ₀A, hθ₀I⟩ := exists_mem_Ioc_of_unifProb_pos hpos
  have hu₀ := hA θ₀ hθ₀A; rw [customerUtility_def] at hu₀
  by_contra hlt; have hdiv : (V - p) / W < unifProb A := (div_lt_iff₀ hW).mpr (by linarith)
  obtain ⟨θ, hθA, hθt, _⟩ := exists_mem_Icc_ge_of_unifProb (s := A)
    (t := ((V - p) / W + unifProb A) / 2)
    (by linarith [div_nonneg (by nlinarith [hθ₀I.1] : 0 ≤ V - p) hW.le]) (by linarith)
  have huθ := hA θ hθA; rw [customerUtility_def] at huθ
  have h1 : (V - p) / W < θ := lt_of_lt_of_le (by linarith) hθt
  have h2 : V - p < θ * W := (div_lt_iff₀ hW).mp h1
  linarith

/-- Realizes a positive arrival rate `lam ≤ Λ` via the single-channel price `V - lam / Λ * W`. -/
theorem single_channel_arrival {V Λ lam W : ℝ} (hΛ : 0 < Λ) (hW : 0 < W)
    (hlam0 : 0 < lam) (hlamΛ : lam ≤ Λ) :
    lam = arrivalRateS V Λ (V - lam / Λ * W) W := by
  rw [arrivalRateS_eq_of_pos hW, show (V - (V - lam / Λ * W)) / W = lam / Λ from by
    field_simp; ring, min_eq_left ((div_le_one hΛ).mpr hlamΛ),
    max_eq_right (div_nonneg hlam0.le hΛ.le)]; field_simp

/-- Decomposes any hybrid feasible allocation satisfying contractor condition `P` into shutdown,
single-channel S, single-channel O, or strictly two-channel interior with revenue bound. -/
theorem hybrid_channel_cases {V Λ w_s μ_s μ_o : ℝ} {P : ℝ → ℝ → ℝ → Prop}
    {p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hsplit : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hls : lam_s = Λ * unifProb A_s) (hlo : lam_o = Λ * unifProb A_o)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0))
    (hO : (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        P w_o k_o lam_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o)) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ 0 ∨
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ optProfitS V Λ w_s μ_s ∨
    (∃ p_o', (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        lam_o = arrivalRateS V Λ p_o' W_o ∧ P w_o k_o lam_o) ∧
      profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ profitO p_o' w_o lam_o) ∨
    (0 < lam_s ∧ 0 < W_s ∧ 0 < lam_o ∧ 0 < W_o ∧ lam_s + lam_o ≤ Λ ∧
      k_s = (W_s⁻¹ + lam_s) / μ_s ∧
      (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧ P w_o k_o lam_o) ∧
      p_s * lam_s + p_o * lam_o ≤ V * (lam_s + lam_o) -
        (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ) := by
  have hks_nn : 0 ≤ k_s := by rcases hS with h | h <;> linarith
  have hsum : lam_s + lam_o ≤ Λ := by
    rw [hls, hlo, ← mul_add]; exact mul_le_of_le_one_right hΛ.le hsplit.unifProb_add_le_one
  have hsp := isCustomerSplit_iff.mp hsplit
  rcases eq_or_lt_of_le (hls ▸ mul_nonneg hΛ.le (unifProb_nonneg A_s)) with hls0 | hls_p <;>
    rcases eq_or_lt_of_le (hlo ▸ mul_nonneg hΛ.le (unifProb_nonneg A_o)) with hlo0 | hlo_p
  · left; rw [profitH_def, ← hls0, ← hlo0]; nlinarith [mul_nonneg hw.le hks_nn]
  · right; right; left
    rcases hO with ⟨hwo, hko, hlto, hWo_eq, hP⟩ | ⟨_, hlo0', _, _, _⟩; swap; · linarith
    have hWo := hWo_eq ▸ leadTime_pos hlto
    have hpo := price_le_of_prob_pos hWo ((mul_pos_iff_of_pos_left hΛ).mp (hlo ▸ hlo_p))
      fun θ hθ ↦ (hsp.2.2.2.2.1 θ hθ).1
    rw [show unifProb A_o = lam_o / Λ from by rw [hlo]; field_simp] at hpo
    refine ⟨V - lam_o / Λ * W_o, ⟨hwo, hko, hlto, hWo_eq,
      single_channel_arrival hΛ hWo hlo_p (by linarith), hP⟩, ?_⟩
    rw [profitH_def, profitO_def, ← hls0]
    nlinarith [mul_le_mul_of_nonneg_right hpo hlo_p.le, mul_nonneg hw.le hks_nn]
  · right; left
    rcases hS with ⟨hks, hlts, hWs_eq⟩ | ⟨_, hls0', _, _⟩; swap; · linarith
    have hWs := hWs_eq ▸ leadTime_pos hlts
    have hps := price_le_of_prob_pos hWs ((mul_pos_iff_of_pos_left hΛ).mp (hls ▸ hls_p))
      fun θ hθ ↦ (hsp.2.2.2.1 θ hθ).1
    rw [show unifProb A_s = lam_s / Λ from by rw [hls]; field_simp] at hps
    have hleS : profitH w_s p_s p_o k_s w_o lam_s lam_o ≤
        profitS w_s (V - lam_s / Λ * W_s) k_s lam_s := by
      rw [profitH_def, profitS_def, ← hlo0]; nlinarith [mul_le_mul_of_nonneg_right hps hls_p.le]
    have hfS : IsFeasibleS V Λ μ_s (V - lam_s / Λ * W_s) k_s lam_s W_s :=
      isFeasibleS_iff.mpr (Or.inl ⟨hks, hlts, hWs_eq,
        single_channel_arrival hΛ hWs hls_p (by linarith)⟩)
    exact hleS.trans ((profitS_le_optProfitSFormula hΛ hw hμs hfS).trans_eq
      (optProfitS_eq hΛ hw hμs).symm)
  · right; right; right
    rcases hS with ⟨_, hlts, hWs_eq⟩ | ⟨_, hls0', _, _⟩; swap; · linarith
    rcases hO with ⟨hwo, hko, hlto, hWo_eq, hP⟩ | ⟨_, hlo0', _, _, _⟩; swap; · linarith
    have hWs := hWs_eq ▸ leadTime_pos hlts; have hWo := hWo_eq ▸ leadTime_pos hlto
    have hinv : W_s⁻¹ = k_s * μ_s - lam_s := by rw [hWs_eq, leadTime_def, inv_inv]
    have hrev := mul_le_mul_of_nonneg_left (hsplit.rev_le hWs hWo) hΛ.le
    have hR : Λ * (V * (unifProb A_s + unifProb A_o) - ((unifProb A_s) ^ 2 * W_s +
        2 * unifProb A_s * unifProb A_o * min W_s W_o + (unifProb A_o) ^ 2 * W_o)) =
        V * (lam_s + lam_o) -
          (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ := by
      rw [show unifProb A_s = lam_s / Λ from by rw [hls]; field_simp,
        show unifProb A_o = lam_o / Λ from by rw [hlo]; field_simp, min_comm W_s W_o]; field_simp
    have hlamR : Λ * (p_s * unifProb A_s + p_o * unifProb A_o) = p_s * lam_s + p_o * lam_o := by
      rw [hls, hlo]; ring
    exact ⟨hls_p, hWs, hlo_p, hWo, hsum, by rw [eq_div_iff hμs.ne']; linarith,
      ⟨hwo, hko, hlto, hWo_eq, hP⟩, by linarith⟩

private lemma hybrid_le_of_le_barCs {V Λ w_s μ_s μ_o M : ℝ} {P : ℝ → ℝ → ℝ → Prop}
    {p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hV : V ≤ barCs Λ w_s μ_s) (hM0 : 0 ≤ M)
    (hsplit : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hls : lam_s = Λ * unifProb A_s) (hlo : lam_o = Λ * unifProb A_o)
    (hS : (0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s) ∨
      (k_s = 0 ∧ lam_s = 0 ∧ A_s = ∅ ∧ W_s = 0))
    (hO : (0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        P w_o k_o lam_o) ∨ (k_o = 0 ∧ lam_o = 0 ∧ A_o = ∅ ∧ W_o = 0 ∧ 0 ≤ w_o))
    (hOM : ∀ p_o', 0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
        lam_o = arrivalRateS V Λ p_o' W_o ∧ P w_o k_o lam_o → profitO p_o' w_o lam_o ≤ M) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ M := by
  have hS0 : optProfitS V Λ w_s μ_s = 0 := hV.eq_or_lt.elim
    (fun h ↦ by rw [h, optProfitS_eq_of_ge hΛ hw hμs le_rfl, sub_self, mul_zero])
    (optProfitS_eq_of_lt hΛ hw hμs)
  rcases hybrid_channel_cases hΛ hw hμs hsplit hls hlo hS hO with
      hle0 | hleS | ⟨p_o', hOq, hleO⟩ | ⟨hls_p, hWs, hlo_p, hWo, hsum, hks, hOact, hrev⟩
  · exact hle0.trans hM0
  · exact (hS0 ▸ hleS).trans hM0
  · exact hleO.trans (hOM p_o' hOq)
  · obtain ⟨hwo, hko, hlto, hWo_eq, hP⟩ := hOact
    have hmul : Real.sqrt (W_s / Λ) * Real.sqrt (w_s / (μ_s * W_s)) =
        Real.sqrt (w_s / (Λ * μ_s)) := by
      rw [← Real.sqrt_mul (div_nonneg hWs.le hΛ.le)]; congr 1; field_simp
    have hamgm : 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) ≤
        lam_s ^ 2 * W_s / Λ + w_s / (μ_s * W_s) := by
      rw [mul_div_assoc]
      linear_combination
        sq_nonneg (lam_s * Real.sqrt (W_s / Λ) - Real.sqrt (w_s / (μ_s * W_s))) +
        lam_s ^ 2 * Real.sq_sqrt (div_nonneg hWs.le hΛ.le) - 2 * lam_s * hmul +
        Real.sq_sqrt (div_nonneg hw.le (mul_pos hμs hWs).le)
    have hcross : 0 < 2 * lam_s * lam_o * min W_o W_s / Λ := by
      have : 0 < min W_o W_s := lt_min hWo hWs; positivity
    have hwk : w_s * k_s = w_s / (μ_s * W_s) + lam_s * (w_s / μ_s) := by rw [hks]; field_simp
    have hbar := mul_nonpos_of_nonneg_of_nonpos hls_p.le (sub_nonpos.mpr hV)
    rw [barCs_def] at hbar; rw [add_div, add_div] at hrev
    have hleO : profitH w_s p_s p_o k_s w_o lam_s lam_o ≤
        profitO (V - lam_o / Λ * W_o) w_o lam_o := by
      rw [profitH_def, profitO_def, hwk]
      linarith [
        show (V - lam_o / Λ * W_o) * lam_o = V * lam_o - lam_o ^ 2 * W_o / Λ by ring,
        show lam_s * (V - (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s)))) =
          V * lam_s - lam_s * (w_s / μ_s) - 2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) by ring]
    exact hleO.trans (hOM (V - lam_o / Λ * W_o) ⟨hwo, hko, hlto, hWo_eq,
      single_channel_arrival hΛ hWo hlo_p (by linarith), hP⟩)

/-- When `V ≤ barCs Λ w_s μ_s`, quadratic-cost hybrid optimal profit coincides with System O. -/
theorem optProfitHQuad_eq_optProfitOQuad_of_le_barCs {V Λ K w_s μ_s μ_o : ℝ} (hV0 : 0 < V)
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : V ≤ barCs Λ w_s μ_s) : optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o := by
  refine le_antisymm ?_ (optProfitOQuad_le_optProfitHQuad hV0.le hΛ.le hw.le)
  rw [optProfitHQuad_def]
  refine csSup_le (feasibleProfitsHQuad_nonempty V Λ K w_s μ_s μ_o) fun π hmem ↦ ?_
  obtain ⟨_, _, _, w_o, k_o, _, lam_o, _, W_o, _, _, hfeas, rfl⟩ :=
    mem_feasibleProfitsHQuad_iff.mp hmem
  obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hfeas
  exact hybrid_le_of_le_barCs (P := fun w_o k_o lam_o ↦ k_o ^ 2 = lam_o * K * w_o) hΛ hw hμs hV
    ((optProfitO_pos hV0 hΛ hK hμo).le.trans (optProfitO_le_optProfitOQuad hV0.le hΛ.le hK))
    hsplit hls hlo hS hO fun p_o' hOq ↦ by
      rw [optProfitOQuad_def]; exact le_csSup (feasibleProfitsOQuad_bddAbove hV0.le hΛ.le)
        ⟨p_o', w_o, k_o, lam_o, W_o, isFeasibleOQuad_iff.mpr (Or.inl hOq), rfl⟩

/-- When `V ≤ barCs Λ w_s μ_s`, exact hybrid optimal profit coincides with System O. -/
theorem optProfitH_eq_optProfitO_of_le_barCs {V Λ K w_s μ_s μ_o : ℝ} (hV0 : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : V ≤ barCs Λ w_s μ_s) :
    optProfitH V Λ K w_s μ_s μ_o = optProfitO V Λ K μ_o := by
  refine le_antisymm ?_ (optProfitO_le_optProfitH hV0.le hΛ.le hw.le); rw [optProfitH_def]
  refine csSup_le (feasibleProfitsH_nonempty V Λ K w_s μ_s μ_o) fun π hmem ↦ ?_
  obtain ⟨_, _, _, w_o, k_o, _, lam_o, _, W_o, _, _, hfeas, rfl⟩ :=
    mem_feasibleProfitsH_iff.mp hmem
  obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleH_iff.mp hfeas
  have hbdd : BddAbove (feasibleProfitsO V Λ K μ_o) := ⟨V * Λ, fun π hπ ↦ by
    obtain ⟨p', w', _, l', W', hf, rfl⟩ := mem_feasibleProfitsO_iff.mp hπ; rw [profitO_def]
    rcases isFeasibleO_iff.mp hf with ⟨hw', _, hl', hW', ha', _⟩ | ⟨_, hl0, _, _, _⟩
    · linarith [single_channel_rev_le hV0.le hΛ.le (hW' ▸ leadTime_pos hl') ha',
        mul_nonneg (ha' ▸ arrivalRateS_nonneg hΛ.le) hw']
    · rw [hl0]; simp [mul_nonneg hV0.le hΛ.le]⟩
  exact hybrid_le_of_le_barCs
    (P := fun w_o k_o lam_o ↦ k_o = K * unifProb {r | r ≤ lam_o * w_o / k_o})
    hΛ hw hμs hV (optProfitO_pos hV0 hΛ hK hμo).le hsplit hls hlo hS hO fun p_o' hOe ↦ by
      rw [optProfitO_def]
      exact le_csSup hbdd ⟨p_o', w_o, k_o, lam_o, W_o, isFeasibleO_iff.mpr (Or.inl hOe), rfl⟩

/-! ### Section 2: Reduction to the Four-Variable Hybrid Subproblem -/

/-- Interior domain of the four-variable reduced hybrid problem. -/
def IsHybridReduced4 (Λ lam_s W_s lam_o W_o : ℝ) : Prop :=
  0 < lam_s ∧ 0 < W_s ∧ 0 < lam_o ∧ 0 < W_o ∧ lam_s + lam_o ≤ Λ
/-- Unfolding characterization of `IsHybridReduced4`. -/
@[simp] theorem isHybridReduced4_iff {Λ lam_s W_s lam_o W_o : ℝ} :
    IsHybridReduced4 Λ lam_s W_s lam_o W_o ↔
      0 < lam_s ∧ 0 < W_s ∧ 0 < lam_o ∧ 0 < W_o ∧ lam_s + lam_o ≤ Λ := .rfl

/-- Supremum of the four-variable reduced hybrid objective over `IsHybridReduced4`. -/
def piH4 (V Λ K w_s μ_s μ_o : ℝ) : ℝ := sSup {π | ∃ ls ws lo wo,
  IsHybridReduced4 Λ ls ws lo wo ∧ π = profitHReduced V Λ K w_s μ_s μ_o ls ws lo wo}
/-- Unfolding lemma for `piH4`. -/
theorem piH4_def (V Λ K w_s μ_s μ_o : ℝ) : piH4 V Λ K w_s μ_s μ_o = sSup {π | ∃ ls ws lo wo,
    IsHybridReduced4 Λ ls ws lo wo ∧ π = profitHReduced V Λ K w_s μ_s μ_o ls ws lo wo} := by rfl

/-- Any quadratic-cost hybrid feasible point with `k_o ≤ K` is feasible in the exact model. -/
theorem IsFeasibleHQuad.to_isFeasibleH_of_le
    {V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o : ℝ} {A_s A_o : Set ℝ} (hK : 0 < K)
    (hkK : k_o ≤ K)
    (hf : IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o) :
    IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o := by
  obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hf
  refine isFeasibleH_iff.mpr ⟨hsplit, hls, hlo, hS, hO.imp ?_ id⟩
  rintro ⟨hwo, hko, hlto, hWo_eq, hsq⟩; refine ⟨hwo, hko, hlto, hWo_eq, ?_⟩
  change k_o = K * unifProb (Iic _)
  rw [show lam_o * w_o / k_o = k_o / K from by field_simp; linarith, unifProb_Iic,
    min_eq_left ((div_le_one hK).mpr hkK), max_eq_right (div_nonneg hko.le hK.le)]; field_simp

private lemma split_realize_of_le {V Λ lam_1 W_1 lam_2 W_2 : ℝ} (hΛ : 0 < Λ) (hl1 : 0 < lam_1)
    (hW1 : 0 < W_1) (hl2 : 0 < lam_2) (hW : W_1 ≤ W_2) (hsum : lam_1 + lam_2 ≤ Λ) :
    IsCustomerSplit V (V - (lam_1 + lam_2) / Λ * W_1) W_1
      (V - (lam_1 * W_1 + lam_2 * W_2) / Λ) W_2
      (Ioc (lam_2 / Λ) ((lam_1 + lam_2) / Λ)) (Icc 0 (lam_2 / Λ)) ∧
    lam_1 = Λ * unifProb (Ioc (lam_2 / Λ) ((lam_1 + lam_2) / Λ)) ∧
    lam_2 = Λ * unifProb (Icc 0 (lam_2 / Λ)) ∧
    (V - (lam_1 + lam_2) / Λ * W_1) * lam_1 + (V - (lam_1 * W_1 + lam_2 * W_2) / Λ) * lam_2 =
      V * (lam_1 + lam_2) -
        (lam_1 ^ 2 * W_1 + 2 * lam_1 * lam_2 * W_1 + lam_2 ^ 2 * W_2) / Λ := by
  have hy2 : 0 < lam_2 / Λ := div_pos hl2 hΛ
  have hysum : (lam_1 + lam_2) / Λ ≤ 1 := (div_le_one hΛ).mpr hsum
  have hy12 : lam_2 / Λ < (lam_1 + lam_2) / Λ := (div_lt_div_iff_of_pos_right hΛ).mpr (by linarith)
  have hdif : (lam_1 + lam_2) / Λ * W_1 - (lam_1 * W_1 + lam_2 * W_2) / Λ =
      -(lam_2 / Λ * (W_2 - W_1)) := by ring
  refine ⟨isCustomerSplit_iff.mpr ⟨measurableSet_Ioc, measurableSet_Icc,
      disjoint_left.mpr fun θ h1 h2 ↦ by linarith [h1.1, h2.2],
      fun θ ⟨hθ1, hθ2⟩ ↦ by rw [customerUtility_def, customerUtility_def]; exact ⟨by nlinarith,
        by nlinarith [mul_le_mul_of_nonneg_right hθ1.le (sub_nonneg.mpr hW)]⟩,
      fun θ ⟨_, hθ2⟩ ↦ by
        rw [customerUtility_def, customerUtility_def]
        have hW2 : 0 ≤ W_2 := hW1.le.trans hW
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hθ2 (sub_nonneg.mpr hW)],
          by nlinarith [mul_le_mul_of_nonneg_right hθ2 (sub_nonneg.mpr hW)]⟩,
      fun θ ⟨hθ0, _⟩ hns hno ↦ by
        have hgt2 : lam_2 / Λ < θ := lt_of_not_ge fun hle ↦ hno ⟨hθ0, hle⟩
        have hgt12 : (lam_1 + lam_2) / Λ < θ := lt_of_not_ge fun hle ↦ hns ⟨hgt2, hle⟩
        rw [customerUtility_def, customerUtility_def]; exact ⟨by nlinarith,
          by nlinarith [mul_le_mul_of_nonpos_left hW (by linarith : lam_2 / Λ - θ ≤ 0)]⟩⟩,
    by rw [unifProb_Ioc, min_eq_left hysum, max_eq_right hy2.le,
        max_eq_right (sub_nonneg.mpr hy12.le)]; field_simp; ring,
    by rw [unifProb_Icc, min_eq_left (hy12.le.trans hysum), max_eq_right le_rfl, sub_zero,
        max_eq_right hy2.le]; field_simp, by field_simp; ring⟩

/-- Every four-variable reduced hybrid point is realized by an explicit `IsFeasibleHQuad` tuple
achieving `profitHReduced` (and satisfying `IsFeasibleH` whenever `k_o ≤ K`). -/
theorem exists_isFeasibleHQuad_of_reduced4 {V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hred : IsHybridReduced4 Λ lam_s W_s lam_o W_o) :
    ∃ p_s p_o k_s w_o k_o A_s A_o,
      k_s = (W_s⁻¹ + lam_s) / μ_s ∧ k_o = (W_o⁻¹ + lam_o) / μ_o ∧ w_o = k_o ^ 2 / (lam_o * K) ∧
      (if W_s ≤ W_o then
        p_s = V - (lam_s + lam_o) / Λ * W_s ∧ p_o = V - (lam_s * W_s + lam_o * W_o) / Λ
       else
        p_o = V - (lam_s + lam_o) / Λ * W_o ∧ p_s = V - (lam_s * W_s + lam_o * W_o) / Λ) ∧
      IsFeasibleHQuad V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o ∧
      profitH w_s p_s p_o k_s w_o lam_s lam_o =
        profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o ∧
      (k_o ≤ K → IsFeasibleH V Λ K μ_s μ_o p_s p_o k_s w_o k_o lam_s lam_o W_s W_o A_s A_o) := by
  obtain ⟨hls, hWs, hlo, hWo, hsum⟩ := isHybridReduced4_iff.mp hred
  let k_s := (W_s⁻¹ + lam_s) / μ_s; let k_o := (W_o⁻¹ + lam_o) / μ_o
  let w_o := k_o ^ 2 / (lam_o * K)
  have hS : 0 < k_s ∧ lam_s < k_s * μ_s ∧ W_s = leadTime k_s μ_s lam_s := by
    have hd : k_s * μ_s - lam_s = W_s⁻¹ := by dsimp [k_s]; field_simp; ring
    have hks_pos : 0 < k_s := by dsimp [k_s]; positivity
    exact ⟨hks_pos, by linarith [inv_pos.mpr hWs], by rw [leadTime_def, hd, inv_inv]⟩
  have hO : 0 ≤ w_o ∧ 0 < k_o ∧ lam_o < k_o * μ_o ∧ W_o = leadTime k_o μ_o lam_o ∧
      k_o ^ 2 = lam_o * K * w_o := by
    have hd : k_o * μ_o - lam_o = W_o⁻¹ := by dsimp [k_o]; field_simp; ring
    exact ⟨by dsimp [w_o]; positivity, by dsimp [k_o]; positivity, by linarith [inv_pos.mpr hWo],
      by rw [leadTime_def, hd, inv_inv], by dsimp [w_o]; field_simp⟩
  have hcs : w_s * k_s = w_s / μ_s * (W_s⁻¹ + lam_s) := by dsimp [k_s]; ring
  have hco : lam_o * w_o = (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := by
    dsimp [w_o, k_o]; field_simp
  by_cases hW : W_s ≤ W_o
  · obtain ⟨hsp, hls_eq, hlo_eq, hrev⟩ := split_realize_of_le (V := V) hΛ hls hWs hlo hW hsum
    have hf := isFeasibleHQuad_iff.mpr ⟨hsp, hls_eq, hlo_eq, Or.inl hS, Or.inl hO⟩
    refine ⟨_, _, k_s, w_o, k_o, _, _, rfl, rfl, rfl, by simp [hW], hf, ?_,
      fun hkK ↦ hf.to_isFeasibleH_of_le hK hkK⟩
    rw [profitH_def, profitHReduced_def, min_eq_right hW, hcs, hco]; linarith
  · have hWlt := not_le.mp hW
    obtain ⟨hsp, hlo_eq, hls_eq, hrev⟩ :=
      split_realize_of_le (V := V) hΛ hlo hWo hls hWlt.le (by linarith)
    have hf := isFeasibleHQuad_iff.mpr ⟨hsp.swap, hls_eq, hlo_eq, Or.inl hS, Or.inl hO⟩
    refine ⟨_, _, k_s, w_o, k_o, _, _, rfl, rfl, rfl, by simp [hW, add_comm], hf, ?_,
      fun hkK ↦ hf.to_isFeasibleH_of_le hK hkK⟩
    rw [profitH_def, profitHReduced_def, min_eq_left hWlt.le, hcs, hco]
    linarith [show V * (lam_s + lam_o) - (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * W_o +
        lam_o ^ 2 * W_o) / Λ = V * (lam_o + lam_s) - (lam_o ^ 2 * W_o + 2 * lam_o * lam_s * W_o +
        lam_s ^ 2 * W_s) / Λ from by ring]

/-- Boundedness and nonemptiness of the four-variable reduced hybrid objective set. -/
theorem piH4_bdd_ne {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 ≤ w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    BddAbove {π | ∃ ls ws lo wo, IsHybridReduced4 Λ ls ws lo wo ∧
      π = profitHReduced V Λ K w_s μ_s μ_o ls ws lo wo} ∧
    {π | ∃ ls ws lo wo, IsHybridReduced4 Λ ls ws lo wo ∧
      π = profitHReduced V Λ K w_s μ_s μ_o ls ws lo wo}.Nonempty := by
  refine ⟨(feasibleProfitsHQuad_bddAbove (K := K) (μ_s := μ_s) (μ_o := μ_o) hV hΛ.le hw).mono ?_,
    ⟨_, Λ / 3, 1, Λ / 3, 1, ⟨by linarith, one_pos, by linarith, one_pos, by linarith⟩, rfl⟩⟩
  rintro π ⟨lam_s, W_s, lam_o, W_o, hred, rfl⟩
  obtain ⟨p_s, p_o, k_s, w_o, k_o, A_s, A_o, _, _, _, _, hf, hp, _⟩ :=
    exists_isFeasibleHQuad_of_reduced4 (V := V) (w_s := w_s) hΛ hK hμs hμo hred
  exact ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o, hf, hp.symm⟩

/-- Bounds two-channel quadratic-cost hybrid profit by `profitHReduced` and solves `k_o`. -/
theorem both_active_quad_le_reduced {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o
    lam_s lam_o W_s W_o : ℝ} (hK : 0 < K) (hμo : 0 < μ_o) (hks : k_s = (W_s⁻¹ + lam_s) / μ_s)
    (hWo_eq : W_o = leadTime k_o μ_o lam_o) (hsq : k_o ^ 2 = lam_o * K * w_o)
    (hrev : p_s * lam_s + p_o * lam_o ≤ V * (lam_s + lam_o) -
      (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ) :
    k_o = (W_o⁻¹ + lam_o) / μ_o ∧ profitH w_s p_s p_o k_s w_o lam_s lam_o ≤
      profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o := by
  have hinv : W_o⁻¹ = k_o * μ_o - lam_o := by rw [hWo_eq, leadTime_def, inv_inv]
  have hko_eq : k_o = (W_o⁻¹ + lam_o) / μ_o := by rw [eq_div_iff hμo.ne']; linarith
  have hcs : w_s * k_s = w_s / μ_s * (W_s⁻¹ + lam_s) := by rw [hks]; ring
  have hco : lam_o * w_o = (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := by
    rw [show lam_o * w_o = k_o ^ 2 / K from by rw [eq_div_iff hK.ne']; linarith, hko_eq]; field_simp
  exact ⟨hko_eq, by rw [profitH_def, profitHReduced_def, hcs, hco]; linarith⟩

/-- Reduction of optimal quadratic-cost hybrid profit to the maximum of single-channel profits
and the four-variable hybrid subproblem `piH4`. -/
theorem optProfitHQuad_eq_max_piH4 {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) : optProfitHQuad V Λ K w_s μ_s μ_o =
      max (optProfitS V Λ w_s μ_s) (max (optProfitOQuad V Λ K μ_o) (piH4 V Λ K w_s μ_s μ_o)) := by
  obtain ⟨hbdd4, hne4⟩ := piH4_bdd_ne (V := V) (K := K) (w_s := w_s) (μ_s := μ_s) (μ_o := μ_o)
    hV hΛ hK hw.le hμs hμo
  refine le_antisymm ?_ (max_le (optProfitS_le_optProfitHQuad hV hΛ.le hw.le)
      (max_le (optProfitOQuad_le_optProfitHQuad hV hΛ.le hw.le) ?_))
  · rw [optProfitHQuad_def]
    refine csSup_le (feasibleProfitsHQuad_nonempty V Λ K w_s μ_s μ_o) fun π hmem ↦ ?_
    obtain ⟨_, _, _, w_o, k_o, lam_s, lam_o, W_s, W_o, _, _, hfeas, rfl⟩ :=
      mem_feasibleProfitsHQuad_iff.mp hmem
    obtain ⟨hsplit, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hfeas
    rcases hybrid_channel_cases (P := fun w_o k_o lam_o ↦ k_o ^ 2 = lam_o * K * w_o)
        hΛ hw hμs hsplit hls hlo hS hO with
        hle0 | hleS | ⟨p_o', hOq, hleO⟩ | ⟨hls_p, hWs, hlo_p, hWo, hsum, hks, hOact, hrev⟩
    · exact (hle0.trans (optProfitS_nonneg hV hΛ.le hw.le)).trans (le_max_left _ _)
    · exact hleS.trans (le_max_left _ _)
    · have hleO' : profitO p_o' w_o lam_o ≤ optProfitOQuad V Λ K μ_o := by
        rw [optProfitOQuad_def]
        exact le_csSup (feasibleProfitsOQuad_bddAbove hV hΛ.le)
          ⟨p_o', w_o, k_o, lam_o, W_o, isFeasibleOQuad_iff.mpr (Or.inl hOq), rfl⟩
      exact (hleO.trans hleO').trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨_, _, _, hWo_eq, hsq⟩ := hOact
      have hle4 : profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o ≤
          piH4 V Λ K w_s μ_s μ_o := by
        rw [piH4_def]
        exact le_csSup hbdd4 ⟨lam_s, W_s, lam_o, W_o, ⟨hls_p, hWs, hlo_p, hWo, hsum⟩, rfl⟩
      have hle_red := (both_active_quad_le_reduced (w_s := w_s) hK hμo hks hWo_eq hsq hrev).2
      exact (hle_red.trans hle4).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [piH4_def, optProfitHQuad_def]
    refine csSup_le hne4 fun π ⟨lam_s, W_s, lam_o, W_o, hred, hπ⟩ ↦ ?_
    obtain ⟨p_s, p_o, k_s, w_o, k_o, A_s, A_o, _, _, _, _, hf, hp, _⟩ :=
      exists_isFeasibleHQuad_of_reduced4 (V := V) (w_s := w_s) hΛ hK hμs hμo hred
    exact hπ ▸ le_csSup (feasibleProfitsHQuad_bddAbove hV hΛ.le hw.le)
      ⟨p_s, p_o, k_s, w_o, k_o, lam_s, lam_o, W_s, W_o, A_s, A_o, hf, hp.symm⟩

/-! ### Section 3: Elimination of `lam_s` and Full Market Coverage on Active Branches -/

/-- Full-coverage region where on-demand service has at least as long a lead time as employees. -/
def InRegionD3 (V Λ w_s μ_s W_s lam_o W_o : ℝ) : Prop :=
  0 < lam_o ∧ lam_o < Λ ∧ 0 < W_s ∧ W_s ≤ W_o ∧ W_s ≤ (V * μ_s - w_s) / (2 * μ_s)
/-- Unfolding characterization of `InRegionD3`. -/
@[simp] theorem inRegionD3_iff {V Λ w_s μ_s W_s lam_o W_o : ℝ} :
    InRegionD3 V Λ w_s μ_s W_s lam_o W_o ↔
      0 < lam_o ∧ lam_o < Λ ∧ 0 < W_s ∧ W_s ≤ W_o ∧ W_s ≤ (V * μ_s - w_s) / (2 * μ_s) := .rfl

/-- Full-coverage region where employee service has at least as long a lead time as contractors. -/
def InRegionD6 (V Λ w_s μ_s W_s lam_o W_o : ℝ) : Prop :=
  0 < lam_o ∧ lam_o < Λ ∧ 0 < W_o ∧ W_o ≤ W_s ∧ 0 ≤ V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o ∧
    W_s ≤ (V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o) / (2 * (Λ - lam_o))
/-- Unfolding characterization of `InRegionD6`. -/
@[simp] theorem inRegionD6_iff {V Λ w_s μ_s W_s lam_o W_o : ℝ} :
    InRegionD6 V Λ w_s μ_s W_s lam_o W_o ↔ 0 < lam_o ∧ lam_o < Λ ∧ 0 < W_o ∧ W_o ≤ W_s ∧
      0 ≤ V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o ∧
      W_s ≤ (V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o) / (2 * (Λ - lam_o)) := .rfl

/-- Supremum of the three-variable full-coverage hybrid objective over `InRegionD3 ∪ InRegionD6`. -/
def piH3 (V Λ K w_s μ_s μ_o : ℝ) : ℝ := sSup {π | ∃ ws lo wo,
  (InRegionD3 V Λ w_s μ_s ws lo wo ∨ InRegionD6 V Λ w_s μ_s ws lo wo) ∧
  π = profitHReduced V Λ K w_s μ_s μ_o (Λ - lo) ws lo wo}
/-- Unfolding lemma for `piH3`. -/
theorem piH3_def (V Λ K w_s μ_s μ_o : ℝ) : piH3 V Λ K w_s μ_s μ_o = sSup {π | ∃ ws lo wo,
    (InRegionD3 V Λ w_s μ_s ws lo wo ∨ InRegionD6 V Λ w_s μ_s ws lo wo) ∧
    π = profitHReduced V Λ K w_s μ_s μ_o (Λ - lo) ws lo wo} := by rfl

private lemma max3_eq_of_le {a b c d : ℝ} (h1 : c ≤ max b d) (h2 : d ≤ c) :
    max a (max b c) = max a (max b d) := le_antisymm
  (max_le (le_max_left _ _)
    (max_le ((le_max_left _ _).trans (le_max_right _ _)) (h1.trans (le_max_right _ _))))
  (max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _))
    (h2.trans ((le_max_right _ _).trans (le_max_right _ _)))))

/-- Embeds any point of `InRegionD3 ∪ InRegionD6` into `IsHybridReduced4` with full coverage. -/
theorem d36_to_reduced4 {V Λ w_s μ_s W_s lam_o W_o : ℝ}
    (h : InRegionD3 V Λ w_s μ_s W_s lam_o W_o ∨ InRegionD6 V Λ w_s μ_s W_s lam_o W_o) :
    IsHybridReduced4 Λ (Λ - lam_o) W_s lam_o W_o :=
  h.elim (fun ⟨h0, hΛ, hWs, hW, _⟩ ↦ ⟨sub_pos.mpr hΛ, hWs, h0, hWs.trans_le hW, by linarith⟩)
    fun ⟨h0, hΛ, hWo, hW, _, _⟩ ↦ ⟨sub_pos.mpr hΛ, hWo.trans_le hW, h0, hWo, by linarith⟩

/-- Strict positivity consequences when `barCs Λ w_s μ_s < V`. -/
theorem v_sub_ws_div_gt {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s)
    (hV : barCs Λ w_s μ_s < V) :
    0 < V ∧ 0 < (V * μ_s - w_s) / (2 * μ_s) ∧ 4 * w_s / μ_s < Λ * (V - w_s / μ_s) ^ 2 := by
  have hsub : 2 * Real.sqrt (w_s / (Λ * μ_s)) < V - w_s / μ_s := by rw [barCs_def] at hV; linarith
  have hsq := pow_lt_pow_left₀ hsub (by positivity) (by norm_num : 2 ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; have hmul := mul_lt_mul_of_pos_left hsq hΛ
  exact ⟨(barCs_pos hΛ hw hμs).trans hV, by rw [show (V * μ_s - w_s) / (2 * μ_s) =
    (V - w_s / μ_s) / 2 from by field_simp]; linarith [Real.sqrt_nonneg (w_s / (Λ * μ_s))],
    by linarith [show Λ * (2 ^ 2 * (w_s / (Λ * μ_s))) = 4 * w_s / μ_s from by field_simp; ring]⟩

/-- Boundedness and nonemptiness of the three-variable reduced hybrid objective set. -/
theorem piH3_bdd_ne {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    BddAbove {π | ∃ ws lo wo,
      (InRegionD3 V Λ w_s μ_s ws lo wo ∨ InRegionD6 V Λ w_s μ_s ws lo wo) ∧
      π = profitHReduced V Λ K w_s μ_s μ_o (Λ - lo) ws lo wo} ∧
    {π | ∃ ws lo wo, (InRegionD3 V Λ w_s μ_s ws lo wo ∨ InRegionD6 V Λ w_s μ_s ws lo wo) ∧
      π = profitHReduced V Λ K w_s μ_s μ_o (Λ - lo) ws lo wo}.Nonempty :=
  ⟨(piH4_bdd_ne ((barCs_pos hΛ hw hμs).trans hV).le hΛ hK hw.le hμs hμo).1.mono fun _ h ↦ by
      rcases h with ⟨ws, lo, wo, hD, hπ⟩; exact ⟨Λ - lo, ws, lo, wo, d36_to_reduced4 hD, hπ⟩,
    ⟨_, (V * μ_s - w_s) / (2 * μ_s), Λ / 2, (V * μ_s - w_s) / (2 * μ_s),
      Or.inl ⟨by linarith, by linarith, (v_sub_ws_div_gt hΛ hw hμs hV).2.1, le_rfl, le_rfl⟩, rfl⟩⟩

/-- Bounds the contractor-only subobjective `pi_2(lam_o, W_o)` by `optProfitOQuad`. -/
theorem pi2_le_optProfitOQuad {V Λ K μ_o lam_o W_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμo : 0 < μ_o) (hlo0 : 0 < lam_o) (hloΛ : lam_o ≤ Λ) (hWo : 0 < W_o) :
    lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 ≤
      optProfitOQuad V Λ K μ_o := by
  let k_o := (W_o⁻¹ + lam_o) / μ_o; let w_o := k_o ^ 2 / (lam_o * K)
  have hd : k_o * μ_o - lam_o = W_o⁻¹ := by dsimp [k_o]; field_simp; ring
  have hk_pos : 0 < k_o := by dsimp [k_o]; positivity
  have hw_nn : 0 ≤ w_o := by dsimp [w_o]; positivity
  have hf : IsFeasibleOQuad V Λ K μ_o (V - lam_o / Λ * W_o) w_o k_o lam_o W_o :=
    isFeasibleOQuad_iff.mpr (Or.inl ⟨hw_nn, hk_pos, by linarith [inv_pos.mpr hWo],
      by rw [leadTime_def, hd, inv_inv], single_channel_arrival hΛ hWo hlo0 hloΛ,
      by dsimp [w_o]; field_simp⟩)
  rw [show lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 =
    profitO (V - lam_o / Λ * W_o) w_o lam_o from by rw [profitO_def]; dsimp [w_o, k_o]; field_simp,
    optProfitOQuad_def]
  exact le_csSup (feasibleProfitsOQuad_bddAbove hV hΛ.le) ⟨_, w_o, k_o, lam_o, W_o, hf, rfl⟩

private lemma convex_d2_strict_bound {V Λ w_s μ_s W_s lam_o a : ℝ} (lam_s : ℝ) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hV : barCs Λ w_s μ_s < V)
    (ha_def : a = (V * μ_s - w_s) / (2 * μ_s)) (haW : a < W_s) (hWb : W_s < Λ * a / lam_o) :
    (V - w_s / μ_s) * lam_s - (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * W_s) / Λ -
      w_s / (μ_s * W_s) < max 0 ((V - w_s / μ_s) * (Λ - lam_o) -
        ((Λ - lam_o) ^ 2 * a + 2 * (Λ - lam_o) * lam_o * a) / Λ - w_s / (μ_s * a)) := by
  obtain ⟨_, ha_pos0, hC⟩ := v_sub_ws_div_gt hΛ hw hμs hV
  have ha_pos : 0 < a := ha_def ▸ ha_pos0
  have hva : V - w_s / μ_s = 2 * a := by rw [ha_def]; field_simp
  let b₀ := Λ * a / lam_o; have hWs := ha_pos.trans haW; have hab := haW.trans hWb
  have hb := ha_pos.trans hab; let C := Λ * a ^ 2 - w_s / μ_s
  have hCpos : 0 < C := by
    dsimp [C]; rw [hva] at hC; nlinarith [show 4 * w_s / μ_s = 4 * (w_s / μ_s) by ring]
  let h : ℝ → ℝ := fun W ↦ C / W - 2 * a * lam_o + lam_o ^ 2 / Λ * W
  have hquad : (V - w_s / μ_s) * lam_s - (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * W_s) / Λ -
      w_s / (μ_s * W_s) ≤ h W_s := by
    have : h W_s - ((V - w_s / μ_s) * lam_s - (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * W_s) / Λ -
        w_s / (μ_s * W_s)) = W_s / Λ * (lam_s - (Λ * a / W_s - lam_o)) ^ 2 := by
      dsimp [h, C]; rw [hva]; field_simp; ring
    linarith [show 0 ≤ W_s / Λ * (lam_s - (Λ * a / W_s - lam_o)) ^ 2 by positivity]
  have hconv : ((b₀ - W_s) / (b₀ - a)) * h a + ((W_s - a) / (b₀ - a)) * h b₀ - h W_s =
      C * (W_s - a) * (b₀ - W_s) / (a * b₀ * W_s) := by
    have hba_ne : b₀ - a ≠ 0 := (sub_pos.mpr hab).ne'
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_ne : b₀ ≠ 0 := hb.ne'
    have hW_ne : W_s ≠ 0 := hWs.ne'
    dsimp only [h]; field_simp; ring
  have hpos_c : 0 < C * (W_s - a) * (b₀ - W_s) / (a * b₀ * W_s) := by
    have := sub_pos.mpr haW; have := sub_pos.mpr hWb; positivity
  have hhb : h b₀ < 0 := by
    have hlo_ne : lam_o ≠ 0 := fun h0 ↦ by simp [h0] at hb
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hb_eq : h b₀ = -(w_s / (μ_s * b₀)) := by dsimp [h, C, b₀]; field_simp; ring
    rw [hb_eq]
    linarith [show 0 < w_s / (μ_s * b₀) by positivity]
  have hha : h a = (V - w_s / μ_s) * (Λ - lam_o) -
      ((Λ - lam_o) ^ 2 * a + 2 * (Λ - lam_o) * lam_o * a) / Λ - w_s / (μ_s * a) := by
    have ha_ne : a ≠ 0 := ha_pos.ne'
    dsimp only [h, C]; rw [hva]; field_simp; ring
  have hα := div_pos (sub_pos.mpr hWb) (sub_pos.mpr hab)
  have hβ := div_pos (sub_pos.mpr haW) (sub_pos.mpr hab)
  have hsum1 : (b₀ - W_s) / (b₀ - a) + (W_s - a) / (b₀ - a) = 1 := by
    rw [← add_div, show b₀ - W_s + (W_s - a) = b₀ - a from by ring, div_self (sub_pos.mpr hab).ne']
  rw [← hha]; exact hquad.trans_lt ((show h W_s < ((b₀ - W_s) / (b₀ - a)) * max 0 (h a) by
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (h a)) hα.le,
      mul_neg_of_pos_of_neg hβ hhb]).trans_le
    (mul_le_of_le_one_left (le_max_left 0 _) (by linarith)))

/-- Either a reduced point beating `optProfitOQuad` already lies in `InRegionD3 ∪ InRegionD6`
with `lam_s = Λ - lam_o`, or moving to full coverage strictly increases profit. -/
theorem reduced4_le_or_strict_improve_D36 {V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o : ℝ}
    (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hV : barCs Λ w_s μ_s < V) (hred : IsHybridReduced4 Λ lam_s W_s lam_o W_o)
    (hgtO : optProfitOQuad V Λ K μ_o < profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o) :
    (lam_s = Λ - lam_o ∧
      (InRegionD3 V Λ w_s μ_s W_s lam_o W_o ∨ InRegionD6 V Λ w_s μ_s W_s lam_o W_o)) ∨
    ∃ W_s', (InRegionD3 V Λ w_s μ_s W_s' lam_o W_o ∨ InRegionD6 V Λ w_s μ_s W_s' lam_o W_o) ∧
      profitHReduced V Λ K w_s μ_s μ_o lam_s W_s lam_o W_o <
        profitHReduced V Λ K w_s μ_s μ_o (Λ - lam_o) W_s' lam_o W_o := by
  obtain ⟨hls, hWs, hlo, hWo, hsum⟩ := isHybridReduced4_iff.mp hred
  obtain ⟨hVpos, ha_pos, _⟩ := v_sub_ws_div_gt hΛ hw hμs hV; have hloΛ : lam_o < Λ := by linarith
  let π₂ := lam_o * (V - lam_o * W_o / Λ) - (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2
  have hpi2 := pi2_le_optProfitOQuad hVpos.le hΛ hK hμo hlo hloΛ.le hWo
  let g : ℝ → ℝ → ℝ := fun ls ws ↦
    (V - w_s / μ_s) * ls - (ls ^ 2 * ws + 2 * ls * lam_o * min W_o ws) / Λ - w_s / (μ_s * ws)
  have hdec : ∀ ls ws, profitHReduced V Λ K w_s μ_s μ_o ls ws lam_o W_o = π₂ + g ls ws :=
    fun ls ws ↦ by rw [profitHReduced_def]; dsimp [π₂, g]; field_simp; ring
  have hg_pos : 0 < g lam_s W_s := by rw [hdec] at hgtO; linarith
  let a := (V * μ_s - w_s) / (2 * μ_s); have hva : V - w_s / μ_s = 2 * a := by dsimp [a]; field_simp
  by_cases hW : W_s ≤ W_o
  · rcases le_or_gt W_s a with hWsa | haWs
    · have hD3 : InRegionD3 V Λ w_s μ_s W_s lam_o W_o := ⟨hlo, hloΛ, hWs, hW, hWsa⟩
      rcases eq_or_lt_of_le (show lam_s ≤ Λ - lam_o by linarith) with hls_eq | hls_lt
      · exact Or.inl ⟨hls_eq, Or.inl hD3⟩
      · refine Or.inr ⟨W_s, Or.inl hD3, ?_⟩; rw [hdec, hdec]
        have hd : g (Λ - lam_o) W_s - g lam_s W_s =
            (Λ - lam_o - lam_s) * (2 * a - (Λ + lam_o + lam_s) * W_s / Λ) := by
          dsimp [g]; rw [min_eq_right hW, hva]; field_simp; ring
        have hlt_num : (Λ + lam_o + lam_s) * W_s < 2 * a * Λ := by nlinarith
        linarith [mul_pos (show 0 < Λ - lam_o - lam_s by linarith)
          (sub_pos.mpr ((div_lt_iff₀ hΛ).mpr hlt_num))]
    · rcases le_or_gt (Λ * a / lam_o) W_s with hbWs | hWsb
      · exfalso; have h1 : 2 * a ≤ 2 * lam_o * W_s / Λ :=
          (le_div_iff₀ hΛ).mpr (by linarith [(div_le_iff₀ hlo).mp hbWs])
        have hgeq : g lam_s W_s = (2 * a - 2 * lam_o * W_s / Λ) * lam_s -
            lam_s ^ 2 * W_s / Λ - w_s / (μ_s * W_s) := by
          dsimp [g]; rw [min_eq_right hW, hva]; ring
        have hnp : (2 * a - 2 * lam_o * W_s / Λ) * lam_s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hls.le
        linarith [hnp, show 0 < lam_s ^ 2 * W_s / Λ by positivity,
          show 0 < w_s / (μ_s * W_s) by positivity]
      · have haWo : a ≤ W_o := haWs.le.trans hW
        have h1 : g lam_s W_s < max 0 (g (Λ - lam_o) a) := by
          dsimp [g]; rw [min_eq_right hW, min_eq_right haWo]
          exact convex_d2_strict_bound lam_s hΛ hw hμs hV rfl haWs hWsb
        rw [max_eq_right (le_of_not_gt fun c ↦ by linarith [h1.trans_eq (max_eq_left c.le)])] at h1
        exact Or.inr ⟨a, Or.inl ⟨hlo, hloΛ, ha_pos, haWo, le_rfl⟩, by rw [hdec, hdec]; linarith⟩
  · have hWlt := not_le.mp hW; let B := V * Λ - Λ * w_s / μ_s - 2 * lam_o * W_o
    have hg_sl : ∀ ls ws, W_o ≤ ws →
        g ls ws = B / Λ * ls - ls ^ 2 * ws / Λ - w_s / (μ_s * ws) := by
      intro ls ws hle; dsimp [g, B]; rw [min_eq_left hle]; field_simp; ring
    have hBpos : 0 < B := lt_of_not_ge fun hle ↦ by
      have h1 : B / Λ * lam_s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hle hΛ.le) hls.le
      linarith [hg_sl lam_s W_s hWlt.le,
        show 0 < lam_s ^ 2 * W_s / Λ by positivity, show 0 < w_s / (μ_s * W_s) by positivity]
    let w₁ := B / (2 * (Λ - lam_o)); have hw₁ : 0 < w₁ := div_pos hBpos (by linarith)
    rcases le_or_gt W_s w₁ with hWsw₁ | hw₁Ws
    · have hD6 : InRegionD6 V Λ w_s μ_s W_s lam_o W_o := ⟨hlo, hloΛ, hWo, hWlt.le, hBpos.le, hWsw₁⟩
      rcases eq_or_lt_of_le (show lam_s ≤ Λ - lam_o by linarith) with hls_eq | hls_lt
      · exact Or.inl ⟨hls_eq, Or.inr hD6⟩
      · refine Or.inr ⟨W_s, Or.inr hD6, ?_⟩
        rw [hdec, hdec, hg_sl (Λ - lam_o) W_s hWlt.le, hg_sl lam_s W_s hWlt.le]
        have := (le_div_iff₀ (show 0 < 2 * (Λ - lam_o) by linarith)).mp hWsw₁
        linarith [mul_pos (div_pos (show 0 < Λ - lam_o - lam_s by linarith) hΛ)
          (show 0 < B - (Λ - lam_o + lam_s) * W_s by nlinarith),
          show (B / Λ * (Λ - lam_o) - (Λ - lam_o) ^ 2 * W_s / Λ - w_s / (μ_s * W_s)) -
            (B / Λ * lam_s - lam_s ^ 2 * W_s / Λ - w_s / (μ_s * W_s)) =
            (Λ - lam_o - lam_s) / Λ * (B - (Λ - lam_o + lam_s) * W_s) by ring]
    · let N := B ^ 2 - 4 * Λ * w_s / μ_s
      have hsq : ∀ ls ws, 0 < ws → W_o ≤ ws →
          g ls ws = N / (4 * Λ * ws) - ws / Λ * (ls - B / (2 * ws)) ^ 2 := fun ls ws hws hle ↦ by
        rw [hg_sl ls ws hle]; dsimp [N]; field_simp; ring
      have hle_N : g lam_s W_s ≤ N / (4 * Λ * W_s) := by
        have hsq_nn : 0 ≤ W_s / Λ * (lam_s - B / (2 * W_s)) ^ 2 := by positivity
        rw [hsq lam_s W_s hWs hWlt.le]; linarith
      have hNpos : 0 < N := (div_pos_iff_of_pos_right (by positivity)).mp (hg_pos.trans_le hle_N)
      rcases le_or_gt W_o w₁ with hWow₁ | hw₁Wo
      · have hlt := div_lt_div_of_pos_left hNpos (by positivity : 0 < 4 * Λ * w₁)
          (mul_lt_mul_of_pos_left hw₁Ws (by positivity))
        have hgw₁ : g (Λ - lam_o) w₁ = N / (4 * Λ * w₁) := by
          rw [hsq (Λ - lam_o) w₁ hw₁ hWow₁, show Λ - lam_o - B / (2 * w₁) = 0 from by
            dsimp [w₁]; have : Λ - lam_o ≠ 0 := by linarith
            field_simp; ring]; ring
        have hD6' : InRegionD6 V Λ w_s μ_s w₁ lam_o W_o := ⟨hlo, hloΛ, hWo, hWow₁, hBpos.le, le_rfl⟩
        exact Or.inr ⟨w₁, Or.inr hD6', by rw [hdec, hdec]; linarith⟩
      · have hlt := div_lt_div_of_pos_left hNpos (by positivity : 0 < 4 * Λ * W_o)
          (mul_lt_mul_of_pos_left hWlt (by positivity))
        have hBeq : B = 2 * Λ * a - 2 * lam_o * W_o := by
          dsimp [B]; rw [show V * Λ - Λ * w_s / μ_s = Λ * (V - w_s / μ_s) from by ring, hva]; ring
        have haWo : a < W_o := by
          have := (div_lt_iff₀ (show 0 < 2 * (Λ - lam_o) by linarith)).mp hw₁Wo; nlinarith
        have hWob : W_o < Λ * a / lam_o := by rw [lt_div_iff₀ hlo]; linarith
        have hgw₀ : g (B / (2 * W_o)) W_o = N / (4 * Λ * W_o) := by rw [hsq _ W_o hWo le_rfl]; ring
        have h1 : g (B / (2 * W_o)) W_o < max 0 (g (Λ - lam_o) a) := by
          dsimp [g]; rw [min_self, min_eq_right haWo.le]
          exact convex_d2_strict_bound (B / (2 * W_o)) hΛ hw hμs hV rfl haWo hWob
        rw [max_eq_right (le_of_not_gt fun c ↦ by linarith [h1.trans_eq (max_eq_left c.le)])] at h1
        exact Or.inr ⟨a, Or.inl ⟨hlo, hloΛ, ha_pos, haWo.le, le_rfl⟩, by rw [hdec, hdec]; linarith⟩

/-- Elimination of `lam_s` above `barCs`: optimal quadratic-cost hybrid profit reduces to the
three-variable full-coverage problem `piH3` over `InRegionD3 ∪ InRegionD6`. -/
theorem optProfitHQuad_eq_max_piH3 {V Λ K w_s μ_s μ_o : ℝ} (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hV : barCs Λ w_s μ_s < V) :
    optProfitHQuad V Λ K w_s μ_s μ_o =
      max (optProfitS V Λ w_s μ_s) (max (optProfitOQuad V Λ K μ_o) (piH3 V Λ K w_s μ_s μ_o)) := by
  have hVpos := (barCs_pos hΛ hw hμs).trans hV
  obtain ⟨hbdd3, hne3⟩ := piH3_bdd_ne (K := K) (μ_o := μ_o) hΛ hK hw hμs hμo hV
  obtain ⟨hbdd4, hne4⟩ := piH4_bdd_ne hVpos.le hΛ hK hw.le hμs hμo
  rw [optProfitHQuad_eq_max_piH4 hVpos.le hΛ hK hw hμs hμo]; refine max3_eq_of_le ?_ ?_
  · rw [piH4_def]; refine csSup_le hne4 fun π ⟨ls, W_s, lo, W_o, hred, hπ⟩ ↦ ?_; subst hπ
    rcases le_or_gt (profitHReduced V Λ K w_s μ_s μ_o ls W_s lo W_o)
        (optProfitOQuad V Λ K μ_o) with hleO | hgtO
    · exact hleO.trans (le_max_left _ _)
    · refine (?_ : _ ≤ piH3 V Λ K w_s μ_s μ_o).trans (le_max_right _ _); rw [piH3_def]
      rcases reduced4_le_or_strict_improve_D36 hΛ hK hw hμs hμo hV hred hgtO with
          ⟨rfl, hD⟩ | ⟨W_s', hD', hlt⟩
      · exact le_csSup hbdd3 ⟨W_s, lo, W_o, hD, rfl⟩
      · exact hlt.le.trans (le_csSup hbdd3 ⟨W_s', lo, W_o, hD', rfl⟩)
  · rw [piH3_def, piH4_def]; exact csSup_le_csSup hbdd4 hne3 fun _ ⟨W_s, lo, W_o, hD, hπ⟩ ↦
      ⟨Λ - lo, W_s, lo, W_o, d36_to_reduced4 hD, hπ⟩

end Papers.arxiv_2411_06793
