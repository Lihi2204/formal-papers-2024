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

/-!
# Optimal Hybrid Service Deployment and Value of Service Proliferation

Formalizes Theorem `opt-two` (optimal deployment regimes, continuity and strict wage monotonicity
of hybrid profit, switching curve `w_{s,OH}(K)`, large-pool collapse `K_{OH}`, and
`\check W_o < \hat W_o`) and Theorem `thm-pi-K-ws` (monotonicity, tight upper bounds, and
asymptotic tightness for the profit value of service proliferation `\Delta_o` and `\Delta_s`) of
Lu, Weng, and Xiao (*Service Deployment in the On-Demand Economy: Employees, Contractors, or
Both?*, `arXiv:2411.06793`) under standard Lean axioms.

## Main declarations

- `optProfitS_lt_optProfitH`, `optProfitS_lt_optProfitHQuad`, `optProfitHQuad_strictMono_K`:
  strict dominance of the hybrid system over System S (`K_{SH} = 0`) and strict monotonicity of
  `optProfitHQuad` in the contractor pool `K`.
- `optProfitHQuad_lip_w_s`, `optProfitH_lip_w_s`, `optProfitHQuad_continuousOn_w_s`,
  `optProfitHQuad_strictAnti_w_s_of_gt`: wage Lipschitz continuity and strict wage monotonicity
  when `optProfitOQuad < optProfitHQuad`.
- `thresholdWsOH`, `InRegimeO`, `InRegimeH`, `opt_two_partition`, `thresholdKOH`,
  `optProfitHQuad_eq_optProfitOQuad_of_le_KOH`, `optProfitH_eq_optProfitO_of_le_KOH`,
  `checkWo_lt_hatWo`: switching curve, regime partition, and large-pool collapse to System O.
- `deltaO`, `deltaS`, `deltaOExact`, `deltaSExact` and their monotonicity, tight bounds,
  and limits.

## Source correspondence

- Section 4.1 (`opt-two`, `main.tex:676-697`, `1492-1521`), Section 4.3 (`thm-pi-K-ws`,
  `main.tex:771-795`), and Online Appendix proof of `thm-pi-K-ws` (`main.tex:1941-1980`) of
  `arXiv:2411.06793`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_06793

open Filter Set
open scoped Topology

/-! ### Private Auxiliary Lemmas -/

private lemma sq_wait_bound_S' {Λ w_s μ_s W : ℝ} (lam : ℝ) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμ : 0 < μ_s) (hW : 0 < W) :
    2 * lam * Real.sqrt (w_s / (Λ * μ_s)) ≤ lam ^ 2 * W / Λ + w_s / (μ_s * W) := by
  have hm : Real.sqrt (W / Λ) * Real.sqrt (w_s / (μ_s * W)) = Real.sqrt (w_s / (Λ * μ_s)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have hsq := sq_nonneg (lam * Real.sqrt (W / Λ) - Real.sqrt (w_s / (μ_s * W)))
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show 2 * (lam * Real.sqrt (W / Λ)) * Real.sqrt (w_s / (μ_s * W)) =
      2 * lam * (Real.sqrt (W / Λ) * Real.sqrt (w_s / (μ_s * W))) by ring, hm] at hsq
  rw [mul_div_assoc]; linarith

private lemma split_rev_le' {V Λ p_s W_s p_o W_o lam_s lam_o : ℝ} {A_s A_o : Set ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hWs : 0 ≤ W_s) (hWo : 0 ≤ W_o)
    (hsplit : IsCustomerSplit V p_s W_s p_o W_o A_s A_o)
    (hs : lam_s = Λ * unifProb A_s) (ho : lam_o = Λ * unifProb A_o) :
    p_s * lam_s + p_o * lam_o ≤ V * Λ := by
  have hchan {p W lam : ℝ} {A : Set ℝ} (hW : 0 ≤ W) (hlam : lam = Λ * unifProb A)
      (hA : ∀ θ ∈ A, 0 ≤ customerUtility V p W θ) : p * lam ≤ V * lam := by
    rcases eq_or_lt_of_le (hlam ▸ mul_nonneg hΛ (unifProb_nonneg _)) with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · obtain ⟨θ, hθA, hθI⟩ := exists_mem_Ioc_of_unifProb_pos (by_contra fun hc ↦ by
        rw [le_antisymm (not_lt.mp hc) (unifProb_nonneg _), mul_zero] at hlam; linarith)
      have hu := hA θ hθA; rw [customerUtility_def] at hu
      exact mul_le_mul_of_nonneg_right (by nlinarith [hθI.1]) hpos.le
  calc p_s * lam_s + p_o * lam_o
      ≤ V * lam_s + V * lam_o := add_le_add (hchan hWs hs fun θ h ↦ (hsplit.2.2.2.1 θ h).1)
        (hchan hWo ho fun θ h ↦ (hsplit.2.2.2.2.1 θ h).1)
    _ ≤ V * Λ := by rw [hs, ho]; nlinarith [mul_le_of_le_one_right hΛ hsplit.unifProb_add_le_one]

private lemma profitH_le_optProfitS_add {V Λ w_s μ_s p_s p_o k_s w_o lam_s lam_o W_s W_o : ℝ}
    (hV0 : 0 ≤ V) (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s) (hls : 0 < lam_s) (hWs : 0 < W_s)
    (hlo : 0 < lam_o) (hWo : 0 < W_o) (hsum : lam_s + lam_o ≤ Λ)
    (hks : k_s = (W_s⁻¹ + lam_s) / μ_s) (hwo : 0 ≤ w_o)
    (hrev : p_s * lam_s + p_o * lam_o ≤ V * (lam_s + lam_o) -
      (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ optProfitS V Λ w_s μ_s + V * lam_o := by
  have hsq := sq_wait_bound_S' lam_s hΛ hw hμs hWs
  have hwk : w_s * k_s = w_s / (μ_s * W_s) + lam_s * (w_s / μ_s) := by rw [hks]; field_simp
  have hle_bar : profitH w_s p_s p_o k_s w_o lam_s lam_o ≤
      lam_s * (V - barCs Λ w_s μ_s) + V * lam_o := by
    rw [profitH_def]; rw [add_div, add_div] at hrev
    linarith [mul_nonneg hlo.le hwo, show 0 ≤ lam_o ^ 2 * W_o / Λ by positivity,
      show 0 ≤ 2 * lam_s * lam_o * min W_o W_s / Λ from
        div_nonneg (mul_nonneg (by positivity) (le_min hWo.le hWs.le)) hΛ.le,
      show lam_s * (V - barCs Λ w_s μ_s) = V * lam_s - lam_s * (w_s / μ_s) -
        2 * lam_s * Real.sqrt (w_s / (Λ * μ_s)) by rw [barCs_def]; ring]
  by_cases hV : V ≤ barCs Λ w_s μ_s
  · exact hle_bar.trans (by nlinarith [optProfitS_nonneg (μ_s := μ_s) hV0 hΛ.le hw.le,
      mul_nonpos_of_nonneg_of_nonpos hls.le (sub_nonpos.mpr hV)])
  · rw [optProfitS_eq_of_ge hΛ hw hμs (not_le.mp hV).le]
    exact hle_bar.trans (by nlinarith [show lam_s ≤ Λ by linarith, sub_pos.mpr (not_le.mp hV)])

private lemma profitH_le_optProfitOQuad_add {V Λ K w_s μ_s μ_o p_s p_o k_s w_o k_o
    lam_s lam_o W_s W_o : ℝ} (hV : 0 ≤ V) (hΛ : 0 < Λ) (hK : 0 < K) (hw : 0 < w_s)
    (hμo : 0 < μ_o) (hWs : 0 < W_s) (hlo : 0 < lam_o) (hWo : 0 < W_o)
    (hsum : lam_s + lam_o ≤ Λ) (hls0 : 0 ≤ lam_s) (hks : k_s = (W_s⁻¹ + lam_s) / μ_s)
    (hμs : 0 < μ_s) (hWo_eq : W_o = leadTime k_o μ_o lam_o) (hsq : k_o ^ 2 = lam_o * K * w_o)
    (hrev : p_s * lam_s + p_o * lam_o ≤ V * (lam_s + lam_o) -
      (lam_s ^ 2 * W_s + 2 * lam_s * lam_o * min W_o W_s + lam_o ^ 2 * W_o) / Λ) :
    profitH w_s p_s p_o k_s w_o lam_s lam_o ≤ optProfitOQuad V Λ K μ_o + V * lam_s := by
  have hpi2 := pi2_le_optProfitOQuad hV hΛ hK hμo hlo (by linarith) hWo
  have hko : k_o = (W_o⁻¹ + lam_o) / μ_o := by
    have : W_o⁻¹ = k_o * μ_o - lam_o := by rw [hWo_eq, leadTime_def, inv_inv]
    rw [eq_div_iff hμo.ne']; linarith
  have hco : lam_o * w_o = (K * μ_o ^ 2)⁻¹ * (W_o⁻¹ + lam_o) ^ 2 := by
    rw [show lam_o * w_o = k_o ^ 2 / K from by rw [eq_div_iff hK.ne']; linarith, hko]; field_simp
  rw [profitH_def]; rw [add_div, add_div] at hrev
  linarith [mul_nonneg hw.le (by rw [hks]; positivity : 0 ≤ k_s),
    show 0 ≤ 2 * lam_s * lam_o * min W_o W_s / Λ from
      div_nonneg (mul_nonneg (by positivity) (le_min hWo.le hWs.le)) hΛ.le,
    show 0 ≤ lam_s ^ 2 * W_s / Λ by positivity,
    show lam_o * (V - lam_o * W_o / Λ) = V * lam_o - lam_o ^ 2 * W_o / Λ by ring]

/-! ### Section 1: Strict Dominance Over System S and Monotonicity in `K` -/

/-- Exact hybrid profit `optProfitH` strictly dominates System S for all positive parameters. -/
theorem optProfitS_lt_optProfitH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    optProfitS V Λ w_s μ_s < optProfitH V Λ K w_s μ_s μ_o := by
  by_cases hVcs : V ≤ barCs Λ w_s μ_s
  · have hS0 := hVcs.eq_or_lt.elim
      (fun h ↦ by rw [h, optProfitS_eq_of_ge hΛ hw hμs le_rfl, sub_self, mul_zero])
      (optProfitS_eq_of_lt hΛ hw hμs)
    exact hS0 ▸ (optProfitO_pos hV hΛ hK hμo).trans_le (optProfitO_le_optProfitH hV.le hΛ.le hw.le)
  · have hVgt := not_le.mp hVcs; let W_s := Real.sqrt (w_s / (Λ * μ_s))
    have hWs : 0 < W_s := Real.sqrt_pos.mpr (by positivity)
    let m := min (Λ / 2) (min W_s⁻¹ (K * μ_o / 2)); let d := Λ⁻¹ + 4 * (K * μ_o ^ 2)⁻¹
    let t := min (min (1 / 2) (Real.sqrt m)) (w_s / (2 * μ_s * d))
    have hm : 0 < m := lt_min (by positivity) (lt_min (inv_pos.mpr hWs) (by positivity))
    have ht : 0 < t := lt_min (lt_min (by norm_num) (Real.sqrt_pos.mpr hm)) (by positivity)
    have ht1 : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have ht_sq : t ^ 2 ≤ m := (pow_le_pow_left₀ ht.le
      ((min_le_left _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hm.le)
    have ht3_Λ : t ^ 3 < Λ := by
      have := ht_sq.trans (min_le_left _ _)
      nlinarith [mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)]
    have ht2_Ws : t ^ 2 * W_s ≤ 1 := (mul_le_mul_of_nonneg_right
      (ht_sq.trans ((min_le_right _ _).trans (min_le_left _ _))) hWs.le).trans_eq
      (inv_mul_cancel₀ hWs.ne')
    have hko_le : t ^ 2 * (1 + t) / μ_o ≤ K := by
      have := ht_sq.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [div_le_iff₀ hμo]; nlinarith
    have ht_gap : t * (Λ⁻¹ + (K * μ_o ^ 2)⁻¹ * (1 + t) ^ 2) < w_s / μ_s := by
      have h1t : (1 + t) ^ 2 ≤ 4 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left (show Λ⁻¹ + (K * μ_o ^ 2)⁻¹ * (1 + t) ^ 2 ≤ d by
        dsimp [d]; nlinarith [show 0 ≤ (K * μ_o ^ 2)⁻¹ by positivity]) ht.le
      have h4 : t * d ≤ w_s / (2 * μ_s) := (mul_le_mul_of_nonneg_right
        (min_le_right _ _) (by positivity : 0 ≤ d)).trans_eq (by dsimp [d]; field_simp)
      exact h3.trans_lt (h4.trans_lt (by rw [div_lt_div_iff₀ (by positivity) hμs]; nlinarith))
    let ls := Λ - t ^ 3; let lo := t ^ 3; let Wo := t⁻¹ ^ 2
    obtain ⟨ps, po, ks, wo, ko, As, Ao, _, hko_eq, _, _, _, _, hf⟩ :=
      exists_isFeasibleHQuad_of_reduced4 (V := V) (w_s := w_s) hΛ hK hμs hμo
        (isHybridReduced4_iff.mpr ⟨sub_pos.mpr ht3_Λ, hWs, pow_pos ht 3,
          pow_pos (inv_pos.mpr ht) 2, by linarith⟩)
    have hko_eq' : ko ≤ K := by
      rwa [hko_eq, show (Wo⁻¹ + lo) / μ_o = t ^ 2 * (1 + t) / μ_o by dsimp [Wo, lo]; field_simp]
    have hmin_eq : min Wo W_s = W_s := min_eq_right
      (by dsimp [Wo]; rw [inv_pow, ← one_div, le_div_iff₀' (pow_pos ht 2)]; exact ht2_Ws)
    have hWsinv : w_s / μ_s * W_s⁻¹ = Λ * W_s := by
      rw [show w_s / μ_s = Λ * W_s ^ 2 by rw [Real.sq_sqrt (by positivity)]; field_simp]
      field_simp
    have hdiff : profitHReduced V Λ K w_s μ_s μ_o ls W_s lo Wo - optProfitS V Λ w_s μ_s =
        t ^ 3 * (w_s / μ_s - t * (Λ⁻¹ + (K * μ_o ^ 2)⁻¹ * (1 + t) ^ 2)) + t ^ 6 * W_s / Λ := by
      rw [profitHReduced_def, hmin_eq, optProfitS_eq_of_ge hΛ hw hμs hVgt.le, barCs_def,
        show w_s / μ_s * (W_s⁻¹ + ls) = Λ * W_s + ls * (w_s / μ_s) by linarith [hWsinv],
        show (K * μ_o ^ 2)⁻¹ * (Wo⁻¹ + lo) ^ 2 = (K * μ_o ^ 2)⁻¹ * (t ^ 4 * (1 + t) ^ 2) by
          dsimp [Wo, lo]; field_simp,
        show ls ^ 2 * W_s + 2 * ls * lo * W_s + lo ^ 2 * Wo = (Λ ^ 2 - t ^ 6) * W_s + t ^ 4 by
          dsimp [ls, lo, Wo]; field_simp; ring]
      dsimp [W_s, ls, lo]; field_simp; ring
    have ha := mul_pos (pow_pos ht 3) (sub_pos.mpr ht_gap)
    exact (by linarith [show 0 < t ^ 6 * W_s / Λ by positivity] :
        optProfitS V Λ w_s μ_s < profitH w_s ps po ks wo ls lo).trans_le
      (le_csSup (feasibleProfitsH_bddAbove hV.le hΛ.le hw.le)
        ⟨ps, po, ks, wo, ko, ls, lo, W_s, Wo, As, Ao, hf hko_eq', rfl⟩)

/-- Quadratic-cost hybrid profit `optProfitHQuad` strictly dominates System S for all positive
parameters (`K_{SH} = 0`). -/
theorem optProfitS_lt_optProfitHQuad {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    optProfitS V Λ w_s μ_s < optProfitHQuad V Λ K w_s μ_s μ_o :=
  (optProfitS_lt_optProfitH hV hΛ hK hw hμs hμo).trans_le
    (optProfitH_le_optProfitHQuad hV.le hΛ.le hw.le hK)

private lemma exists_active_hquad_near {V Λ K w_s μ_s μ_o η : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hη : 0 < η)
    (hη_le : η ≤ min (optProfitHQuad V Λ K w_s μ_s μ_o - optProfitOQuad V Λ K μ_o)
      (optProfitHQuad V Λ K w_s μ_s μ_o - optProfitS V Λ w_s μ_s) / 2) :
    ∃ ps po ks wo ko ls lo Ws Wo As Ao,
      IsCustomerSplit V ps Ws po Wo As Ao ∧ ls = Λ * unifProb As ∧ lo = Λ * unifProb Ao ∧
      (0 < ks ∧ ls < ks * μ_s ∧ Ws = leadTime ks μ_s ls) ∧
      (0 ≤ wo ∧ 0 < ko ∧ lo < ko * μ_o ∧ Wo = leadTime ko μ_o lo ∧ ko ^ 2 = lo * K * wo) ∧
      0 < Ws ∧ 0 < lo ∧ ks = (Ws⁻¹ + ls) / μ_s ∧
      optProfitHQuad V Λ K w_s μ_s μ_o - η < profitH w_s ps po ks wo ls lo ∧
      (optProfitHQuad V Λ K w_s μ_s μ_o - optProfitS V Λ w_s μ_s) / 2 ≤ V * lo ∧
      (optProfitHQuad V Λ K w_s μ_s μ_o - optProfitOQuad V Λ K μ_o) / 2 ≤ V * ls := by
  obtain ⟨π, hmem, hlt⟩ := exists_lt_of_lt_csSup (feasibleProfitsHQuad_nonempty V Λ K w_s μ_s μ_o)
    (sub_lt_self (optProfitHQuad V Λ K w_s μ_s μ_o) hη)
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ :=
    mem_feasibleProfitsHQuad_iff.mp hmem
  obtain ⟨hsplit, hls_eq, hlo_eq, hS, hO⟩ := isFeasibleHQuad_iff.mp hf
  have hO_pos := optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_pos hV hΛ hK hμo
  have hη_O := hη_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hη_S := hη_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  rcases hybrid_channel_cases (P := fun wo ko lo ↦ ko ^ 2 = lo * K * wo)
      hΛ hw hμs hsplit hls_eq hlo_eq hS hO with
      hle0 | hleS | ⟨po', hOq, hleO⟩ | ⟨hls, hWs, hlo, hWo, hsum, hks, hOact, hrev⟩
  · linarith
  · linarith
  · exact absurd (optProfitOQuad_def .. ▸ le_csSup (feasibleProfitsOQuad_bddAbove hV.le hΛ.le)
      ⟨po', wo, ko, lo, Wo, isFeasibleOQuad_iff.mpr (Or.inl hOq), rfl⟩) (by linarith)
  · obtain ⟨hwo, hko, hlto, hWo_eq, hsq⟩ := hOact
    have := profitH_le_optProfitS_add hV.le hΛ hw hμs hls hWs hlo hWo hsum hks hwo hrev
    have := profitH_le_optProfitOQuad_add hV.le hΛ hK hw hμo hWs hlo hWo hsum hls.le
      hks hμs hWo_eq hsq hrev
    exact ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hsplit, hls_eq, hlo_eq,
      hS.resolve_right fun h ↦ by linarith [h.2.1], ⟨hwo, hko, hlto, hWo_eq, hsq⟩,
      hWs, hlo, hks, hlt, by linarith, by linarith⟩

/-- Quadratic-cost hybrid optimal profit `optProfitHQuad` is strictly increasing in `K`. -/
theorem optProfitHQuad_strictMono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ < K₂) :
    optProfitHQuad V Λ K₁ w_s μ_s μ_o < optProfitHQuad V Λ K₂ w_s μ_s μ_o := by
  have hK₂ : 0 < K₂ := hK₁.trans hK
  rcases eq_or_lt_of_le (optProfitOQuad_le_optProfitHQuad (w_s := w_s) (μ_s := μ_s)
      hV.le hΛ.le hw.le (K := K₁) (μ_o := μ_o)) with hEq | hgtO
  · exact hEq ▸ (optProfitOQuad_strictMono_K hV hΛ hμo hK₁ hK).trans_le
      (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le hw.le)
  · set δ := min (optProfitHQuad V Λ K₁ w_s μ_s μ_o - optProfitOQuad V Λ K₁ μ_o)
      (optProfitHQuad V Λ K₁ w_s μ_s μ_o - optProfitS V Λ w_s μ_s)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hgtO)
      (sub_pos.mpr (optProfitS_lt_optProfitHQuad hV hΛ hK₁ hw hμs hμo))
    set ε := (δ / (2 * V * μ_o)) ^ 2 * (K₁⁻¹ - K₂⁻¹)
    have hε : 0 < ε := mul_pos (sq_pos_of_pos (by positivity))
      (sub_pos.mpr ((inv_lt_inv₀ hK₂ hK₁).mpr hK))
    obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hsplit, hls_eq, hlo_eq, hS,
        ⟨_, hko, hlto, hWo_eq, hsq⟩, _, hlo, _, hlt, hVlo, _⟩ :=
      exists_active_hquad_near hV hΛ hK₁ hw hμs hμo (η := min (δ / 2) (ε / 2))
        (lt_min (div_pos hδ two_pos) (div_pos hε two_pos)) (min_le_left _ _)
    have hko_ge : δ / (2 * V * μ_o) ≤ ko := by
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos hV) hμo)]
      nlinarith [hlto, min_le_right (optProfitHQuad V Λ K₁ w_s μ_s μ_o - optProfitOQuad V Λ K₁ μ_o)
        (optProfitHQuad V Λ K₁ w_s μ_s μ_o - optProfitS V Λ w_s μ_s)]
    let wo' := ko ^ 2 / (lo * K₂)
    have hboost : ε ≤ profitH w_s ps po ks wo' ls lo - profitH w_s ps po ks wo ls lo := by
      rw [profitH_def, profitH_def, show (ps * ls - w_s * ks + po * lo - lo * wo') -
        (ps * ls - w_s * ks + po * lo - lo * wo) = lo * wo - lo * wo' from by ring,
        show lo * wo = ko ^ 2 * K₁⁻¹ by rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hK₁.ne']; linarith,
        show lo * wo' = ko ^ 2 * K₂⁻¹ by dsimp [wo']; field_simp, ← mul_sub]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hko_ge 2) (sub_nonneg.mpr (inv_anti₀ hK₁ hK.le))
    have hf2 : IsFeasibleHQuad V Λ K₂ μ_s μ_o ps po ks wo' ko ls lo Ws Wo As Ao :=
      isFeasibleHQuad_iff.mpr ⟨hsplit, hls_eq, hlo_eq, Or.inl hS,
        Or.inl ⟨by dsimp [wo']; positivity, hko, hlto, hWo_eq, by dsimp [wo']; field_simp⟩⟩
    exact (by linarith [min_le_right (δ / 2) (ε / 2)] :
        optProfitHQuad V Λ K₁ w_s μ_s μ_o < profitH w_s ps po ks wo' ls lo).trans_le
      (le_csSup (feasibleProfitsHQuad_bddAbove hV.le hΛ.le hw.le)
        ⟨ps, po, ks, wo', ko, ls, lo, Ws, Wo, As, Ao, hf2, rfl⟩)

/-! ### Section 2: Continuity, Strict Wage Monotonicity, Switching Curve, and Regimes -/

private lemma optProfitH_lip_aux {S₁ S₂ : Set ℝ} {V Λ w₁ w₂ sup₁ sup₂ : ℝ}
    (hV : 0 ≤ V) (hΛ : 0 ≤ Λ) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) (h2 : 0 ≤ sup₂) (hle : sup₂ ≤ sup₁)
    (hs₁ : sup₁ = sSup S₁) (hs₂ : sup₂ = sSup S₂) (hne₁ : S₁.Nonempty) (hbdd₂ : BddAbove S₂)
    (hmem : ∀ π ∈ S₁, ∃ ps po ks wo ls lo Ws Wo As Ao,
      profitH w₂ ps po ks wo ls lo ∈ S₂ ∧ IsCustomerSplit V ps Ws po Wo As Ao ∧
      ls = Λ * unifProb As ∧ lo = Λ * unifProb Ao ∧
      0 ≤ ks ∧ 0 ≤ Ws ∧ 0 ≤ Wo ∧ 0 ≤ wo ∧ π = profitH w₁ ps po ks wo ls lo) :
    0 ≤ sup₁ - sup₂ ∧ sup₁ - sup₂ ≤ (V * Λ / w₁) * (w₂ - w₁) := by
  refine ⟨sub_nonneg.mpr hle, sub_le_iff_le_add'.mpr (hs₁ ▸ csSup_le hne₁ fun π hm ↦ ?_)⟩
  obtain ⟨ps, po, ks, wo, ls, lo, Ws, Wo, As, Ao,
    h2m, hsp, hls, hlo, hks0, hWs, hWo, hwo, rfl⟩ := hmem π hm
  rcases le_or_gt (profitH w₁ ps po ks wo ls lo) 0 with h0 | hpos
  · exact h0.trans (add_nonneg h2 (mul_nonneg (by positivity) (sub_nonneg.mpr hw)))
  · have hrev := split_rev_le' hV hΛ hWs hWo hsp hls hlo
    have hlow : 0 ≤ lo * wo := mul_nonneg (hlo ▸ mul_nonneg hΛ (unifProb_nonneg _)) hwo
    have hks : ks ≤ V * Λ / w₁ := (le_div_iff₀ hw₁).mpr (by rw [profitH_def] at hpos; linarith)
    have hsup2 := hs₂ ▸ le_csSup hbdd₂ h2m
    rw [profitH_def] at hsup2 ⊢; nlinarith [sub_nonneg.mpr hw]

/-- Wage Lipschitz continuity for `optProfitHQuad` on `(0, ∞)`. -/
theorem optProfitHQuad_lip_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    0 ≤ optProfitHQuad V Λ K w₁ μ_s μ_o - optProfitHQuad V Λ K w₂ μ_s μ_o ∧
      optProfitHQuad V Λ K w₁ μ_s μ_o - optProfitHQuad V Λ K w₂ μ_s μ_o ≤
        (V * Λ / w₁) * (w₂ - w₁) := by
  have hw₂ := hw₁.trans_le hw
  refine optProfitH_lip_aux hV.le hΛ.le hw₁ hw
    ((optProfitS_nonneg (μ_s := μ_s) hV.le hΛ.le hw₂.le).trans
      (optProfitS_le_optProfitHQuad hV.le hΛ.le hw₂.le))
    (optProfitHQuad_antitone_w_s hV.le hΛ.le hw₁.le hw) (optProfitHQuad_def ..)
    (optProfitHQuad_def ..) (feasibleProfitsHQuad_nonempty V Λ K w₁ μ_s μ_o)
    (feasibleProfitsHQuad_bddAbove (K := K) (μ_s := μ_s) (μ_o := μ_o) hV.le hΛ.le hw₂.le)
    fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ :=
    mem_feasibleProfitsHQuad_iff.mp hm
  obtain ⟨hsp, hls, hlo, hS, hO⟩ := isFeasibleHQuad_iff.mp hf
  exact ⟨ps, po, ks, wo, ls, lo, Ws, Wo, As, Ao, ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao,
    hf, rfl⟩, hsp, hls, hlo, hS.elim (fun h ↦ h.1.le) (fun h ↦ h.1.ge),
    hS.elim (fun h ↦ h.2.2 ▸ (leadTime_pos h.2.1).le) (fun h ↦ h.2.2.2.ge),
    hO.elim (fun h ↦ h.2.2.2.1 ▸ (leadTime_pos h.2.2.1).le) (fun h ↦ h.2.2.2.1.ge),
    hO.elim (fun h ↦ h.1) (fun h ↦ h.2.2.2.2), rfl⟩

/-- Wage Lipschitz continuity for exact `optProfitH` on `(0, ∞)`. -/
theorem optProfitH_lip_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    0 ≤ optProfitH V Λ K w₁ μ_s μ_o - optProfitH V Λ K w₂ μ_s μ_o ∧
      optProfitH V Λ K w₁ μ_s μ_o - optProfitH V Λ K w₂ μ_s μ_o ≤
        (V * Λ / w₁) * (w₂ - w₁) := by
  have hw₂ := hw₁.trans_le hw
  refine optProfitH_lip_aux hV.le hΛ.le hw₁ hw (optProfitH_nonneg hV.le hΛ.le hw₂.le)
    (optProfitH_antitone_w_s hV.le hΛ.le hw₁.le hw) (optProfitH_def ..) (optProfitH_def ..)
    (feasibleProfitsH_nonempty V Λ K w₁ μ_s μ_o)
    (feasibleProfitsH_bddAbove (K := K) (μ_s := μ_s) (μ_o := μ_o) hV.le hΛ.le hw₂.le)
    fun π hm ↦ ?_
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hf, rfl⟩ := mem_feasibleProfitsH_iff.mp hm
  obtain ⟨hsp, hls, hlo, hS, hO⟩ := isFeasibleH_iff.mp hf
  exact ⟨ps, po, ks, wo, ls, lo, Ws, Wo, As, Ao, ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao,
    hf, rfl⟩, hsp, hls, hlo, hS.elim (fun h ↦ h.1.le) (fun h ↦ h.1.ge),
    hS.elim (fun h ↦ h.2.2 ▸ (leadTime_pos h.2.1).le) (fun h ↦ h.2.2.2.ge),
    hO.elim (fun h ↦ h.2.2.2.1 ▸ (leadTime_pos h.2.2.1).le) (fun h ↦ h.2.2.2.1.ge),
    hO.elim (fun h ↦ h.1) (fun h ↦ h.2.2.2.2), rfl⟩

/-- `optProfitHQuad` is continuous in employee wage `w_s > 0`. -/
theorem optProfitHQuad_continuousOn_w_s {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) :
    ContinuousOn (fun w_s ↦ optProfitHQuad V Λ K w_s μ_s μ_o) (Ioi 0) := by
  rw [Metric.continuousOn_iff]; intro w₀ hw₀ ε hε; have hw₀p : 0 < w₀ := mem_Ioi.mp hw₀
  refine ⟨min (w₀ / 2) (ε * (w₀ / 2) / (V * Λ + 1)), by positivity, fun w _ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 : w₀ / 2 < w := by
    rw [abs_lt] at hdist; linarith [min_le_left (w₀ / 2) (ε * (w₀ / 2) / (V * Λ + 1))]
  have h2 : |w - w₀| < ε * (w₀ / 2) / (V * Λ + 1) := hdist.trans_le (min_le_right _ _)
  have hlip {a b : ℝ} (ha : w₀ / 2 < a) (hab : a ≤ b) :
      |optProfitHQuad V Λ K a μ_s μ_o - optProfitHQuad V Λ K b μ_s μ_o| ≤
        (V * Λ / (w₀ / 2)) * (b - a) := by
    have hl := optProfitHQuad_lip_w_s (K := K) (μ_s := μ_s) (μ_o := μ_o) hV hΛ
      (lt_trans (by positivity) ha) hab
    exact (abs_of_nonneg hl.1).symm ▸ hl.2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) ha.le) (sub_nonneg.mpr hab))
  have hbound : |optProfitHQuad V Λ K w μ_s μ_o - optProfitHQuad V Λ K w₀ μ_s μ_o| ≤
      (V * Λ / (w₀ / 2)) * |w - w₀| := by
    rcases le_total w w₀ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact hlip h1 h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hlip (by linarith) h
  have hlt1 : V * Λ / (V * Λ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith [hbound.trans (mul_le_mul_of_nonneg_left h2.le (by positivity)),
    show (V * Λ / (w₀ / 2)) * (ε * (w₀ / 2) / (V * Λ + 1)) = ε * (V * Λ / (V * Λ + 1)) by
      field_simp]

/-- `optProfitHQuad` is strictly decreasing in `w_s` whenever
`optProfitOQuad < optProfitHQuad`. -/
theorem optProfitHQuad_strictAnti_w_s_of_gt {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ < w₂)
    (hgt : optProfitOQuad V Λ K μ_o < optProfitHQuad V Λ K w₂ μ_s μ_o) :
    optProfitHQuad V Λ K w₂ μ_s μ_o < optProfitHQuad V Λ K w₁ μ_s μ_o := by
  have hw₂ := hw₁.trans hw
  set δ := min (optProfitHQuad V Λ K w₂ μ_s μ_o - optProfitOQuad V Λ K μ_o)
    (optProfitHQuad V Λ K w₂ μ_s μ_o - optProfitS V Λ w₂ μ_s)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hgt)
    (sub_pos.mpr (optProfitS_lt_optProfitHQuad hV hΛ hK hw₂ hμs hμo))
  set ε := (w₂ - w₁) * (δ / (2 * V * μ_s))
  have hε : 0 < ε := mul_pos (sub_pos.mpr hw) (by positivity)
  obtain ⟨ps, po, ks, wo, ko, ls, lo, Ws, Wo, As, Ao, hsplit, hls_eq, hlo_eq, hS, hOact,
      hWs, _, hks, hlt, _, hVls⟩ :=
    exists_active_hquad_near hV hΛ hK hw₂ hμs hμo (η := min (δ / 2) (ε / 2))
      (lt_min (div_pos hδ two_pos) (div_pos hε two_pos)) (min_le_left _ _)
  have hks_ge : δ / (2 * V * μ_s) ≤ ks := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos hV) hμs)]
    have h1 : ls ≤ ks * μ_s := by rw [hks, div_mul_cancel₀ _ hμs.ne']; linarith [inv_pos.mpr hWs]
    nlinarith [min_le_left (optProfitHQuad V Λ K w₂ μ_s μ_o - optProfitOQuad V Λ K μ_o)
      (optProfitHQuad V Λ K w₂ μ_s μ_o - optProfitS V Λ w₂ μ_s)]
  have hboost : ε ≤ profitH w₁ ps po ks wo ls lo - profitH w₂ ps po ks wo ls lo := by
    rw [profitH_def, profitH_def, show (ps * ls - w₁ * ks + po * lo - lo * wo) -
      (ps * ls - w₂ * ks + po * lo - lo * wo) = (w₂ - w₁) * ks from by ring]
    exact mul_le_mul_of_nonneg_left hks_ge (sub_nonneg.mpr hw.le)
  exact (by linarith [min_le_right (δ / 2) (ε / 2)] :
      optProfitHQuad V Λ K w₂ μ_s μ_o < profitH w₁ ps po ks wo ls lo).trans_le
    (le_csSup (feasibleProfitsHQuad_bddAbove hV.le hΛ.le hw₁.le) ⟨ps, po, ks, wo, ko, ls, lo, Ws,
      Wo, As, Ao, isFeasibleHQuad_iff.mpr ⟨hsplit, hls_eq, hlo_eq, Or.inl hS, Or.inl hOact⟩, rfl⟩)

/-- Switching wage curve `w_{s,OH}(K)` above which System O matches quadratic hybrid profit. -/
def thresholdWsOH (V Λ K μ_s μ_o : ℝ) : ℝ :=
  sInf {w_s | 0 < w_s ∧ optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o}
/-- Unfolding lemma for `thresholdWsOH`. -/
theorem thresholdWsOH_def (V Λ K μ_s μ_o : ℝ) : thresholdWsOH V Λ K μ_s μ_o =
    sInf {w_s | 0 < w_s ∧ optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o} := by rfl

private lemma thresholdWsOH_set_ne_bdd {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    {w_s | 0 < w_s ∧ optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o}.Nonempty ∧
      ∃ δ > 0, ∀ w_s ∈
        {w_s | 0 < w_s ∧ optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o},
        δ ≤ w_s := by
  refine ⟨⟨V * μ_s, mul_pos hV hμs, optProfitHQuad_eq_optProfitOQuad_of_le_barCs hV hΛ hK
    (mul_pos hV hμs) hμs hμo ?_⟩, ?_⟩
  · rw [barCs_def, show V * μ_s / μ_s = V by field_simp]
    linarith [Real.sqrt_pos.mpr (div_pos (mul_pos hV hμs) (mul_pos hΛ hμs))]
  · have hO_lt := optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_lt hV hΛ hK hμo
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (optProfitS_tendsto_nhdsGT_zero hV hΛ hμs) (V * Λ - optProfitOQuad V Λ K μ_o)
      (sub_pos.mpr hO_lt)
    refine ⟨δ, hδ, fun w ⟨hw0, hweq⟩ ↦ by_contra fun hlt ↦ ?_⟩
    have hS := hδ_lt hw0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hw0]; exact not_le.mp hlt)
    rw [Real.dist_eq, abs_lt] at hS; linarith [optProfitS_lt_optProfitHQuad hV hΛ hK hw0 hμs hμo]

/-- Switching wage `thresholdWsOH` is strictly positive for all positive parameters. -/
theorem thresholdWsOH_pos {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) : 0 < thresholdWsOH V Λ K μ_s μ_o := by
  obtain ⟨hne, δ, hδ, hlb⟩ := thresholdWsOH_set_ne_bdd hV hΛ hK hμs hμo
  rw [thresholdWsOH_def]; exact hδ.trans_le (le_csInf hne hlb)

/-- At `w_s = thresholdWsOH`, quadratic hybrid profit equals `optProfitOQuad`. -/
theorem optProfitHQuad_at_thresholdWsOH {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    optProfitHQuad V Λ K (thresholdWsOH V Λ K μ_s μ_o) μ_s μ_o = optProfitOQuad V Λ K μ_o := by
  have hw0 := thresholdWsOH_pos hV hΛ hK hμs hμo
  obtain ⟨hne, δ₀, hδ₀, hlb⟩ := thresholdWsOH_set_ne_bdd hV hΛ hK hμs hμo
  refine le_antisymm ?_ (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le hw0.le)
  by_contra hlt; have hgt := not_le.mp hlt
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp ((optProfitHQuad_continuousOn_w_s (K := K)
    (μ_s := μ_s) (μ_o := μ_o) hV hΛ).continuousAt (Ioi_mem_nhds hw0))
    ((optProfitHQuad V Λ K (thresholdWsOH V Λ K μ_s μ_o) μ_s μ_o - optProfitOQuad V Λ K μ_o) / 2)
    (by linarith)
  obtain ⟨w, ⟨hw_pos, hweq⟩, hw_lt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (thresholdWsOH V Λ K μ_s μ_o) hδ)
  have hw_ge : thresholdWsOH V Λ K μ_s μ_o ≤ w :=
    thresholdWsOH_def .. ▸ csInf_le ⟨0, fun x hx ↦ hδ₀.le.trans (hlb x hx)⟩ ⟨hw_pos, hweq⟩
  have hdiff := hδ_lt (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw_ge)]; linarith)
  rw [Real.dist_eq, abs_lt] at hdiff; linarith

/-- Hybrid profit coincides with System O iff `thresholdWsOH ≤ w_s`. -/
theorem optProfitHQuad_eq_optProfitOQuad_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o ↔
      thresholdWsOH V Λ K μ_s μ_o ≤ w_s :=
  ⟨fun heq ↦ thresholdWsOH_def .. ▸ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hw, heq⟩,
   fun hle ↦ le_antisymm ((optProfitHQuad_antitone_w_s hV.le hΛ.le
     (thresholdWsOH_pos hV hΛ hK hμs hμo).le hle).trans_eq
     (optProfitHQuad_at_thresholdWsOH hV hΛ hK hμs hμo))
     (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le hw.le)⟩

/-- Hybrid profit strictly exceeds System O iff `w_s < thresholdWsOH`. -/
theorem optProfitOQuad_lt_optProfitHQuad_iff {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    optProfitOQuad V Λ K μ_o < optProfitHQuad V Λ K w_s μ_s μ_o ↔
      w_s < thresholdWsOH V Λ K μ_s μ_o := by
  rw [lt_iff_le_and_ne, and_iff_right (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le hw.le),
    ne_comm, ne_eq, optProfitHQuad_eq_optProfitOQuad_iff hV hΛ hK hw hμs hμo, not_le]

/-- Regime `O` predicate: only the on-demand service is optimal (`w_s ≥ thresholdWsOH`). -/
def InRegimeO (V Λ μ_s μ_o w_s K : ℝ) : Prop :=
  0 < w_s ∧ 0 < K ∧ thresholdWsOH V Λ K μ_s μ_o ≤ w_s
/-- Unfolding characterization of `InRegimeO`. -/
@[simp] theorem inRegimeO_iff {V Λ μ_s μ_o w_s K : ℝ} :
    InRegimeO V Λ μ_s μ_o w_s K ↔ 0 < w_s ∧ 0 < K ∧ thresholdWsOH V Λ K μ_s μ_o ≤ w_s := .rfl

/-- Regime `H` predicate: two differentiated services are strictly optimal
(`w_s < thresholdWsOH`). -/
def InRegimeH (V Λ μ_s μ_o w_s K : ℝ) : Prop :=
  0 < w_s ∧ 0 < K ∧ w_s < thresholdWsOH V Λ K μ_s μ_o
/-- Unfolding characterization of `InRegimeH`. -/
@[simp] theorem inRegimeH_iff {V Λ μ_s μ_o w_s K : ℝ} :
    InRegimeH V Λ μ_s μ_o w_s K ↔ 0 < w_s ∧ 0 < K ∧ w_s < thresholdWsOH V Λ K μ_s μ_o := .rfl

/-- Every point in Regime `O` satisfies `thresholdKF < K` (matching `O ⊆ {K ≥ K_F}`). -/
theorem thresholdKF_lt_of_inRegimeO {V Λ μ_s μ_o w_s K : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hO : InRegimeO V Λ μ_s μ_o w_s K) :
    thresholdKF V Λ w_s μ_s μ_o < K := by
  obtain ⟨hw, hK, hws⟩ := inRegimeO_iff.mp hO
  by_cases hVcs : V ≤ barCs Λ w_s μ_s
  · rw [thresholdKF_def]; dsimp only; simp only [hVcs, ↓reduceIte]; exact hK
  · refine (profitRatioSO_lt_one_iff hV hΛ hK hw hμs hμo (not_le.mp hVcs).le).mp ?_
    have hO_pos := optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_pos hV hΛ hK hμo
    rw [profitRatioSO_def, div_lt_one hO_pos,
      ← (optProfitHQuad_eq_optProfitOQuad_iff hV hΛ hK hw hμs hμo).mpr hws]
    exact optProfitS_lt_optProfitHQuad hV hΛ hK hw hμs hμo

/-- Every point in Regime `H` satisfies `barCs Λ w_s μ_s < V`. -/
theorem barCs_lt_of_inRegimeH {V Λ μ_s μ_o w_s K : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hH : InRegimeH V Λ μ_s μ_o w_s K) :
    barCs Λ w_s μ_s < V := by
  obtain ⟨hw, hK, hws⟩ := inRegimeH_iff.mp hH; by_contra hle
  have hEq := optProfitHQuad_eq_optProfitOQuad_of_le_barCs hV hΛ hK hw hμs hμo (not_lt.mp hle)
  linarith [(optProfitOQuad_lt_optProfitHQuad_iff hV hΛ hK hw hμs hμo).mpr hws]

/-- Theorem `opt-two`: partitions `(w_s, K)` into `InRegimeO` and `InRegimeH` (`K_{SH} = 0`). -/
theorem opt_two_partition {V Λ μ_s μ_o w_s K : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hK : 0 < K) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    (InRegimeO V Λ μ_s μ_o w_s K ∨ InRegimeH V Λ μ_s μ_o w_s K) ∧
      ¬ (InRegimeO V Λ μ_s μ_o w_s K ∧ InRegimeH V Λ μ_s μ_o w_s K) ∧
      (InRegimeO V Λ μ_s μ_o w_s K ↔
        optProfitOQuad V Λ K μ_o = optProfitHQuad V Λ K w_s μ_s μ_o ∧
        optProfitS V Λ w_s μ_s < optProfitHQuad V Λ K w_s μ_s μ_o) ∧
      (InRegimeH V Λ μ_s μ_o w_s K ↔
        max (optProfitS V Λ w_s μ_s) (optProfitOQuad V Λ K μ_o) <
          optProfitHQuad V Λ K w_s μ_s μ_o) := by
  have hS := optProfitS_lt_optProfitHQuad hV hΛ hK hw hμs hμo
  refine ⟨(le_or_gt (thresholdWsOH V Λ K μ_s μ_o) w_s).imp
    (fun h ↦ inRegimeO_iff.mpr ⟨hw, hK, h⟩) (fun h ↦ inRegimeH_iff.mpr ⟨hw, hK, h⟩),
    fun ⟨h1, h2⟩ ↦ by linarith [inRegimeO_iff.mp h1, inRegimeH_iff.mp h2], ?_, ?_⟩
  · rw [inRegimeO_iff, ← optProfitHQuad_eq_optProfitOQuad_iff hV hΛ hK hw hμs hμo]
    exact ⟨fun h ↦ ⟨h.2.2.symm, hS⟩, fun h ↦ ⟨hw, hK, h.1.symm⟩⟩
  · rw [inRegimeH_iff, ← optProfitOQuad_lt_optProfitHQuad_iff hV hΛ hK hw hμs hμo, max_lt_iff]
    exact ⟨fun h ↦ ⟨hS, h.2.2⟩, fun h ↦ ⟨hw, hK, h.2⟩⟩

/-- Pool threshold `thresholdKOH` guaranteeing collapse of hybrid deployment to System O. -/
def thresholdKOH (V Λ w_s μ_s μ_o : ℝ) : ℝ :=
  max (barK V Λ μ_o) (2 * Λ ^ 2 * (1 + Real.sqrt (w_s * Λ / μ_s)) /
    (μ_o ^ 2 * (Real.sqrt (w_s * Λ / μ_s)) ^ 3))
/-- Unfolding lemma for `thresholdKOH`. -/
theorem thresholdKOH_def (V Λ w_s μ_s μ_o : ℝ) :
    thresholdKOH V Λ w_s μ_s μ_o = max (barK V Λ μ_o)
      (2 * Λ ^ 2 * (1 + Real.sqrt (w_s * Λ / μ_s)) /
        (μ_o ^ 2 * (Real.sqrt (w_s * Λ / μ_s)) ^ 3)) := by rfl

/-- Positivity of `thresholdKOH`. -/
theorem thresholdKOH_pos {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμo : 0 < μ_o) :
    0 < thresholdKOH V Λ w_s μ_s μ_o :=
  thresholdKOH_def .. ▸ (barK_pos hV hΛ hμo).trans_le (le_max_left _ _)

private lemma barLo_le_of_pool_le {Λ K μ_o u : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμo : 0 < μ_o)
    (hu : 0 < u) (hpool : 2 * Λ ^ 2 * (1 + u) / (μ_o ^ 2 * u ^ 3) ≤ K) :
    barLo Λ K μ_o ≤ u := by
  rw [← barLo_ratio_strictMono.le_iff_le (barLo_pos hΛ hK hμo).le hu.le, barLo_eq hΛ hK hμo,
    div_le_div_iff₀ (mul_pos hK (sq_pos_of_pos hμo)) (by linarith)]
  nlinarith [(div_le_iff₀ (mul_pos (sq_pos_of_pos hμo) (pow_pos hu 3))).mp hpool]

/-- For `thresholdKOH V Λ w_s μ_s μ_o ≤ K`, `optProfitHQuad` collapses to `optProfitOQuad`. -/
theorem optProfitHQuad_eq_optProfitOQuad_of_le_KOH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V)
    (hΛ : 0 < Λ) (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o)
    (hK : thresholdKOH V Λ w_s μ_s μ_o ≤ K) :
    optProfitHQuad V Λ K w_s μ_s μ_o = optProfitOQuad V Λ K μ_o := by
  rw [thresholdKOH_def] at hK
  have hbarK := (le_max_left _ _).trans hK; have hKu := (le_max_right _ _).trans hK
  have hKpos := (barK_pos hV hΛ hμo).trans_le hbarK
  have hOeq : optProfitOQuad V Λ K μ_o = V * Λ - barLo Λ K μ_o * (3 + barLo Λ K μ_o) / 2 := by
    rw [optProfitOQuad_eq_of_ge hV hΛ hKpos hμo hbarK, barCo_def]; field_simp
  let a := barLo Λ K μ_o; let u := Real.sqrt (w_s * Λ / μ_s)
  have ha := barLo_pos hΛ hKpos hμo; have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hbar_u : Λ * barCs Λ w_s μ_s = u ^ 2 + 2 * u := by
    have h1 : Λ * Real.sqrt (w_s / (Λ * μ_s)) = u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Λ * Real.sqrt (w_s / (Λ * μ_s))),
        mul_pow, Real.sq_sqrt (by positivity)]; dsimp [u]; congr 1; field_simp
    rw [barCs_def, show Λ * (w_s / μ_s + 2 * Real.sqrt (w_s / (Λ * μ_s))) =
      w_s * Λ / μ_s + 2 * (Λ * Real.sqrt (w_s / (Λ * μ_s))) by ring,
      ← Real.sq_sqrt (by positivity : 0 ≤ w_s * Λ / μ_s), h1]
  have ha_cs : a * (2 + a) ≤ Λ * barCs Λ w_s μ_s := by
    have := barLo_le_of_pool_le hΛ hKpos hμo hu hKu; rw [hbar_u]; nlinarith
  have ha_V : a * (2 + a) ≤ V * Λ := by
    let s := Real.sqrt (V * Λ + 1) - 1
    have has := barLo_le_of_pool_le hΛ hKpos hμo (sub_pos.mpr (one_lt_sqrt_mul_add_one hV hΛ)) (by
      rw [show 1 + s = Real.sqrt (V * Λ + 1) from by dsimp [s]; ring]; rwa [barK_def] at hbarK)
    have hsq := (pow_le_pow_left₀ (by linarith) (by linarith : 1 + a ≤ Real.sqrt (V * Λ + 1)) 2
      ).trans_eq (Real.sq_sqrt (by nlinarith))
    linarith [show (1 + a) ^ 2 = 1 + a * (2 + a) by ring]
  have hpi4 : piH4 V Λ K w_s μ_s μ_o ≤ optProfitOQuad V Λ K μ_o := by
    rw [piH4_def]
    refine csSup_le (piH4_bdd_ne hV.le hΛ hKpos hw.le hμs hμo).2 fun π ⟨ls, Ws, lo, Wo, hr, hπ⟩ ↦
      ?_
    subst hπ; obtain ⟨hls, hWs, hlo, hWo, hsum⟩ := isHybridReduced4_iff.mp hr
    have hqc := quad_cost_ge_linear hΛ hKpos hμo hlo.le (mul_pos hlo hWo)
    have hco : lo ^ 2 * Wo / Λ + (K * μ_o ^ 2)⁻¹ * (Wo⁻¹ + lo) ^ 2 =
        lo * (lo * Wo) / Λ + lo ^ 2 * (1 + lo * Wo) ^ 2 / (K * μ_o ^ 2 * (lo * Wo) ^ 2) := by
      field_simp
    dsimp only at hqc; rw [← hco] at hqc
    change a * (3 + a) / 2 - a * (2 + a) * (1 - lo / Λ) ≤ _ at hqc
    have hsq_s := sq_wait_bound_S' ls hΛ hw hμs hWs
    have hstep1 : profitHReduced V Λ K w_s μ_s μ_o ls Ws lo Wo ≤ V * (ls + lo) -
        ls * barCs Λ w_s μ_s - (a * (3 + a) / 2 - a * (2 + a) * (1 - lo / Λ)) := by
      rw [profitHReduced_def, add_div, add_div]
      linarith [show ls * barCs Λ w_s μ_s = ls * (w_s / μ_s) +
        2 * ls * Real.sqrt (w_s / (Λ * μ_s)) by rw [barCs_def]; ring,
        show w_s / μ_s * (Ws⁻¹ + ls) = w_s / (μ_s * Ws) + ls * (w_s / μ_s) by field_simp,
        show 0 ≤ 2 * ls * lo * min Wo Ws / Λ from
          div_nonneg (mul_nonneg (by positivity) (le_min hWo.le hWs.le)) hΛ.le]
    have hrem1 : (a * (2 + a) / Λ - V) * (Λ - ls - lo) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by rw [sub_nonpos, div_le_iff₀ hΛ]; linarith) (by linarith)
    have hrem2 : (a * (2 + a) / Λ - barCs Λ w_s μ_s) * ls ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by rw [sub_nonpos, div_le_iff₀ hΛ]; linarith) hls.le
    rw [hOeq]; linarith [show a * (2 + a) * (1 - lo / Λ) =
      (a * (2 + a) / Λ) * (Λ - ls - lo) + (a * (2 + a) / Λ) * ls by field_simp; ring]
  have hSO : optProfitS V Λ w_s μ_s ≤ optProfitOQuad V Λ K μ_o := by
    by_cases hVcs : V ≤ barCs Λ w_s μ_s
    · have hS0 : optProfitS V Λ w_s μ_s = 0 := hVcs.eq_or_lt.elim
        (fun h ↦ by rw [h, optProfitS_eq_of_ge hΛ hw hμs le_rfl, sub_self, mul_zero])
        (optProfitS_eq_of_lt hΛ hw hμs)
      exact hS0 ▸ (optProfitOQuad_eq hV hΛ hKpos hμo ▸ optProfitOFormula_pos hV hΛ hKpos hμo).le
    · rw [optProfitS_eq_of_ge hΛ hw hμs (not_le.mp hVcs).le, hOeq]
      nlinarith [show Λ * (V - barCs Λ w_s μ_s) = V * Λ - Λ * barCs Λ w_s μ_s by ring]
  rw [optProfitHQuad_eq_max_piH4 hV.le hΛ hKpos hw hμs hμo]
  exact le_antisymm (max_le hSO (max_le le_rfl hpi4)) (le_max_of_le_right (le_max_left _ _))

/-- Under `thresholdKOH ≤ K` and `μ_o * (barLo Λ K μ_o) ^ 2 ≤ 2 * Λ`, exact hybrid profit
coincides with exact System O profit (`optProfitO = optProfitOQuad`). -/
theorem optProfitH_eq_optProfitO_of_le_KOH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK : thresholdKOH V Λ w_s μ_s μ_o ≤ K)
    (hcond : μ_o * (barLo Λ K μ_o) ^ 2 ≤ 2 * Λ) :
    optProfitH V Λ K w_s μ_s μ_o = optProfitO V Λ K μ_o ∧
      optProfitO V Λ K μ_o = optProfitOQuad V Λ K μ_o := by
  have hbarK : barK V Λ μ_o ≤ K := (le_max_left _ _).trans (thresholdKOH_def .. ▸ hK)
  have hKpos : 0 < K := (barK_pos hV hΛ hμo).trans_le hbarK
  have hO := optProfitO_eq_optProfitOQuad_of_le hV hΛ hKpos hμo
    (optStaffO_le_of_ge hΛ hKpos hμo hbarK hcond)
  refine ⟨le_antisymm ?_ (optProfitO_le_optProfitH hV.le hΛ.le hw.le), hO⟩
  calc optProfitH V Λ K w_s μ_s μ_o ≤ optProfitHQuad V Λ K w_s μ_s μ_o :=
        optProfitH_le_optProfitHQuad hV.le hΛ.le hw.le hKpos
    _ = optProfitOQuad V Λ K μ_o := optProfitHQuad_eq_optProfitOQuad_of_le_KOH hV hΛ hw hμs hμo hK
    _ = optProfitO V Λ K μ_o := hO.symm

/-- When `thresholdKOH V Λ w_s μ_s μ_o ≤ K`, `thresholdWsOH V Λ K μ_s μ_o ≤ w_s`. -/
theorem thresholdWsOH_le_of_le_KOH {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK : thresholdKOH V Λ w_s μ_s μ_o ≤ K) :
    thresholdWsOH V Λ K μ_s μ_o ≤ w_s :=
  (optProfitHQuad_eq_optProfitOQuad_iff hV hΛ ((thresholdKOH_pos hV hΛ hμo).trans_le hK)
    hw hμs hμo).mp (optProfitHQuad_eq_optProfitOQuad_of_le_KOH hV hΛ hw hμs hμo hK)

/-- Strict lead-time ordering `checkWo < hatWo` between the `sl` and `ol` branch unconstrained
contractor lead times for `0 < lo < Λ` (`main.tex:1946`). -/
theorem checkWo_lt_hatWo {Λ K μ_o lo : ℝ} (hΛ : 0 < Λ) (hK : 0 < K) (hμo : 0 < μ_o)
    (hlo0 : 0 < lo) (hloΛ : lo < Λ) : checkWo Λ K μ_o lo < hatWo Λ K μ_o lo := by
  have h2Λ : 0 < 2 * Λ - lo := by linarith
  have h1 := mul_pos hlo0 (Real.sqrt_pos.mpr (div_pos hΛ h2Λ))
  have h2 := Real.sqrt_pos.mpr (mul_pos hΛ hlo0)
  rw [checkWo_def, hatWo_def, checkLo_def, hatLo_def]; refine div_lt_div_of_pos_right ?_ hlo0
  have hlam_lt : lo * Real.sqrt (Λ / (2 * Λ - lo)) < Real.sqrt (Λ * lo) := by
    rw [← Real.sqrt_sq h1.le]; refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [mul_pow, Real.sq_sqrt (div_pos hΛ h2Λ).le,
      show lo ^ 2 * (Λ / (2 * Λ - lo)) = Λ * lo * (lo / (2 * Λ - lo)) by ring]
    exact mul_lt_of_lt_one_right (mul_pos hΛ hlo0) ((div_lt_one h2Λ).mpr (by linarith))
  rw [← barLo_lt_iff h2 hK hμo (barLo_pos h1 hK hμo).le, barLo_eq h1 hK hμo]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlam_lt h1.le (by norm_num)) two_pos) (mul_pos hK (sq_pos_of_pos hμo))

/-! ### Section 3: Value of Service Proliferation (`thm-pi-K-ws`) -/

/-- Relative profit value `Δ_o = 1 - π^S / π^*` of the on-demand channel (quadratic model). -/
def deltaO (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  1 - optProfitS V Λ w_s μ_s / optProfitHQuad V Λ K w_s μ_s μ_o
/-- Unfolding lemma for `deltaO`. -/
theorem deltaO_def (V Λ K w_s μ_s μ_o : ℝ) : deltaO V Λ K w_s μ_s μ_o =
    1 - optProfitS V Λ w_s μ_s / optProfitHQuad V Λ K w_s μ_s μ_o := by rfl

/-- Relative profit value `Δ_s = 1 - π^O / π^*` of the standard channel (quadratic model). -/
def deltaS (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  1 - optProfitOQuad V Λ K μ_o / optProfitHQuad V Λ K w_s μ_s μ_o
/-- Unfolding lemma for `deltaS`. -/
theorem deltaS_def (V Λ K w_s μ_s μ_o : ℝ) : deltaS V Λ K w_s μ_s μ_o =
    1 - optProfitOQuad V Λ K μ_o / optProfitHQuad V Λ K w_s μ_s μ_o := by rfl

/-- Relative profit value `Δ_o = 1 - π^S / π^*` in the exact uniform-reservation model. -/
def deltaOExact (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  1 - optProfitS V Λ w_s μ_s / optProfitH V Λ K w_s μ_s μ_o
/-- Unfolding lemma for `deltaOExact`. -/
theorem deltaOExact_def (V Λ K w_s μ_s μ_o : ℝ) : deltaOExact V Λ K w_s μ_s μ_o =
    1 - optProfitS V Λ w_s μ_s / optProfitH V Λ K w_s μ_s μ_o := by rfl

/-- Relative profit value `Δ_s = 1 - π^O / π^*` in the exact uniform-reservation model. -/
def deltaSExact (V Λ K w_s μ_s μ_o : ℝ) : ℝ :=
  1 - optProfitO V Λ K μ_o / optProfitH V Λ K w_s μ_s μ_o
/-- Unfolding lemma for `deltaSExact`. -/
theorem deltaSExact_def (V Λ K w_s μ_s μ_o : ℝ) : deltaSExact V Λ K w_s μ_s μ_o =
    1 - optProfitO V Λ K μ_o / optProfitH V Λ K w_s μ_s μ_o := by rfl

private lemma one_sub_div_mono {A B₁ B₂ : ℝ} (hA : 0 ≤ A) (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) :
    1 - A / B₁ ≤ 1 - A / B₂ := sub_le_sub_left (div_le_div_of_nonneg_left hA hB₁ hB) 1

/-- Value of the on-demand channel `deltaO` is nondecreasing in the contractor pool `K`. -/
theorem deltaO_mono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμo : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    deltaO V Λ K₁ w_s μ_s μ_o ≤ deltaO V Λ K₂ w_s μ_s μ_o := by
  rw [deltaO_def, deltaO_def]
  exact one_sub_div_mono (optProfitS_nonneg hV.le hΛ.le hw.le)
    ((optProfitOQuad_eq hV hΛ hK₁ hμo ▸ optProfitOFormula_pos hV hΛ hK₁ hμo).trans_le
      (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le hw.le))
    (optProfitHQuad_mono_K hV.le hΛ.le hw.le hK₁ hK)

/-- When `barCs Λ w_s μ_s < V`, `deltaO` is strictly increasing in the contractor pool `K`. -/
theorem deltaO_strictMono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ < K₂)
    (hCs : barCs Λ w_s μ_s < V) :
    deltaO V Λ K₁ w_s μ_s μ_o < deltaO V Λ K₂ w_s μ_s μ_o := by
  have hS := (optProfitS_eq_of_ge hΛ hw hμs hCs.le).symm ▸ mul_pos hΛ (sub_pos.mpr hCs)
  rw [deltaO_def, deltaO_def]
  exact sub_lt_sub_left (div_lt_div_of_pos_left hS
    (hS.trans (optProfitS_lt_optProfitHQuad hV hΛ hK₁ hw hμs hμo))
    (optProfitHQuad_strictMono_K hV hΛ hw hμs hμo hK₁ hK)) 1

/-- Exact-model value `deltaOExact` is nondecreasing in the contractor pool `K`. -/
theorem deltaOExact_mono_K {V Λ w_s μ_s μ_o K₁ K₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμo : 0 < μ_o) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    deltaOExact V Λ K₁ w_s μ_s μ_o ≤ deltaOExact V Λ K₂ w_s μ_s μ_o := by
  rw [deltaOExact_def, deltaOExact_def]
  exact one_sub_div_mono (optProfitS_nonneg hV.le hΛ.le hw.le)
    ((optProfitO_pos hV hΛ hK₁ hμo).trans_le (optProfitO_le_optProfitH hV.le hΛ.le hw.le))
    (optProfitH_mono_K hV.le hΛ.le hw.le hK₁ hK)

/-- Value of the standard channel `deltaS` is antitone in employee wage `w_s > 0`. -/
theorem deltaS_antitone_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμo : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    deltaS V Λ K w₂ μ_s μ_o ≤ deltaS V Λ K w₁ μ_s μ_o := by
  have hO := optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_pos hV hΛ hK hμo
  rw [deltaS_def, deltaS_def]
  exact one_sub_div_mono hO.le
    (hO.trans_le (optProfitOQuad_le_optProfitHQuad hV.le hΛ.le (hw₁.trans_le hw).le))
    (optProfitHQuad_antitone_w_s hV.le hΛ.le hw₁.le hw)

/-- Exact-model value `deltaSExact` is antitone in employee wage `w_s > 0`. -/
theorem deltaSExact_antitone_w_s {V Λ K μ_s μ_o w₁ w₂ : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hμo : 0 < μ_o) (hw₁ : 0 < w₁) (hw : w₁ ≤ w₂) :
    deltaSExact V Λ K w₂ μ_s μ_o ≤ deltaSExact V Λ K w₁ μ_s μ_o := by
  have hO := optProfitO_pos hV hΛ hK hμo; rw [deltaSExact_def, deltaSExact_def]
  exact one_sub_div_mono hO.le
    (hO.trans_le (optProfitO_le_optProfitH hV.le hΛ.le (hw₁.trans_le hw).le))
    (optProfitH_antitone_w_s hV.le hΛ.le hw₁.le hw)

private lemma one_sub_div_bounds {V Λ A B C : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hA0 : 0 ≤ A)
    (hAB : A ≤ B) (hB0 : 0 < B) (hBV : B ≤ V * Λ) (hAC : Λ * (V - C) ≤ A) :
    0 ≤ 1 - A / B ∧ 1 - A / B ≤ C / V := by
  refine ⟨sub_nonneg.mpr ((div_le_one hB0).mpr hAB), ?_⟩
  by_cases hVC : V ≤ C
  · exact (sub_le_self 1 (div_nonneg hA0 hB0.le)).trans ((one_le_div hV).mpr hVC)
  · have hpos : 0 ≤ Λ * (V - C) := mul_nonneg hΛ.le (sub_nonneg.mpr (not_le.mp hVC).le)
    have hdiv := (div_le_div_of_nonneg_right hAC (mul_pos hV hΛ).le).trans
      (div_le_div_of_nonneg_left (hpos.trans hAC) hB0 hBV)
    linarith [show 1 - Λ * (V - C) / (V * Λ) = C / V by field_simp; ring]

private lemma mul_sub_barCs_le_optProfitS {V Λ w_s μ_s : ℝ} (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) : Λ * (V - barCs Λ w_s μ_s) ≤ optProfitS V Λ w_s μ_s := by
  rcases le_or_gt (barCs Λ w_s μ_s) V with hle | hlt
  · rw [optProfitS_eq_of_ge hΛ hw hμs hle]
  · rw [optProfitS_eq_of_lt hΛ hw hμs hlt]
    exact mul_nonpos_of_nonneg_of_nonpos hΛ.le (by linarith)

/-- Strict positivity and tight upper bound `0 < deltaO ≤ barCs / V` (Theorem `thm-pi-K-ws`). -/
theorem deltaO_pos_and_le {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    0 < deltaO V Λ K w_s μ_s μ_o ∧ deltaO V Λ K w_s μ_s μ_o ≤ barCs Λ w_s μ_s / V := by
  have hS_lt := optProfitS_lt_optProfitHQuad hV hΛ hK hw hμs hμo
  have hS_nn := optProfitS_nonneg (μ_s := μ_s) hV.le hΛ.le hw.le; rw [deltaO_def]
  exact ⟨sub_pos.mpr ((div_lt_one (hS_nn.trans_lt hS_lt)).mpr hS_lt), (one_sub_div_bounds hV hΛ
    hS_nn hS_lt.le (hS_nn.trans_lt hS_lt) (optProfitHQuad_le hV.le hΛ.le hw.le)
    (mul_sub_barCs_le_optProfitS hΛ hw hμs)).2⟩

/-- Nonnegativity and tight upper bound `0 ≤ deltaS ≤ barCo / V` (Theorem `thm-pi-K-ws`). -/
theorem deltaS_nonneg_and_le {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμo : 0 < μ_o) :
    0 ≤ deltaS V Λ K w_s μ_s μ_o ∧ deltaS V Λ K w_s μ_s μ_o ≤ barCo Λ K μ_o / V := by
  have hO_pos := optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_pos hV hΛ hK hμo
  have hO_le := optProfitOQuad_le_optProfitHQuad (w_s := w_s) (μ_s := μ_s) hV.le hΛ.le hw.le
    (K := K) (μ_o := μ_o)
  rw [deltaS_def]
  exact one_sub_div_bounds hV hΛ hO_pos.le hO_le (hO_pos.trans_le hO_le)
    (optProfitHQuad_le hV.le hΛ.le hw.le)
    (optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_ge_full_coverage hV hΛ hK hμo)

/-- Exact-model positivity and upper bound `0 < deltaOExact ≤ barCs / V`. -/
theorem deltaOExact_pos_and_le {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hK : 0 < K)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) :
    0 < deltaOExact V Λ K w_s μ_s μ_o ∧ deltaOExact V Λ K w_s μ_s μ_o ≤ barCs Λ w_s μ_s / V := by
  have hS_lt := optProfitS_lt_optProfitH hV hΛ hK hw hμs hμo
  have hS_nn := optProfitS_nonneg (μ_s := μ_s) hV.le hΛ.le hw.le; rw [deltaOExact_def]
  exact ⟨sub_pos.mpr ((div_lt_one (hS_nn.trans_lt hS_lt)).mpr hS_lt), (one_sub_div_bounds hV hΛ
    hS_nn hS_lt.le (hS_nn.trans_lt hS_lt) (optProfitH_le hV.le hΛ.le hw.le)
    (mul_sub_barCs_le_optProfitS hΛ hw hμs)).2⟩

/-- Exact-model bounds `0 ≤ deltaSExact ≤ barCo / V` when `optStaffO V Λ K μ_o ≤ K`. -/
theorem deltaSExact_nonneg_and_le_of_le {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμo : 0 < μ_o) (hstaff : optStaffO V Λ K μ_o ≤ K) :
    0 ≤ deltaSExact V Λ K w_s μ_s μ_o ∧ deltaSExact V Λ K w_s μ_s μ_o ≤ barCo Λ K μ_o / V := by
  have hO_pos := optProfitO_pos hV hΛ hK hμo
  have hO_le := optProfitO_le_optProfitH (w_s := w_s) (μ_s := μ_s) hV.le hΛ.le hw.le
    (K := K) (μ_o := μ_o)
  have hO_eq := optProfitO_eq_optProfitOQuad_of_le hV hΛ hK hμo hstaff; rw [deltaSExact_def]
  exact one_sub_div_bounds hV hΛ hO_pos.le hO_le (hO_pos.trans_le hO_le)
    (optProfitH_le hV.le hΛ.le hw.le)
    (hO_eq ▸ optProfitOQuad_eq hV hΛ hK hμo ▸ optProfitOFormula_ge_full_coverage hV hΛ hK hμo)

/-- Exact-model bounds `0 ≤ deltaSExact ≤ barCo / V` under uniform contractor interiority. -/
theorem deltaSExact_nonneg_and_le_of_cond {V Λ K w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hK : 0 < K) (hw : 0 < w_s) (hμo : 0 < μ_o)
    (hcond : μ_o * (Real.sqrt (V * Λ + 1) - 1) ^ 2 ≤ 2 * Λ) :
    0 ≤ deltaSExact V Λ K w_s μ_s μ_o ∧ deltaSExact V Λ K w_s μ_s μ_o ≤ barCo Λ K μ_o / V :=
  deltaSExact_nonneg_and_le_of_le hV hΛ hK hw hμo (optStaffO_le_K_of_cond hV hΛ hK hμo hcond)

private lemma tendsto_one_sub_div {α : Type*} {F : Filter α} {H : α → ℝ} {V Λ A B : ℝ}
    (hV : 0 < V) (hΛ : 0 < Λ) (hH : Tendsto H F (nhds (V * Λ)))
    (hAB : B = 1 - A / (V * Λ)) : Tendsto (fun x ↦ 1 - A / H x) F (nhds B) :=
  hAB ▸ tendsto_const_nhds.sub (tendsto_const_nhds.div hH (mul_pos hV hΛ).ne')

private lemma tendsto_squeeze_nhdsGT_zero {f : ℝ → ℝ} {V Λ μ_s : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hlo : ∀ w > 0, optProfitS V Λ w μ_s ≤ f w) (hhi : ∀ w > 0, f w ≤ V * Λ) :
    Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (V * Λ)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (optProfitS_tendsto_nhdsGT_zero hV hΛ hμs)
    tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with w hw; exact hlo w (mem_Ioi.mp hw))
    (by filter_upwards [self_mem_nhdsWithin] with w hw; exact hhi w (mem_Ioi.mp hw))

private lemma exists_atTop_gt_sub {f : ℝ → ℝ} {L ε : ℝ} (hf : Tendsto f atTop (nhds L))
    (hε : 0 < ε) : ∃ K > 0, L - ε < f K :=
  ((eventually_gt_atTop (0 : ℝ)).and (hf.eventually (Ioi_mem_nhds (sub_lt_self _ hε)))).exists

private lemma exists_nhdsGT_zero_gt_sub {f : ℝ → ℝ} {L ε : ℝ}
    (hf : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds L)) (hε : 0 < ε) : ∃ w > 0, L - ε < f w := by
  have : (nhdsWithin (0 : ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact (eventually_mem_nhdsWithin.and (hf.eventually (Ioi_mem_nhds (sub_lt_self _ hε)))).exists

/-- As `K → ∞` with `barCs Λ w_s μ_s ≤ V`, `deltaO` converges to `barCs Λ w_s μ_s / V`. -/
theorem deltaO_tendsto_atTop_K {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    Tendsto (fun K ↦ deltaO V Λ K w_s μ_s μ_o) atTop (nhds (barCs Λ w_s μ_s / V)) := by
  simp_rw [deltaO_def]
  exact tendsto_one_sub_div hV hΛ ((optProfitOQuad_tendsto_atTop hV hΛ hμo).congr' (by
    filter_upwards [eventually_ge_atTop (thresholdKOH V Λ w_s μ_s μ_o)] with K hK
    exact (optProfitHQuad_eq_optProfitOQuad_of_le_KOH hV hΛ hw hμs hμo hK).symm))
    (by rw [optProfitS_eq_of_ge hΛ hw hμs hCs]; field_simp; ring)

/-- Tightness of the `deltaO ≤ barCs / V` upper bound as `K → ∞`. -/
theorem exists_K_deltaO_gt_sub {V Λ w_s μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hw : 0 < w_s)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) (hε : 0 < ε) :
    ∃ K > 0, barCs Λ w_s μ_s / V - ε < deltaO V Λ K w_s μ_s μ_o :=
  exists_atTop_gt_sub (deltaO_tendsto_atTop_K hV hΛ hw hμs hμo hCs) hε

/-- As `w_s → 0⁺` with `barK V Λ μ_o ≤ K`, `deltaS` converges to `barCo Λ K μ_o / V`. -/
theorem deltaS_tendsto_nhdsGT_zero_ws {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK : barK V Λ μ_o ≤ K) :
    Tendsto (fun w_s ↦ deltaS V Λ K w_s μ_s μ_o)
      (nhdsWithin 0 (Ioi 0)) (nhds (barCo Λ K μ_o / V)) := by
  have hKpos := (barK_pos hV hΛ hμo).trans_le hK; simp_rw [deltaS_def]
  exact tendsto_one_sub_div hV hΛ (tendsto_squeeze_nhdsGT_zero hV hΛ hμs
    (fun _ hw ↦ optProfitS_le_optProfitHQuad hV.le hΛ.le hw.le)
    (fun _ hw ↦ optProfitHQuad_le hV.le hΛ.le hw.le))
    (by rw [optProfitOQuad_eq_of_ge hV hΛ hKpos hμo hK]; field_simp; ring)

/-- Tightness of the `deltaS ≤ barCo / V` upper bound as `w_s → 0⁺`. -/
theorem exists_ws_deltaS_gt_sub {V Λ K μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ) (hμs : 0 < μ_s)
    (hμo : 0 < μ_o) (hK : barK V Λ μ_o ≤ K) (hε : 0 < ε) :
    ∃ w_s > 0, barCo Λ K μ_o / V - ε < deltaS V Λ K w_s μ_s μ_o :=
  exists_nhdsGT_zero_gt_sub (deltaS_tendsto_nhdsGT_zero_ws hV hΛ hμs hμo hK) hε

/-- As `K → ∞` with `barCs Λ w_s μ_s ≤ V`, `deltaOExact` converges to `barCs Λ w_s μ_s / V`. -/
theorem deltaOExact_tendsto_atTop_K {V Λ w_s μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) :
    Tendsto (fun K ↦ deltaOExact V Λ K w_s μ_s μ_o) atTop (nhds (barCs Λ w_s μ_s / V)) := by
  have h0 := (tendsto_const_nhds (x := μ_o)).mul ((barLo_tendsto_zero_atTop hΛ hμo).pow 2)
  rw [show μ_o * (0 : ℝ) ^ 2 = 0 by ring] at h0
  simp_rw [deltaOExact_def]
  exact tendsto_one_sub_div hV hΛ ((optProfitOQuad_tendsto_atTop hV hΛ hμo).congr' (by
    filter_upwards [eventually_ge_atTop (thresholdKOH V Λ w_s μ_s μ_o),
      h0.eventually (Iic_mem_nhds (mul_pos two_pos hΛ))] with K hK hc
    have he := optProfitH_eq_optProfitO_of_le_KOH hV hΛ hw hμs hμo hK hc
    exact (he.1.trans he.2).symm))
    (by rw [optProfitS_eq_of_ge hΛ hw hμs hCs]; field_simp; ring)

/-- Tightness of the `deltaOExact ≤ barCs / V` upper bound as `K → ∞`. -/
theorem exists_K_deltaOExact_gt_sub {V Λ w_s μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hw : 0 < w_s) (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hCs : barCs Λ w_s μ_s ≤ V) (hε : 0 < ε) :
    ∃ K > 0, barCs Λ w_s μ_s / V - ε < deltaOExact V Λ K w_s μ_s μ_o :=
  exists_atTop_gt_sub (deltaOExact_tendsto_atTop_K hV hΛ hw hμs hμo hCs) hε

/-- As `w_s → 0⁺` with `barK V Λ μ_o ≤ K` and `optStaffO ≤ K`, `deltaSExact` converges to
`barCo Λ K μ_o / V`. -/
theorem deltaSExact_tendsto_nhdsGT_zero_ws {V Λ K μ_s μ_o : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK : barK V Λ μ_o ≤ K)
    (hstaff : optStaffO V Λ K μ_o ≤ K) :
    Tendsto (fun w_s ↦ deltaSExact V Λ K w_s μ_s μ_o)
      (nhdsWithin 0 (Ioi 0)) (nhds (barCo Λ K μ_o / V)) := by
  have hKpos := (barK_pos hV hΛ hμo).trans_le hK; simp_rw [deltaSExact_def]
  exact tendsto_one_sub_div hV hΛ (tendsto_squeeze_nhdsGT_zero hV hΛ hμs
    (fun _ hw ↦ optProfitS_le_optProfitH hV.le hΛ.le hw.le)
    (fun _ hw ↦ optProfitH_le hV.le hΛ.le hw.le))
    (by rw [optProfitO_eq_optProfitOQuad_of_le hV hΛ hKpos hμo hstaff,
      optProfitOQuad_eq_of_ge hV hΛ hKpos hμo hK]; field_simp; ring)

/-- Tightness of the `deltaSExact ≤ barCo / V` upper bound as `w_s → 0⁺`. -/
theorem exists_ws_deltaSExact_gt_sub {V Λ K μ_s μ_o ε : ℝ} (hV : 0 < V) (hΛ : 0 < Λ)
    (hμs : 0 < μ_s) (hμo : 0 < μ_o) (hK : barK V Λ μ_o ≤ K)
    (hstaff : optStaffO V Λ K μ_o ≤ K) (hε : 0 < ε) :
    ∃ w_s > 0, barCo Λ K μ_o / V - ε < deltaSExact V Λ K w_s μ_s μ_o :=
  exists_nhdsGT_zero_gt_sub (deltaSExact_tendsto_nhdsGT_zero_ws hV hΛ hμs hμo hK hstaff) hε

end Papers.arxiv_2411_06793
