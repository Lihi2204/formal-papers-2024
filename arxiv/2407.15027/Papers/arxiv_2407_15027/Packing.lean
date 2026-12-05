module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.Defs

/-!
# Packing Metric Mean Dimension with Potential

This module formalizes under standard Lean axioms the packing premeasure, packing outer measure,
critical packing threshold, and upper and lower packing metric mean dimensions with potential on
subsets of pseudometric spaces, together with constant-shift covariance, countable-union stability,
and the Vitali comparison inequalities bounding Bowen metric mean dimension with potential by
packing metric mean dimension with potential.

## Main declarations

- `Papers.arxiv_2407_15027.IsDisjointClosedBowenPacking`,
  `Papers.arxiv_2407_15027.packingPotPremeasure`, `Papers.arxiv_2407_15027.packingPotLim`,
  `Papers.arxiv_2407_15027.packingPotMeasure`, `Papers.arxiv_2407_15027.packingPotCrit`,
  `Papers.arxiv_2407_15027.packingUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.packingLowerMetricMeanDimPot`: packing Carathéodory–Tricot hierarchy
  with potential.
- `Papers.arxiv_2407_15027.packingUpperMetricMeanDimPot_add_const`,
  `Papers.arxiv_2407_15027.packingLowerMetricMeanDimPot_add_const`: constant-shift covariance
  (Proposition 2.3).
- `Papers.arxiv_2407_15027.packingPotCrit_iUnion`: countable-union stability of the critical
  packing threshold (Proposition 2.4 / `\label{prop A}`).
- `Papers.arxiv_2407_15027.bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.bowenLowerMetricMeanDimPot_le_packingLowerMetricMeanDimPot`: upper and
  lower Bowen-le-Packing inequalities (`[YCZ22, Proposition 3.4]`, cited at `main.tex` lines
  395–396).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §2.3, Propositions 2.3 & 2.4 / `\label{prop A}` (`main.tex` lines 241–301):
  `IsDisjointClosedBowenPacking`, `packingPotPremeasure`, `packingPotLim`, `packingPotMeasure`,
  `packingPotCrit`, `packingUpperMetricMeanDimPot`, `packingLowerMetricMeanDimPot`,
  `packingUpperMetricMeanDimPot_add_const`, `packingLowerMetricMeanDimPot_add_const`,
  `packingPotCrit_iUnion`.
- §3 preamble (`main.tex` lines 395–396):
  `bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot`,
  `bowenLowerMetricMeanDimPot_le_packingLowerMetricMeanDimPot`.

## Formalization Notes

- Display `main.tex` line 249 prints `P_ε(f, Z, s, d, ψ)` inside the cover sum instead of
  `P_ε(f, Z_i, s, d, ψ)` (as used correctly in the proof of Proposition 2.4 at line 288);
  `packingPotMeasure` formalizes the intended cover sum `∑' i, packingPotLim f (C i) ε s ψ`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Topology Bornology ENNReal
open scoped NNReal ENNReal Topology

/-! ## Private `EReal` Rescaling and Order Helpers -/

section PrivateHelpers

private lemma orderIso_sInf_image_packing {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (S : Set α) : sInf (e '' S) = e (sInf S) :=
  sInf_image.trans (e.map_sInf S).symm

private noncomputable def addRealOrderIsoPacking (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private noncomputable def mulPosRealOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun a := (c : EReal) * a
  invFun a := ((c⁻¹ : ℝ) : EReal) * a
  left_inv a := by
    dsimp only
    cases a with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc))]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  right_inv a := by
    dsimp only
    cases a with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc)]
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), ← EReal.coe_mul, mul_le_mul_iff_right₀ hc]

private lemma limsup_add_real_packing {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) :=
  ((addRealOrderIsoPacking c).limsup_apply).symm

private lemma liminf_add_real_packing {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) :=
  ((addRealOrderIsoPacking c).liminf_apply).symm

private lemma limsup_mul_pos_real {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    limsup (fun x ↦ (c : EReal) * u x) l = (c : EReal) * limsup u l :=
  ((mulPosRealOrderIso c hc).limsup_apply).symm

private lemma liminf_mul_pos_real {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    liminf (fun x ↦ (c : EReal) * u x) l = (c : EReal) * liminf u l :=
  ((mulPosRealOrderIso c hc).liminf_apply).symm

private lemma log_one_div_pos_packing {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma ereal_add_div_pos_packing (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (a + ((c * d : ℝ) : EReal)) / (d : EReal) = a / (d : EReal) + (c : EReal) := by
  have hd_er : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases a with
  | bot =>
    rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top hd_er hd_top, EReal.bot_add]
  | top =>
    rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hd_er hd_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
    congr 1; rw [add_div, mul_div_cancel_right₀ c hd.ne']

private lemma limsup_div_log_add_const_packing (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_packing (M ε) c (log_one_div_pos_packing hε.1 hε.2)]
  rw [limsup_congr hev, limsup_add_real_packing]

private lemma liminf_div_log_add_const_packing (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_packing (M ε) c (log_one_div_pos_packing hε.1 hε.2)]
  rw [liminf_congr hev, liminf_add_real_packing]

private lemma crit_eq_sSup_top_packing {g : ℝ → ℝ≥0∞}
    (hjump : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ < s₂ → g s₁ < ⊤ → g s₂ = 0) :
    sInf {(s : EReal) | (s : ℝ) (_ : g s = 0)} = sSup {(s : EReal) | (s : ℝ) (_ : g s = ⊤)} := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    rcases eq_top_or_lt_top y with rfl | _
    · exact le_top
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hy
    by_cases h0 : g r = 0
    · exact (sInf_le (s := {(s : EReal) | (s : ℝ) (_ : g s = 0)}) ⟨r, h0, rfl⟩).trans hr_lt.le
    · exfalso
      obtain ⟨r', hr_gt', hr_r'⟩ := EReal.exists_between_coe_real hr_gt
      have htop : g r' = ⊤ := by
        by_contra hne
        exact h0 (hjump (EReal.coe_lt_coe_iff.mp hr_r') (lt_top_iff_ne_top.mpr hne))
      exact hr_gt'.not_ge (le_sSup (s := {(s : EReal) | (s : ℝ) (_ : g s = ⊤)}) ⟨r', htop, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨s, hs_top, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨t, ht0, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! hlt
    have h0 : g s = 0 := hjump hlt (ht0.symm ▸ ENNReal.zero_lt_top)
    rw [hs_top] at h0
    exact top_ne_zero h0

private lemma tsum_half_pow_mul_packing (δ : ℝ≥0∞) :
    (∑' n : ℕ, δ / 2 ^ (n + 1)) = δ := by
  have hgeom : (∑' n : ℕ, δ / 2 ^ (n + 1)) = δ * ∑' n : ℕ, ((1 : ℝ≥0∞) / 2) ^ (n + 1) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [one_div, ← ENNReal.inv_pow, div_eq_mul_inv]
  rw [hgeom, ENNReal.tsum_geometric_add_one, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

private lemma tendsto_exp_neg_mul_zero_packing {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_natCast_atTop_atTop

private lemma map_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) :
    Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  have hle : ∀ {c : ℝ}, 0 < c → Filter.map (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) ≤ 𝓝[>] 0 := fun {c} hc ↦ by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ε : ℝ ↦ c * ε) := continuous_const.mul continuous_id'
      simpa [mul_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hc hε
  refine le_antisymm (hle hk) ?_
  have hid : (fun ε : ℝ ↦ k * (k⁻¹ * ε)) = id := funext fun ε ↦ mul_inv_cancel_left₀ hk.ne' ε
  calc 𝓝[>] (0 : ℝ)
      = Filter.map id (𝓝[>] 0) := Filter.map_id.symm
    _ = Filter.map (fun ε : ℝ ↦ k * (k⁻¹ * ε)) (𝓝[>] 0) := by rw [hid]
    _ = Filter.map (fun ε : ℝ ↦ k * ε) (Filter.map (fun ε : ℝ ↦ k⁻¹ * ε) (𝓝[>] 0)) :=
        (Filter.map_map).symm
    _ ≤ Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) := Filter.map_mono (hle (inv_pos.mpr hk))

private lemma limsup_comp_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    limsup (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = limsup u (𝓝[>] 0) := by
  calc limsup (u ∘ fun ε : ℝ ↦ k * ε) (𝓝[>] 0)
      = limsup u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) := by
        simp only [Filter.limsup, Filter.map_map]
    _ = limsup u (𝓝[>] 0) := by rw [map_mul_nhdsGT_zero hk]

private lemma liminf_comp_mul_nhdsGT_zero {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    liminf (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = liminf u (𝓝[>] 0) := by
  calc liminf (u ∘ fun ε : ℝ ↦ k * ε) (𝓝[>] 0)
      = liminf u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) := by
        simp only [Filter.liminf, Filter.map_map]
    _ = liminf u (𝓝[>] 0) := by rw [map_mul_nhdsGT_zero hk]

private lemma ereal_div_le_mul_div_pos {a : EReal} (ha : 0 ≤ a) {d₁ d₂ c : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hc : 0 < c) (hratio : d₂ ≤ c * d₁) :
    a / (d₁ : EReal) ≤ (c : EReal) * (a / (d₂ : EReal)) := by
  rcases eq_top_or_lt_top a with rfl | ha_top
  · rw [EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd₁) (EReal.coe_ne_top _),
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd₂) (EReal.coe_ne_top _),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr hc)]
  · lift a to ℝ using ⟨ha_top.ne, (EReal.bot_lt_coe 0).trans_le ha |>.ne'⟩
    have ha_real : 0 ≤ a := EReal.coe_nonneg.mp ha
    rw [← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      div_le_iff₀ hd₁, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hd₂]
    nlinarith

private lemma tendsto_one_add_mul_ereal {L : EReal} (hL : 0 ≤ L) :
    Filter.Tendsto (fun m : ℕ ↦ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L) atTop (𝓝 L) := by
  rcases eq_top_or_lt_top L with rfl | hL_top
  · exact tendsto_const_nhds.congr fun m ↦
      (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm
  · lift L to ℝ using ⟨hL_top.ne, (EReal.bot_lt_coe 0).trans_le hL |>.ne'⟩
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * L) atTop (𝓝 ((1 + 0) * L)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul (tendsto_const_nhds (x := L))
    rw [add_zero, one_mul] at hlim
    have hcoe : Tendsto (fun m : ℕ ↦ (((1 + 1 / ((m : ℝ) + 1)) * L : ℝ) : EReal)) atTop
        (𝓝 (L : EReal)) := (continuous_coe_real_ereal.tendsto L).comp hlim
    exact hcoe.congr fun m ↦ EReal.coe_mul _ _

private lemma log_ratio_three_mul_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (h3ε : 3 * ε < Real.exp (-(1 + 1 / δ) * Real.log 3)) :
    Real.log (1 / ε) ≤ (1 + δ) * Real.log (1 / (3 * ε)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos_δlog : 0 < δ * Real.log 3 := mul_pos hδ hlog3_pos
  have hlog_gt : (1 + 1 / δ) * Real.log 3 < Real.log (1 / (3 * ε)) := by
    have h1 := Real.log_lt_log (by linarith) h3ε
    rw [Real.log_exp] at h1
    rw [one_div (3 * ε), Real.log_inv]
    linarith
  have hlog_id : Real.log (1 / ε) = Real.log (1 / (3 * ε)) + Real.log 3 := by
    rw [one_div ε, one_div (3 * ε), Real.log_inv, Real.log_inv,
      Real.log_mul (by norm_num) hε0.ne', neg_add]
    ring
  have hmul_δ : Real.log 3 < δ * Real.log (1 / (3 * ε)) := by
    have := mul_lt_mul_of_pos_left hlog_gt hδ
    have hsimpl : δ * ((1 + 1 / δ) * Real.log 3) = δ * Real.log 3 + Real.log 3 := by
      field_simp [hδ.ne']
    linarith
  linarith

private lemma limsup_div_log_three_mul_le (B P : ℝ → EReal)
    (hP_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3), 0 ≤ P ε)
    (hBP : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3), B (3 * ε) ≤ P ε) :
    limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rw [← limsup_comp_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 3)]
  have hRHS_nn : 0 ≤ limsup (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 3)] with ε hε
    have hd := log_one_div_pos_packing hε.1 (by linarith [hε.2])
    exact EReal.div_nonneg (hP_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      limsup (fun ε : ℝ ↦ B (3 * ε) / (Real.log (1 / (3 * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) *
          limsup (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / 3) (Real.exp (-(1 + 1 / δ) * Real.log 3) / 3)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    rw [← limsup_mul_pos_real (c := 1 + δ) (by positivity)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε3 : ε ∈ Ioo (0 : ℝ) (1 / 3) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hd₁ : 0 < Real.log (1 / (3 * ε)) :=
      log_one_div_pos_packing (by linarith [hε.1]) (by linarith [hε3.2])
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_packing hε.1 (by linarith [hε3.2])
    have hle1 : B (3 * ε) / (Real.log (1 / (3 * ε)) : EReal) ≤
        P ε / (Real.log (1 / (3 * ε)) : EReal) :=
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hBP ε hε3)
    have h3ε_lt : 3 * ε < Real.exp (-(1 + 1 / δ) * Real.log 3) := by
      have := hε.2.trans_le (min_le_right _ _)
      linarith
    exact hle1.trans (ereal_div_le_mul_div_pos (hP_nn ε hε3) hd₁ hd₂ (by positivity)
      (log_ratio_three_mul_le hδ hε.1 h3ε_lt))
  exact ge_of_tendsto (tendsto_one_add_mul_ereal hRHS_nn) (Eventually.of_forall hstep)

private lemma liminf_div_log_three_mul_le (B P : ℝ → EReal)
    (hP_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3), 0 ≤ P ε)
    (hBP : ∀ ε ∈ Ioo (0 : ℝ) (1 / 3), B (3 * ε) ≤ P ε) :
    liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rw [← liminf_comp_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 3)]
  have hRHS_nn : 0 ≤ liminf (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 3)] with ε hε
    have hd := log_one_div_pos_packing hε.1 (by linarith [hε.2])
    exact EReal.div_nonneg (hP_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      liminf (fun ε : ℝ ↦ B (3 * ε) / (Real.log (1 / (3 * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) *
          liminf (fun ε : ℝ ↦ P ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / 3) (Real.exp (-(1 + 1 / δ) * Real.log 3) / 3)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    rw [← liminf_mul_pos_real (c := 1 + δ) (by positivity)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε3 : ε ∈ Ioo (0 : ℝ) (1 / 3) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hd₁ : 0 < Real.log (1 / (3 * ε)) :=
      log_one_div_pos_packing (by linarith [hε.1]) (by linarith [hε3.2])
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_packing hε.1 (by linarith [hε3.2])
    have hle1 : B (3 * ε) / (Real.log (1 / (3 * ε)) : EReal) ≤
        P ε / (Real.log (1 / (3 * ε)) : EReal) :=
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hBP ε hε3)
    have h3ε_lt : 3 * ε < Real.exp (-(1 + 1 / δ) * Real.log 3) := by
      have := hε.2.trans_le (min_le_right _ _)
      linarith
    exact hle1.trans (ereal_div_le_mul_div_pos (hP_nn ε hε3) hd₁ hd₂ (by positivity)
      (log_ratio_three_mul_le hδ hε.1 h3ε_lt))
  exact ge_of_tendsto (tendsto_one_add_mul_ereal hRHS_nn) (Eventually.of_forall hstep)

end PrivateHelpers

/-! ## Section 1: Packing Premeasure, Outer Measure, and Dimension with Potential -/

section PackingPotential

variable {X : Type*} [PseudoMetricSpace X]

/-- Admissible countable pairwise disjoint closed Bowen ball packing of `Z` at horizon `N` and
scale `ε`: `I` is countable, every `(x, n) ∈ I` satisfies `x ∈ Z` and `N ≤ n`, and the closed Bowen
balls `bowenClosedBall f n x ε` are pairwise disjoint over `I`. -/
def IsDisjointClosedBowenPacking (f : X → X) (Z : Set X) (N : ℕ) (ε : ℝ)
    (I : Set (X × ℕ)) : Prop :=
  I.Countable ∧ (∀ p ∈ I, p.1 ∈ Z ∧ N ≤ p.2) ∧
    I.PairwiseDisjoint fun p ↦ Dynamics.bowenClosedBall f p.2 p.1 ε

/-- Definitional unfolding of `IsDisjointClosedBowenPacking`. -/
lemma isDisjointClosedBowenPacking_def (f : X → X) (Z : Set X) (N : ℕ) (ε : ℝ)
    (I : Set (X × ℕ)) :
    IsDisjointClosedBowenPacking f Z N ε I =
      (I.Countable ∧ (∀ p ∈ I, p.1 ∈ Z ∧ N ≤ p.2) ∧
        I.PairwiseDisjoint fun p ↦ Dynamics.bowenClosedBall f p.2 p.1 ε) := by rfl

/-- Characterization of `IsDisjointClosedBowenPacking`. -/
@[simp] theorem isDisjointClosedBowenPacking_iff {f : X → X} {Z : Set X} {N : ℕ} {ε : ℝ}
    {I : Set (X × ℕ)} :
    IsDisjointClosedBowenPacking f Z N ε I ↔
      I.Countable ∧ (∀ p ∈ I, p.1 ∈ Z ∧ N ≤ p.2) ∧
        I.PairwiseDisjoint fun p ↦ Dynamics.bowenClosedBall f p.2 p.1 ε := Iff.rfl

/-- Packing premeasure with potential $P_{N, \varepsilon}(f, Z, s, d, \psi)$: supremum over
countable pairwise disjoint closed Bowen ball packings `I` of `Z` with horizons `≥ N` of
`∑' p : I, potWeight f ε s ψ p.1.1 p.1.2`. -/
noncomputable def packingPotPremeasure (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ)
    (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨆ (I : Set (X × ℕ)) (_ : IsDisjointClosedBowenPacking f Z N ε I),
    ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2

/-- Definitional unfolding of `packingPotPremeasure`. -/
lemma packingPotPremeasure_def (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotPremeasure f Z N ε s ψ =
      ⨆ (I : Set (X × ℕ)) (_ : IsDisjointClosedBowenPacking f Z N ε I),
        ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2 := by rfl

/-- Lower bound on `packingPotPremeasure` from any admissible disjoint closed Bowen ball packing. -/
theorem le_packingPotPremeasure {f : X → X} {Z : Set X} {N : ℕ} {ε s : ℝ} {ψ : X → ℝ}
    {I : Set (X × ℕ)} (hI : IsDisjointClosedBowenPacking f Z N ε I) :
    (∑' p : I, potWeight f ε s ψ p.1.1 p.1.2) ≤ packingPotPremeasure f Z N ε s ψ :=
  le_iSup₂ (f := fun (J : Set (X × ℕ)) (_ : IsDisjointClosedBowenPacking f Z N ε J) ↦
    ∑' p : J, potWeight f ε s ψ p.1.1 p.1.2) I hI

/-- On the empty set, `packingPotPremeasure` vanishes identically. -/
@[simp] theorem packingPotPremeasure_empty (f : X → X) (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotPremeasure f ∅ N ε s ψ = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun I hI ↦ ?_)
  have hemp : I = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ (hI.2.1 p hp).1
  subst hemp; simp

/-- Antitonicity of `N ↦ packingPotPremeasure f Z N ε s ψ` in the horizon `N`. -/
theorem packingPotPremeasure_antitone (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    Antitone fun N ↦ packingPotPremeasure f Z N ε s ψ := fun _ _ hMN ↦
  iSup₂_mono' fun I hI ↦
    ⟨I, ⟨hI.1, fun p hp ↦ ⟨(hI.2.1 p hp).1, hMN.trans (hI.2.1 p hp).2⟩, hI.2.2⟩, le_rfl⟩

/-- Subset monotonicity of `packingPotPremeasure`. -/
theorem packingPotPremeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (N : ℕ) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotPremeasure f Z₁ N ε s ψ ≤ packingPotPremeasure f Z₂ N ε s ψ :=
  iSup₂_mono' fun I hI ↦
    ⟨I, ⟨hI.1, fun p hp ↦ ⟨hZ (hI.2.1 p hp).1, (hI.2.1 p hp).2⟩, hI.2.2⟩, le_rfl⟩

/-- Antitonicity of `packingPotPremeasure` in the parameter `s`. -/
theorem packingPotPremeasure_anti_exp (f : X → X) (Z : Set X) (N : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    Antitone fun s ↦ packingPotPremeasure f Z N ε s ψ := fun _ _ hs ↦
  iSup₂_mono fun _ _ ↦ tsum_le_tsum fun p ↦ potWeight_anti_exp f ε hs ψ p.1.1 p.1.2

/-- Constant-shift identity for `packingPotPremeasure`. -/
theorem packingPotPremeasure_add_const (f : X → X) (Z : Set X) (N : ℕ) (ε s : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    packingPotPremeasure f Z N ε s (fun x ↦ ψ x + c) =
      packingPotPremeasure f Z N ε (s - c * Real.log (1 / ε)) ψ := by
  simp only [packingPotPremeasure_def, potWeight_add_const]

/-- Limiting packing premeasure $P_\varepsilon(f, Z, s, d, \psi) =
\inf_{N \in \mathbb{N}} P_{N+1, \varepsilon}(f, Z, s, d, \psi)$. -/
noncomputable def packingPotLim (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨅ N : ℕ, packingPotPremeasure f Z (N + 1) ε s ψ

/-- Definitional unfolding of `packingPotLim`. -/
lemma packingPotLim_def (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotLim f Z ε s ψ = ⨅ N : ℕ, packingPotPremeasure f Z (N + 1) ε s ψ := by rfl

/-- `packingPotLim` coincides with the unrestricted infimum `⨅ N : ℕ, packingPotPremeasure`. -/
theorem packingPotLim_eq_iInf (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotLim f Z ε s ψ = ⨅ N : ℕ, packingPotPremeasure f Z N ε s ψ := by
  refine le_antisymm ?_ (le_iInf fun N ↦ iInf_le (fun M ↦ packingPotPremeasure f Z M ε s ψ) (N + 1))
  refine le_iInf fun N ↦ (iInf_le (fun M ↦ packingPotPremeasure f Z (M + 1) ε s ψ) N).trans
    (packingPotPremeasure_antitone f Z ε s ψ (Nat.le_succ N))

/-- Convergence $\lim_{N \to \infty} P_{N, \varepsilon}(f, Z, s, d, \psi) =
P_\varepsilon(f, Z, s, d, \psi)$. -/
theorem tendsto_packingPotPremeasure (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    Tendsto (fun N ↦ packingPotPremeasure f Z N ε s ψ) atTop (𝓝 (packingPotLim f Z ε s ψ)) := by
  rw [packingPotLim_eq_iInf]
  exact tendsto_atTop_iInf (packingPotPremeasure_antitone f Z ε s ψ)

/-- On the empty set, `packingPotLim` vanishes identically. -/
@[simp] theorem packingPotLim_empty (f : X → X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotLim f ∅ ε s ψ = 0 := by simp [packingPotLim_def]

/-- Subset monotonicity of `packingPotLim`. -/
theorem packingPotLim_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε s : ℝ) (ψ : X → ℝ) :
    packingPotLim f Z₁ ε s ψ ≤ packingPotLim f Z₂ ε s ψ :=
  iInf_mono fun N ↦ packingPotPremeasure_mono_subset hZ (N + 1) ε s ψ

/-- Antitonicity of `packingPotLim` in the parameter `s`. -/
theorem packingPotLim_anti_exp (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    Antitone fun s ↦ packingPotLim f Z ε s ψ := fun _ _ hs ↦
  iInf_mono fun N ↦ packingPotPremeasure_anti_exp f Z (N + 1) ε ψ hs

/-- Constant-shift identity for `packingPotLim`. -/
theorem packingPotLim_add_const (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) (c : ℝ) :
    packingPotLim f Z ε s (fun x ↦ ψ x + c) =
      packingPotLim f Z ε (s - c * Real.log (1 / ε)) ψ := by
  simp only [packingPotLim_def, packingPotPremeasure_add_const]

/-- Jump property for `packingPotLim`: if `s₁ < s₂` and `packingPotLim f Z ε s₁ ψ < ⊤`, then
`packingPotLim f Z ε s₂ ψ = 0`. -/
theorem packingPotLim_eq_zero_of_lt_top {f : X → X} {Z : Set X} {ε s₁ s₂ : ℝ} {ψ : X → ℝ}
    (hs : s₁ < s₂) (hfin : packingPotLim f Z ε s₁ ψ < ⊤) :
    packingPotLim f Z ε s₂ ψ = 0 := by
  rw [packingPotLim_def, iInf_lt_iff] at hfin
  obtain ⟨N₀, hN₀_fin⟩ := hfin
  have hbound : ∀ N ≥ N₀, packingPotPremeasure f Z (N + 1) ε s₂ ψ ≤
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
        packingPotPremeasure f Z (N₀ + 1) ε s₁ ψ := fun N hN ↦ by
    refine iSup₂_le fun I hI ↦ ?_
    calc ∑' p : I, potWeight f ε s₂ ψ p.1.1 p.1.2
        ≤ ∑' p : I, ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
            potWeight f ε s₁ ψ p.1.1 p.1.2 := by
          refine tsum_le_tsum fun p ↦ ?_
          rw [potWeight_mul_factor f ε s₁ s₂ ψ p.1.1 p.1.2]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hI.2.1 p.1 p.2).2)
              (neg_nonpos.mpr (sub_pos.mpr hs).le)))) _
      _ = ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
            ∑' p : I, potWeight f ε s₁ ψ p.1.1 p.1.2 := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
            packingPotPremeasure f Z (N + 1) ε s₁ ψ :=
          mul_le_mul_right (le_packingPotPremeasure hI) _
      _ ≤ ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
            packingPotPremeasure f Z (N₀ + 1) ε s₁ ψ :=
          mul_le_mul_right (packingPotPremeasure_antitone f Z ε s₁ ψ (Nat.add_le_add_right hN 1)) _
  have hlim : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal (Real.exp (-(s₂ - s₁) * ((N + 1 : ℕ) : ℝ))) *
        packingPotPremeasure f Z (N₀ + 1) ε s₁ ψ) atTop (𝓝 0) := by
    have hexp := (tendsto_exp_neg_mul_zero_packing (sub_pos.mpr hs)).comp (tendsto_add_atTop_nat 1)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hexp (Or.inr hN₀_fin.ne)
  exact nonpos_iff_eq_zero.mp <| le_of_tendsto_of_tendsto
    (tendsto_atTop_iInf fun m n hmn ↦ packingPotPremeasure_antitone f Z ε s₂ ψ
      (Nat.add_le_add_right hmn 1))
    hlim ((eventually_ge_atTop N₀).mono hbound)

/-- Packing outer-type measure with potential
$\mathcal{P}_\varepsilon(f, Z, s, d, \psi) =
\inf\{\sum_{i=0}^\infty P_\varepsilon(f, C_i, s, d, \psi) : Z \subseteq \bigcup_{i=0}^\infty C_i\}$.
-/
noncomputable def packingPotMeasure (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨅ (C : ℕ → Set X) (_ : Z ⊆ ⋃ i : ℕ, C i), ∑' i : ℕ, packingPotLim f (C i) ε s ψ

/-- Definitional unfolding of `packingPotMeasure`. -/
lemma packingPotMeasure_def (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotMeasure f Z ε s ψ =
      ⨅ (C : ℕ → Set X) (_ : Z ⊆ ⋃ i : ℕ, C i), ∑' i : ℕ, packingPotLim f (C i) ε s ψ := by rfl

/-- Upper bound on `packingPotMeasure` from any countable cover `Z ⊆ ⋃ i, C i`. -/
theorem packingPotMeasure_le_tsum {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    {C : ℕ → Set X} (hcov : Z ⊆ ⋃ i : ℕ, C i) :
    packingPotMeasure f Z ε s ψ ≤ ∑' i : ℕ, packingPotLim f (C i) ε s ψ :=
  iInf₂_le C hcov

/-- `packingPotMeasure f Z ε s ψ ≤ packingPotLim f Z ε s ψ` via the trivial cover `C 0 = Z`,
`C (i + 1) = ∅`. -/
theorem packingPotMeasure_le_packingPotLim (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotMeasure f Z ε s ψ ≤ packingPotLim f Z ε s ψ := by
  let C : ℕ → Set X := fun i ↦ if i = 0 then Z else ∅
  have hcov : Z ⊆ ⋃ i : ℕ, C i := fun z hz ↦ mem_iUnion.mpr ⟨0, by simpa [C] using hz⟩
  refine (packingPotMeasure_le_tsum hcov).trans_eq ?_
  rw [tsum_eq_single 0]
  · simp [C]
  · intro i hi; simp [C, hi]

/-- On the empty set, `packingPotMeasure` vanishes identically. -/
@[simp] theorem packingPotMeasure_empty (f : X → X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotMeasure f ∅ ε s ψ = 0 :=
  nonpos_iff_eq_zero.mp ((packingPotMeasure_le_packingPotLim f ∅ ε s ψ).trans_eq (by simp))

/-- Subset monotonicity of `packingPotMeasure`. -/
theorem packingPotMeasure_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε s : ℝ) (ψ : X → ℝ) :
    packingPotMeasure f Z₁ ε s ψ ≤ packingPotMeasure f Z₂ ε s ψ :=
  iInf_mono fun _ ↦ iInf_mono' fun hcov ↦ ⟨hZ.trans hcov, le_rfl⟩

/-- Antitonicity of `packingPotMeasure` in the parameter `s`. -/
theorem packingPotMeasure_anti_exp (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    Antitone fun s ↦ packingPotMeasure f Z ε s ψ := fun _ _ hs ↦
  iInf₂_mono fun C _ ↦ tsum_le_tsum fun i ↦ packingPotLim_anti_exp f (C i) ε ψ hs

/-- Carathéodory jump property for `packingPotMeasure`: if `s₁ < s₂` and
`packingPotMeasure f Z ε s₁ ψ < ⊤`, then `packingPotMeasure f Z ε s₂ ψ = 0`. -/
theorem packingPotMeasure_eq_zero_of_lt_top {f : X → X} {Z : Set X} {ε s₁ s₂ : ℝ} {ψ : X → ℝ}
    (hs : s₁ < s₂) (hfin : packingPotMeasure f Z ε s₁ ψ < ⊤) :
    packingPotMeasure f Z ε s₂ ψ = 0 := by
  rw [packingPotMeasure_def, iInf_lt_iff] at hfin
  obtain ⟨C, hfin⟩ := hfin
  rw [iInf_lt_iff] at hfin
  obtain ⟨hcov, hsum_lt⟩ := hfin
  have hzero : ∀ i : ℕ, packingPotLim f (C i) ε s₂ ψ = 0 := fun i ↦
    packingPotLim_eq_zero_of_lt_top hs
      ((le_tsum (fun j ↦ packingPotLim f (C j) ε s₁ ψ) i).trans_lt hsum_lt)
  exact nonpos_iff_eq_zero.mp ((packingPotMeasure_le_tsum hcov).trans_eq (by simp [hzero]))

/-- Constant-shift identity for `packingPotMeasure`. -/
theorem packingPotMeasure_add_const (f : X → X) (Z : Set X) (ε s : ℝ) (ψ : X → ℝ) (c : ℝ) :
    packingPotMeasure f Z ε s (fun x ↦ ψ x + c) =
      packingPotMeasure f Z ε (s - c * Real.log (1 / ε)) ψ := by
  simp only [packingPotMeasure_def, packingPotLim_add_const]

/-- Countable subadditivity of `packingPotMeasure` on `⋃ n : ℕ, A n`. -/
theorem packingPotMeasure_iUnion_le (f : X → X) (A : ℕ → Set X) (ε s : ℝ) (ψ : X → ℝ) :
    packingPotMeasure f (⋃ n : ℕ, A n) ε s ψ ≤ ∑' n : ℕ, packingPotMeasure f (A n) ε s ψ := by
  by_cases htop : (∑' n : ℕ, packingPotMeasure f (A n) ε s ψ) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hex : ∀ n : ℕ, ∃ C : ℕ → Set X, A n ⊆ ⋃ i : ℕ, C i ∧
      (∑' i : ℕ, packingPotLim f (C i) ε s ψ) ≤
        packingPotMeasure f (A n) ε s ψ + (δ : ℝ≥0∞) / 2 ^ (n + 1) := fun n ↦ by
    have hpos_n : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 ^ (n + 1) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' (ENNReal.pow_ne_top (by norm_num))
    have hne_top : packingPotMeasure f (A n) ε s ψ ≠ ⊤ :=
      ne_top_of_le_ne_top htop (le_tsum (fun m ↦ packingPotMeasure f (A m) ε s ψ) n)
    have hlt := ENNReal.lt_add_right hne_top hpos_n.ne'
    rw [packingPotMeasure_def] at hlt; simp only [iInf_lt_iff] at hlt
    obtain ⟨C, hcov, hsum⟩ := hlt
    exact ⟨C, hcov, hsum.le⟩
  choose C hC_cov hC_sum using hex
  let D : ℕ → Set X := fun k ↦ C (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
  have hD_cov : (⋃ n : ℕ, A n) ⊆ ⋃ k : ℕ, D k := by
    refine iUnion_subset fun n z hz ↦ ?_
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hC_cov n hz)
    exact mem_iUnion.mpr ⟨Nat.pairEquiv (n, i), by simpa [D] using hzi⟩
  calc packingPotMeasure f (⋃ n : ℕ, A n) ε s ψ
      ≤ ∑' k : ℕ, packingPotLim f (D k) ε s ψ := packingPotMeasure_le_tsum hD_cov
    _ = ∑' p : ℕ × ℕ, packingPotLim f (C p.1 p.2) ε s ψ := by
        simpa [D] using (Equiv.tsum_eq Nat.pairEquiv.symm
          fun p : ℕ × ℕ ↦ packingPotLim f (C p.1 p.2) ε s ψ)
    _ = ∑' n : ℕ, ∑' i : ℕ, packingPotLim f (C n i) ε s ψ :=
        tsum_prod (f := fun n i ↦ packingPotLim f (C n i) ε s ψ)
    _ ≤ ∑' n : ℕ, (packingPotMeasure f (A n) ε s ψ + (δ : ℝ≥0∞) / 2 ^ (n + 1)) :=
        tsum_le_tsum hC_sum
    _ = (∑' n : ℕ, packingPotMeasure f (A n) ε s ψ) + (δ : ℝ≥0∞) := by
        rw [tsum_add, tsum_half_pow_mul_packing]

/-- Critical packing parameter $\mathcal{P}_\varepsilon(f, Z, d, \psi) =
\inf \{s \in \mathbb{R} : \mathcal{P}_\varepsilon(f, Z, s, d, \psi) = 0\} \in
\overline{\mathbb{R}}$. -/
noncomputable def packingPotCrit (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) : EReal :=
  sInf {(s : EReal) | (s : ℝ) (_ : packingPotMeasure f Z ε s ψ = 0)}

/-- Definitional unfolding of `packingPotCrit`. -/
lemma packingPotCrit_def (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    packingPotCrit f Z ε ψ =
      sInf {(s : EReal) | (s : ℝ) (_ : packingPotMeasure f Z ε s ψ = 0)} := by rfl

/-- Unconditional equivalence $\mathcal{P}_\varepsilon(f, Z, d, \psi) =
\sup \{s \in \mathbb{R} : \mathcal{P}_\varepsilon(f, Z, s, d, \psi) = \infty\}$. -/
theorem packingPotCrit_eq_sSup_top (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) :
    packingPotCrit f Z ε ψ = sSup {(s : EReal) | (s : ℝ) (_ : packingPotMeasure f Z ε s ψ = ⊤)} :=
  crit_eq_sSup_top_packing fun _ _ hs hfin ↦ packingPotMeasure_eq_zero_of_lt_top hs hfin

/-- Subset monotonicity of `packingPotCrit`. -/
theorem packingPotCrit_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ε : ℝ) (ψ : X → ℝ) : packingPotCrit f Z₁ ε ψ ≤ packingPotCrit f Z₂ ε ψ := by
  refine sInf_le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, nonpos_iff_eq_zero.mp ((packingPotMeasure_mono_subset hZ ε s ψ).trans_eq hs), rfl⟩

/-- Above `packingPotCrit f Z ε ψ < s`, `packingPotMeasure` vanishes. -/
theorem packingPotMeasure_eq_zero_of_gt {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hs : packingPotCrit f Z ε ψ < (s : EReal)) : packingPotMeasure f Z ε s ψ = 0 := by
  rw [packingPotCrit_def, sInf_lt_iff] at hs
  obtain ⟨_, ⟨t, ht0, rfl⟩, hts⟩ := hs
  exact nonpos_iff_eq_zero.mp
    ((packingPotMeasure_anti_exp f Z ε ψ (EReal.coe_lt_coe_iff.mp hts).le).trans_eq ht0)

/-- Below `s < packingPotCrit f Z ε ψ`, `packingPotMeasure` is `⊤`. -/
theorem packingPotMeasure_eq_top_of_lt {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hs : (s : EReal) < packingPotCrit f Z ε ψ) : packingPotMeasure f Z ε s ψ = ⊤ := by
  rw [packingPotCrit_eq_sSup_top, lt_sSup_iff] at hs
  obtain ⟨_, ⟨t, ht_top, rfl⟩, hst⟩ := hs
  exact top_unique (ht_top ▸ packingPotMeasure_anti_exp f Z ε ψ (EReal.coe_lt_coe_iff.mp hst).le)

/-- Whenever `packingPotMeasure f Z ε s ψ ≠ 0`, `(s : EReal) ≤ packingPotCrit f Z ε ψ`. -/
theorem le_packingPotCrit_of_ne_zero {f : X → X} {Z : Set X} {ε s : ℝ} {ψ : X → ℝ}
    (hne : packingPotMeasure f Z ε s ψ ≠ 0) : (s : EReal) ≤ packingPotCrit f Z ε ψ := by
  by_contra! hlt
  exact hne (packingPotMeasure_eq_zero_of_gt hlt)

/-- On the empty set, `packingPotCrit` equals `⊥`. -/
@[simp] theorem packingPotCrit_empty (f : X → X) (ε : ℝ) (ψ : X → ℝ) :
    packingPotCrit f ∅ ε ψ = ⊥ := by rw [packingPotCrit_eq_sSup_top]; simp

/-- Constant-shift identity for `packingPotCrit` on any subset $Z \subseteq X$. -/
theorem packingPotCrit_add_const (f : X → X) (Z : Set X) (ε : ℝ) (ψ : X → ℝ) (c : ℝ) :
    packingPotCrit f Z ε (fun x ↦ ψ x + c) =
      packingPotCrit f Z ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let S₁ := {(s : EReal) | (s : ℝ) (_ : packingPotMeasure f Z ε s (fun x ↦ ψ x + c) = 0)}
  let S₂ := {(s' : EReal) | (s' : ℝ) (_ : packingPotMeasure f Z ε s' ψ = 0)}
  change sInf S₁ = addRealOrderIsoPacking k (sInf S₂)
  rw [← orderIso_sInf_image_packing]
  congr 1; ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [packingPotMeasure_add_const] at hs
    refine ⟨((s - k : ℝ) : EReal), ⟨s - k, hs, rfl⟩, ?_⟩
    change ((s - k : ℝ) : EReal) + (k : EReal) = (s : EReal)
    rw [← EReal.coe_add, sub_add_cancel]
  · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    refine ⟨s' + k, ?_, EReal.coe_add s' k⟩
    rw [packingPotMeasure_add_const]; simpa [k, add_sub_cancel_right] using hs'

/-- **Proposition 2.4** (`\label{prop A}`, countable-union stability of critical packing
parameter): $\mathcal{P}_\varepsilon(f, \bigcup_{n \in \mathbb{N}} A_n, d, \psi) =
\sup_{n \in \mathbb{N}} \mathcal{P}_\varepsilon(f, A_n, d, \psi)$. -/
theorem packingPotCrit_iUnion (f : X → X) (A : ℕ → Set X) (ε : ℝ) (ψ : X → ℝ) :
    packingPotCrit f (⋃ n : ℕ, A n) ε ψ = ⨆ n : ℕ, packingPotCrit f (A n) ε ψ := by
  refine le_antisymm ?_ (iSup_le fun n ↦ packingPotCrit_mono_subset (subset_iUnion A n) ε ψ)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_top_or_lt_top y with rfl | _
  · exact le_top
  obtain ⟨t, ht_gt, ht_lt⟩ := EReal.exists_between_coe_real hy
  have hm0 : ∀ n : ℕ, packingPotMeasure f (A n) ε t ψ = 0 := fun n ↦
    packingPotMeasure_eq_zero_of_gt
      ((le_iSup (fun k ↦ packingPotCrit f (A k) ε ψ) n).trans_lt ht_gt)
  have hunion0 : packingPotMeasure f (⋃ n : ℕ, A n) ε t ψ = 0 :=
    nonpos_iff_eq_zero.mp ((packingPotMeasure_iUnion_le f A ε t ψ).trans_eq (by simp [hm0]))
  have hle : packingPotCrit f (⋃ n : ℕ, A n) ε ψ ≤ (t : EReal) :=
    sInf_le (s := {(s : EReal) | (s : ℝ) (_ : packingPotMeasure f (⋃ n : ℕ, A n) ε s ψ = 0)})
      ⟨t, hunion0, rfl⟩
  exact hle.trans ht_lt.le

/-- Packing upper metric mean dimension with potential
$\overline{\mathrm{mdim}}_M^P(f, Z, d, \psi) =
\limsup_{\varepsilon \to 0^+} \mathcal{P}_\varepsilon(f, Z, d, \psi) / \log(1 / \varepsilon)$. -/
noncomputable def packingUpperMetricMeanDimPot (f : X → X) (Z : Set X) (ψ : X → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ packingPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `packingUpperMetricMeanDimPot`. -/
lemma packingUpperMetricMeanDimPot_def (f : X → X) (Z : Set X) (ψ : X → ℝ) :
    packingUpperMetricMeanDimPot f Z ψ =
      limsup (fun ε : ℝ ↦ packingPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Packing lower metric mean dimension with potential
$\underline{\mathrm{mdim}}_M^P(f, Z, d, \psi) =
\liminf_{\varepsilon \to 0^+} \mathcal{P}_\varepsilon(f, Z, d, \psi) / \log(1 / \varepsilon)$. -/
noncomputable def packingLowerMetricMeanDimPot (f : X → X) (Z : Set X) (ψ : X → ℝ) : EReal :=
  liminf (fun ε : ℝ ↦ packingPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `packingLowerMetricMeanDimPot`. -/
lemma packingLowerMetricMeanDimPot_def (f : X → X) (Z : Set X) (ψ : X → ℝ) :
    packingLowerMetricMeanDimPot f Z ψ =
      liminf (fun ε : ℝ ↦ packingPotCrit f Z ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Subset monotonicity of `packingUpperMetricMeanDimPot`. -/
theorem packingUpperMetricMeanDimPot_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ψ : X → ℝ) : packingUpperMetricMeanDimPot f Z₁ ψ ≤ packingUpperMetricMeanDimPot f Z₂ ψ := by
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_packing hε.1 hε.2).le)
    (packingPotCrit_mono_subset hZ ε ψ)

/-- Subset monotonicity of `packingLowerMetricMeanDimPot`. -/
theorem packingLowerMetricMeanDimPot_mono_subset {f : X → X} {Z₁ Z₂ : Set X} (hZ : Z₁ ⊆ Z₂)
    (ψ : X → ℝ) : packingLowerMetricMeanDimPot f Z₁ ψ ≤ packingLowerMetricMeanDimPot f Z₂ ψ := by
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_packing hε.1 hε.2).le)
    (packingPotCrit_mono_subset hZ ε ψ)

/-- `packingLowerMetricMeanDimPot f Z ψ ≤ packingUpperMetricMeanDimPot f Z ψ` for all `Z` and `ψ`.
-/
theorem packingLowerMetricMeanDimPot_le_packingUpperMetricMeanDimPot (f : X → X) (Z : Set X)
    (ψ : X → ℝ) : packingLowerMetricMeanDimPot f Z ψ ≤ packingUpperMetricMeanDimPot f Z ψ :=
  liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

/-- **Proposition 2.3** (upper constant-shift covariance): adding a real constant `c` to the
potential shifts `packingUpperMetricMeanDimPot` by `(c : EReal)`. -/
theorem packingUpperMetricMeanDimPot_add_const (f : X → X) (Z : Set X) (ψ : X → ℝ) (c : ℝ) :
    packingUpperMetricMeanDimPot f Z (fun x ↦ ψ x + c) =
      packingUpperMetricMeanDimPot f Z ψ + (c : EReal) :=
  limsup_div_log_add_const_packing (fun ε ↦ packingPotCrit f Z ε ψ)
    (fun ε ↦ packingPotCrit f Z ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ packingPotCrit_add_const f Z ε ψ c)

/-- Lower constant-shift covariance: adding a real constant `c` to the potential shifts
`packingLowerMetricMeanDimPot` by `(c : EReal)`. -/
theorem packingLowerMetricMeanDimPot_add_const (f : X → X) (Z : Set X) (ψ : X → ℝ) (c : ℝ) :
    packingLowerMetricMeanDimPot f Z (fun x ↦ ψ x + c) =
      packingLowerMetricMeanDimPot f Z ψ + (c : EReal) :=
  liminf_div_log_add_const_packing (fun ε ↦ packingPotCrit f Z ε ψ)
    (fun ε ↦ packingPotCrit f Z ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ packingPotCrit_add_const f Z ε ψ c)

/-- On the empty set, `bowenUpperMetricMeanDimPot` equals `⊥`. -/
@[simp] theorem bowenUpperMetricMeanDimPot_empty (f : X → X) (ψ : X → ℝ) :
    bowenUpperMetricMeanDimPot f ∅ ψ = ⊥ := by
  rw [bowenUpperMetricMeanDimPot_def]
  have hev : (fun ε : ℝ ↦ bowenPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [bowenPotCrit_empty,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (log_one_div_pos_packing hε.1 hε.2))
        (EReal.coe_ne_top _)]
  rw [limsup_congr hev, limsup_const]

/-- On the empty set, `bowenLowerMetricMeanDimPot` equals `⊥`. -/
@[simp] theorem bowenLowerMetricMeanDimPot_empty (f : X → X) (ψ : X → ℝ) :
    bowenLowerMetricMeanDimPot f ∅ ψ = ⊥ := by
  rw [bowenLowerMetricMeanDimPot_def]
  have hev : (fun ε : ℝ ↦ bowenPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [bowenPotCrit_empty,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (log_one_div_pos_packing hε.1 hε.2))
        (EReal.coe_ne_top _)]
  rw [liminf_congr hev, liminf_const]

/-- On the empty set, `packingUpperMetricMeanDimPot` equals `⊥`. -/
@[simp] theorem packingUpperMetricMeanDimPot_empty (f : X → X) (ψ : X → ℝ) :
    packingUpperMetricMeanDimPot f ∅ ψ = ⊥ := by
  rw [packingUpperMetricMeanDimPot_def]
  have hev : (fun ε : ℝ ↦ packingPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [packingPotCrit_empty,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (log_one_div_pos_packing hε.1 hε.2))
        (EReal.coe_ne_top _)]
  rw [limsup_congr hev, limsup_const]

/-- On the empty set, `packingLowerMetricMeanDimPot` equals `⊥`. -/
@[simp] theorem packingLowerMetricMeanDimPot_empty (f : X → X) (ψ : X → ℝ) :
    packingLowerMetricMeanDimPot f ∅ ψ = ⊥ := by
  rw [packingLowerMetricMeanDimPot_def]
  have hev : (fun ε : ℝ ↦ packingPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [packingPotCrit_empty,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (log_one_div_pos_packing hε.1 hε.2))
        (EReal.coe_ne_top _)]
  rw [liminf_congr hev, liminf_const]

end PackingPotential

/-! ## Section 2: Vitali Bowen-le-Packing Inequalities -/

section VitaliComparison

variable {X : Type*} [PseudoMetricSpace X]

private lemma isOpen_bowenBall_packing {f : X → X} (hf : Continuous f) (n : ℕ) (x : X) (r : ℝ) :
    IsOpen (Dynamics.bowenBall f n x r) := by
  have heq : Dynamics.bowenBall f n x r =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] x) r := by
    ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball

private lemma finite_of_pairwiseDisjoint_bowenClosedBall [CompactSpace X] {f : X → X}
    (hf : Continuous f) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) {A : Set X}
    (hdisj : A.PairwiseDisjoint fun x ↦ Dynamics.bowenClosedBall f N x ε) : A.Finite := by
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Dynamics.bowenBall f N z (ε / 2))
    (fun z ↦ isOpen_bowenBall_packing hf N z (ε / 2))
    (fun z _ ↦ mem_iUnion.mpr ⟨z, by
      rw [Dynamics.mem_bowenBall_iff_bowenDist_lt hN, Dynamics.bowenDist_self]; positivity⟩)
  have hsub : A ⊆ ⋃ z ∈ F, A ∩ Dynamics.bowenBall f N z (ε / 2) := fun x hx ↦ by
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hFcov (mem_univ x))
    exact mem_iUnion₂.mpr ⟨z, hzF, hx, hxz⟩
  refine Finite.subset (F.finite_toSet.biUnion fun z _ ↦ ?_) hsub
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  by_contra hxy
  have hzx : z ∈ Dynamics.bowenClosedBall f N x ε := by
    rw [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_comm]
    exact ((Dynamics.mem_bowenBall_iff_bowenDist_lt hN).mp hx.2).le.trans (by linarith)
  have hzy : z ∈ Dynamics.bowenClosedBall f N y ε := by
    rw [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_comm]
    exact ((Dynamics.mem_bowenBall_iff_bowenDist_lt hN).mp hy.2).le.trans (by linarith)
  exact Set.disjoint_left.mp (hdisj hx.1 hy.1 hxy) hzx hzy

private lemma nonneg_packingPotCrit_of_nonempty {f : X → X} {Z : Set X} (hZ : Z.Nonempty)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    (0 : EReal) ≤ packingPotCrit f Z ε ψ := by
  refine le_sInf ?_
  rintro _ ⟨s, hs0, rfl⟩
  rw [EReal.coe_nonneg]
  by_contra! hs_neg
  have hge1 : (1 : ℝ≥0∞) ≤ packingPotMeasure f Z ε s ψ := by
    refine le_iInf₂ fun C hcov ↦ ?_
    obtain ⟨z₀, hz₀⟩ := hZ
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hz₀)
    refine (le_iInf fun N ↦ ?_).trans (le_tsum (fun i ↦ packingPotLim f (C i) ε s ψ) i₀)
    have hpack : IsDisjointClosedBowenPacking f (C i₀) (N + 1) ε {(z₀, N + 1)} :=
      ⟨countable_singleton _, by simp [hi₀], pairwiseDisjoint_singleton _ _⟩
    have hw1 : (1 : ℝ≥0∞) ≤ potWeight f ε s ψ z₀ (N + 1) := by
      rw [potWeight_def, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have hterm1 : 0 ≤ -s * ((N + 1 : ℕ) : ℝ) :=
        mul_nonneg (neg_nonneg.mpr hs_neg.le) (Nat.cast_nonneg _)
      have hterm2 : 0 ≤ birkhoffSum f ψ (N + 1) z₀ * Real.log (1 / ε) :=
        mul_nonneg (Finset.sum_nonneg fun k _ ↦ hψ _) (log_one_div_pos_packing h0 h1).le
      linarith
    have hsing : (∑' p : ({(z₀, N + 1)} : Set (X × ℕ)), potWeight f ε s ψ p.1.1 p.1.2) =
        potWeight f ε s ψ z₀ (N + 1) := by
      rw [tsum_fintype]; simp
    exact (hw1.trans_eq hsing.symm).trans (le_packingPotPremeasure hpack)
  rw [hs0] at hge1
  exact zero_lt_one.not_ge hge1

private lemma bowenPotPremeasure_three_mul_le_packingPotPremeasure [CompactSpace X] {f : X → X}
    (hf : Continuous f) (W : Set X) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (h0 : 0 < ε)
    (s : ℝ) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    bowenPotPremeasure f W N (3 * ε) s ψ ≤ packingPotPremeasure f W N ε s ψ := by
  let 𝒮 : Set (Set X) :=
    {A : Set X | A ⊆ W ∧ A.PairwiseDisjoint fun x ↦ Dynamics.bowenClosedBall f N x ε}
  obtain ⟨A, hA_max⟩ := zorn_subset 𝒮 fun c hc hchain ↦
    ⟨⋃₀ c, ⟨sUnion_subset fun B hB ↦ (hc hB).1, fun x hx y hy hxy ↦ by
      obtain ⟨Bx, hBx, hxx⟩ := mem_sUnion.mp hx
      obtain ⟨By, hBy, hyy⟩ := mem_sUnion.mp hy
      rcases hchain.total hBx hBy with hsub | hsub
      · exact (hc hBy).2 (hsub hxx) hyy hxy
      · exact (hc hBx).2 hxx (hsub hyy) hxy⟩,
    fun _ hB ↦ subset_sUnion_of_mem hB⟩
  have hAW : A ⊆ W := hA_max.prop.1
  have hA_disj := hA_max.prop.2
  have hA_fin : A.Finite := finite_of_pairwiseDisjoint_bowenClosedBall hf hN h0 hA_disj
  let e : X ↪ X × ℕ := ⟨fun x ↦ (x, N), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  let I : Set (X × ℕ) := e '' A
  have hI_cnt : I.Countable := (hA_fin.image e).countable
  have hI_N : ∀ p ∈ I, N ≤ p.2 := by rintro _ ⟨_, _, rfl⟩; exact le_rfl
  have hI_pack : IsDisjointClosedBowenPacking f W N ε I := by
    refine ⟨hI_cnt, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨hAW hx, le_rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      exact hA_disj hx hy fun hxy ↦ hne (congrArg e hxy)
  have hI_cov : W ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 (3 * ε) := fun w hw ↦ by
    by_cases hwA : w ∈ A
    · refine mem_iUnion₂.mpr ⟨(w, N), ⟨w, hwA, rfl⟩, ?_⟩
      rw [Dynamics.mem_bowenBall_iff_bowenDist_lt hN, Dynamics.bowenDist_self]; linarith
    · have hnot : insert w A ∉ 𝒮 := fun hmem ↦
        hwA (hA_max.le_of_ge hmem (subset_insert w A) (mem_insert w A))
      have hndisj : ¬ (insert w A).PairwiseDisjoint
          (fun x ↦ Dynamics.bowenClosedBall f N x ε) := fun hd ↦
        hnot ⟨insert_subset hw hAW, hd⟩
      rw [pairwiseDisjoint_insert_of_notMem hwA] at hndisj
      push Not at hndisj
      obtain ⟨x, hxA, hnot_disj⟩ := hndisj hA_disj
      obtain ⟨z, hzw, hzx⟩ := Set.not_disjoint_iff.mp hnot_disj
      rw [Dynamics.mem_bowenClosedBall_iff] at hzw hzx
      refine mem_iUnion₂.mpr ⟨(x, N), ⟨x, hxA, rfl⟩, ?_⟩
      rw [Dynamics.mem_bowenBall_iff_bowenDist_lt hN]
      have htri := Dynamics.bowenDist_triangle f N w z x
      rw [Dynamics.bowenDist_comm f N w z] at htri
      linarith
  have hw_le : ∀ p : I, potWeight f (3 * ε) s ψ p.1.1 p.1.2 ≤ potWeight f ε s ψ p.1.1 p.1.2 :=
    fun p ↦ by
      rw [potWeight_def, potWeight_def]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hb_nn : 0 ≤ birkhoffSum f ψ p.1.2 p.1.1 := Finset.sum_nonneg fun k _ ↦ hψ _
      have hlog_le : Real.log (1 / (3 * ε)) ≤ Real.log (1 / ε) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le h0 (by linarith))
      exact add_le_add_right (mul_le_mul_of_nonneg_left hlog_le hb_nn) _
  exact (bowenPotPremeasure_le_tsum hI_cnt hI_N hI_cov).trans
    ((tsum_le_tsum hw_le).trans (le_packingPotPremeasure hI_pack))

private lemma bowenPotMeasure_three_mul_le_packingPotLim [CompactSpace X] {f : X → X}
    (hf : Continuous f) (W : Set X) {ε : ℝ} (h0 : 0 < ε)
    (s : ℝ) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    bowenPotMeasure f W (3 * ε) s ψ ≤ packingPotLim f W ε s ψ := by
  rw [bowenPotMeasure_def, packingPotLim_def]
  refine iSup_le fun M ↦ le_iInf fun K ↦ ?_
  calc bowenPotPremeasure f W (M + 1) (3 * ε) s ψ
      ≤ bowenPotPremeasure f W (max M K + 1) (3 * ε) s ψ :=
        bowenPotPremeasure_monotone f W (3 * ε) s ψ (Nat.add_le_add_right (le_max_left M K) 1)
    _ ≤ packingPotPremeasure f W (max M K + 1) ε s ψ :=
        bowenPotPremeasure_three_mul_le_packingPotPremeasure hf W (Nat.succ_pos _) h0 s hψ
    _ ≤ packingPotPremeasure f W (K + 1) ε s ψ :=
        packingPotPremeasure_antitone f W ε s ψ (Nat.add_le_add_right (le_max_right M K) 1)

/-- Fixed-scale Vitali comparison: for a continuous map `f` on a compact pseudometric space `X`,
non-negative potential `ψ ≥ 0`, and `0 < ε`,
`bowenPotCrit f Z (3 * ε) ψ ≤ packingPotCrit f Z ε ψ`. -/
theorem bowenPotCrit_three_mul_le_packingPotCrit [CompactSpace X] {f : X → X} (hf : Continuous f)
    (Z : Set X) {ε : ℝ} (h0 : 0 < ε) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    bowenPotCrit f Z (3 * ε) ψ ≤ packingPotCrit f Z ε ψ := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_top_or_lt_top y with rfl | _
  · exact le_top
  obtain ⟨s, hs_gt, hs_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨t, hst, ht_lt⟩ := EReal.exists_between_coe_real hs_lt
  have hpm0 : packingPotMeasure f Z ε s ψ = 0 := packingPotMeasure_eq_zero_of_gt hs_gt
  have hpm_lt : packingPotMeasure f Z ε s ψ < 1 := hpm0 ▸ zero_lt_one
  rw [packingPotMeasure_def, iInf_lt_iff] at hpm_lt
  obtain ⟨C, hpm_lt⟩ := hpm_lt
  rw [iInf_lt_iff] at hpm_lt
  obtain ⟨hcov, hsum_lt⟩ := hpm_lt
  have hsum_top : (∑' i : ℕ, packingPotLim f (C i) ε s ψ) < ⊤ :=
    hsum_lt.trans ENNReal.one_lt_top
  have hbm_zero : ∀ i : ℕ, bowenPotMeasure f (C i) (3 * ε) t ψ = 0 := fun i ↦ by
    have hlim_top : packingPotLim f (C i) ε s ψ < ⊤ :=
      (le_tsum (fun j ↦ packingPotLim f (C j) ε s ψ) i).trans_lt hsum_top
    have hbm_top : bowenPotMeasure f (C i) (3 * ε) s ψ < ⊤ :=
      (bowenPotMeasure_three_mul_le_packingPotLim hf (C i) h0 s hψ).trans_lt hlim_top
    exact bowenPotMeasure_eq_zero_of_lt_top (EReal.coe_lt_coe_iff.mp hst) hbm_top
  have hZ_zero : bowenPotMeasure f Z (3 * ε) t ψ = 0 :=
    nonpos_iff_eq_zero.mp <| (bowenPotMeasure_mono_subset hcov (3 * ε) t ψ).trans <|
      (bowenPotMeasure_iUnion_le f C (3 * ε) t ψ).trans_eq (by simp [hbm_zero])
  have hle_t : bowenPotCrit f Z (3 * ε) ψ ≤ (t : EReal) := by
    rw [bowenPotCrit_def]
    exact sInf_le (s := {(r : EReal) | (r : ℝ) (_ : bowenPotMeasure f Z (3 * ε) r ψ = 0)})
      ⟨t, hZ_zero, rfl⟩
  exact hle_t.trans ht_lt.le

/-- **Upper Bowen-le-Packing Inequality** (`[YCZ22, Proposition 3.4]`, `main.tex` lines 395–396):
on any compact pseudometric space `X` with continuous map `f : X → X` and continuous potential
`ψ : X → ℝ`, `bowenUpperMetricMeanDimPot f Z ψ ≤ packingUpperMetricMeanDimPot f Z ψ` for every
subset `Z ⊆ X`. -/
theorem bowenUpperMetricMeanDimPot_le_packingUpperMetricMeanDimPot [CompactSpace X] {f : X → X}
    (hf : Continuous f) (Z : Set X) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenUpperMetricMeanDimPot f Z ψ ≤ packingUpperMetricMeanDimPot f Z ψ := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  · have : Nonempty X := hZ.nonempty
    obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
      have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
      dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn : bowenUpperMetricMeanDimPot f Z ψ' ≤ packingUpperMetricMeanDimPot f Z ψ' := by
      rw [bowenUpperMetricMeanDimPot_def, packingUpperMetricMeanDimPot_def]
      exact limsup_div_log_three_mul_le
        (fun ε ↦ bowenPotCrit f Z ε ψ') (fun ε ↦ packingPotCrit f Z ε ψ')
        (fun ε hε ↦ nonneg_packingPotCrit_of_nonempty hZ hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε hε ↦ bowenPotCrit_three_mul_le_packingPotCrit hf Z hε.1 hψ'_nn)
    rw [hψ_eq, bowenUpperMetricMeanDimPot_add_const, packingUpperMetricMeanDimPot_add_const]
    exact add_le_add_left hnn ((-C : ℝ) : EReal)

/-- **Lower Bowen-le-Packing Inequality**: on any compact pseudometric space `X` with continuous
map `f : X → X` and continuous potential `ψ : X → ℝ`,
`bowenLowerMetricMeanDimPot f Z ψ ≤ packingLowerMetricMeanDimPot f Z ψ` for every subset `Z ⊆ X`.
-/
theorem bowenLowerMetricMeanDimPot_le_packingLowerMetricMeanDimPot [CompactSpace X] {f : X → X}
    (hf : Continuous f) (Z : Set X) {ψ : X → ℝ} (hψ : Continuous ψ) :
    bowenLowerMetricMeanDimPot f Z ψ ≤ packingLowerMetricMeanDimPot f Z ψ := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp
  · have : Nonempty X := hZ.nonempty
    obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
      have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
      dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn : bowenLowerMetricMeanDimPot f Z ψ' ≤ packingLowerMetricMeanDimPot f Z ψ' := by
      rw [bowenLowerMetricMeanDimPot_def, packingLowerMetricMeanDimPot_def]
      exact liminf_div_log_three_mul_le
        (fun ε ↦ bowenPotCrit f Z ε ψ') (fun ε ↦ packingPotCrit f Z ε ψ')
        (fun ε hε ↦ nonneg_packingPotCrit_of_nonempty hZ hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε hε ↦ bowenPotCrit_three_mul_le_packingPotCrit hf Z hε.1 hψ'_nn)
    rw [hψ_eq, bowenLowerMetricMeanDimPot_add_const, packingLowerMetricMeanDimPot_add_const]
    exact add_le_add_left hnn ((-C : ℝ) : EReal)

end VitaliComparison

end Papers.arxiv_2407_15027
