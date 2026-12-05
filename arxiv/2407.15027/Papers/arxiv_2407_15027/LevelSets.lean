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

public import Papers.arxiv_2407_15027.Packing
public import PaperLib.Dynamics.BirkhoffSum.LevelSet

/-!
# Multifractal Level-Set Capacities and Proposition 3.1

This module formalizes under standard Lean axioms the multifractal level-set spanning and separated
capacities with potential (§2.4, Proposition 2.5 / `\label{prop:2.2}`, Equations (2.1)–(2.2)) and
Proposition 3.1 (`\label{prop 3.1}`, upper and lower).

## Main declarations

- `Papers.arxiv_2407_15027.approxLevelSet`, `Papers.arxiv_2407_15027.tailApproxLevelSet`,
  `Papers.arxiv_2407_15027.levelSpanSum`, `Papers.arxiv_2407_15027.levelSepSum`,
  `Papers.arxiv_2407_15027.lambdaScale`, `Papers.arxiv_2407_15027.gammaScale`,
  `Papers.arxiv_2407_15027.gammaUpperScale`,
  `Papers.arxiv_2407_15027.lambdaUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.lambdaLowerMetricMeanDimPot`: level-set auxiliary capacities and upper
  and lower $\Lambda_\varphi$ metric mean dimensions with potential.
- `Papers.arxiv_2407_15027.levelSpanSum_le_levelSepSum`,
  `Papers.arxiv_2407_15027.levelSepSum_le_levelSpanSum_half_mul`,
  `Papers.arxiv_2407_15027.exists_pos_levelSepSum_le_levelSpanSum_half_mul`,
  `Papers.arxiv_2407_15027.lambdaUpperMetricMeanDimPot_eq_limsup_gammaScale`,
  `Papers.arxiv_2407_15027.lambdaLowerMetricMeanDimPot_eq_liminf_gammaScale`: Proposition 2.5 and
  Equation (2.2) (both upper and lower).
- `Papers.arxiv_2407_15027.bowenUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.bowenLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot`:
  Proposition 3.1 (upper and lower).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §2.4, Proposition 2.5 / `\label{prop:2.2}`, Equations (2.1)–(2.2) (`main.tex` lines 308–364).
- §3, Proposition 3.1 / `\label{prop 3.1}` (`main.tex` lines 401–448).

## Formalization Notes

- Display `main.tex` line 325 prints `\logf` (a LaTeX macro typo for `\log\frac{1}{\epsilon}`,
  matching line 326); `lambdaUpperMetricMeanDimPot` divides by `Real.log (1 / ε)`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Topology Bornology ENNReal MeasureTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Private `EReal` and `ENNReal` Order Helpers -/

section PrivateHelpers

private noncomputable def addRealIsoLevel (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private noncomputable def mulPosRealIsoLevel (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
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

private noncomputable def mulPosENNRealIso (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  map_rel_iff' := ENNReal.mul_le_mul_iff_right hc0 hctop

private lemma limsup_add_real_level {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) :=
  ((addRealIsoLevel c).limsup_apply).symm

private lemma liminf_add_real_level {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) :=
  ((addRealIsoLevel c).liminf_apply).symm

private lemma limsup_mul_pos_real_level {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    limsup (fun x ↦ (c : EReal) * u x) l = (c : EReal) * limsup u l :=
  ((mulPosRealIsoLevel c hc).limsup_apply).symm

private lemma liminf_mul_pos_real_level {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    liminf (fun x ↦ (c : EReal) * u x) l = (c : EReal) * liminf u l :=
  ((mulPosRealIsoLevel c hc).liminf_apply).symm

private lemma log_one_div_pos_level {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma ereal_add_div_pos_level (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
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

private lemma limsup_div_log_add_const_level (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_level (M ε) c (log_one_div_pos_level hε.1 hε.2)]
  rw [limsup_congr hev, limsup_add_real_level]

private lemma liminf_div_log_add_const_level (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_level (M ε) c (log_one_div_pos_level hε.1 hε.2)]
  rw [liminf_congr hev, liminf_add_real_level]

private lemma map_mul_nhdsGT_zero_level {k : ℝ} (hk : 0 < k) :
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

private lemma limsup_comp_mul_nhdsGT_zero_level {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    limsup (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = limsup u (𝓝[>] 0) := by
  calc limsup (u ∘ fun ε : ℝ ↦ k * ε) (𝓝[>] 0)
      = limsup u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) := by
        simp only [Filter.limsup, Filter.map_map]
    _ = limsup u (𝓝[>] 0) := by rw [map_mul_nhdsGT_zero_level hk]

private lemma liminf_comp_mul_nhdsGT_zero_level {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    liminf (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = liminf u (𝓝[>] 0) := by
  calc liminf (u ∘ fun ε : ℝ ↦ k * ε) (𝓝[>] 0)
      = liminf u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) := by
        simp only [Filter.liminf, Filter.map_map]
    _ = liminf u (𝓝[>] 0) := by rw [map_mul_nhdsGT_zero_level hk]

private lemma ereal_div_le_mul_div_pos_level {a : EReal} (ha : 0 ≤ a) {d₁ d₂ c : ℝ}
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

private lemma log_ratio_mul_le_of_gt_one {k δ ε : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hε0 : 0 < ε)
    (hkε : k * ε < Real.exp (-(1 + 1 / δ) * Real.log k)) :
    Real.log (1 / ε) ≤ (1 + δ) * Real.log (1 / (k * ε)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hlogk_pos : 0 < Real.log k := Real.log_pos hk
  have hpos_δlog : 0 < δ * Real.log k := mul_pos hδ hlogk_pos
  have hlog_gt : (1 + 1 / δ) * Real.log k < Real.log (1 / (k * ε)) := by
    have h1 := Real.log_lt_log (mul_pos hk0 hε0) hkε
    rw [Real.log_exp] at h1
    rw [one_div (k * ε), Real.log_inv]
    linarith
  have hlog_id : Real.log (1 / ε) = Real.log (1 / (k * ε)) + Real.log k := by
    rw [one_div ε, one_div (k * ε), Real.log_inv, Real.log_inv,
      Real.log_mul hk0.ne' hε0.ne', neg_add]
    ring
  have hmul_δ : Real.log k < δ * Real.log (1 / (k * ε)) := by
    have := mul_lt_mul_of_pos_left hlog_gt hδ
    have hsimpl : δ * ((1 + 1 / δ) * Real.log k) = δ * Real.log k + Real.log k := by
      field_simp [hδ.ne']
    linarith
  linarith

private lemma limsup_div_log_mul_le_of_gt_one {k : ℝ} (hk : 1 < k) (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / k), 0 ≤ B ε)
    (herr : ℝ → ℝ) (herr_lim : Tendsto herr (𝓝[>] 0) (𝓝 0))
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / k),
      A (k * ε) ≤ B ε + ((herr ε * Real.log (1 / (k * ε)) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_lt1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [← limsup_comp_mul_nhdsGT_zero_level hk0]
  set L : EReal := limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) with hL_def
  have hRHS_nn : 0 ≤ L := by
    rw [hL_def, ← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hk0)] with ε hε
    have hd := log_one_div_pos_level hε.1 (hε.2.trans h1k_lt1)
    exact EReal.div_nonneg (hB_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      limsup (fun ε : ℝ ↦ A (k * ε) / (Real.log (1 / (k * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L +
          ((1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / k) (Real.exp (-(1 + 1 / δ) * Real.log k) / k)
    have hη_pos : 0 < η := lt_min (one_div_pos.mpr hk0) (div_pos (Real.exp_pos _) hk0)
    have herr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), herr ε ≤ δ := by
      have hball := (Metric.tendsto_nhds.mp herr_lim) δ hδ
      filter_upwards [hball] with ε hε
      rw [Real.dist_eq, sub_zero] at hε
      exact (le_abs_self _).trans hε.le
    rw [hL_def, ← limsup_mul_pos_real_level (c := 1 + δ) (by positivity), ← limsup_add_real_level]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos, herr_ev] with ε hε herr_le
    have hεk : ε ∈ Ioo (0 : ℝ) (1 / k) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hkε_lt_1 : k * ε < 1 := (lt_div_iff₀' hk0).mp (by simpa [one_div] using hεk.2)
    have hε_lt_1 : ε < 1 := hεk.2.trans h1k_lt1
    have hd₁ : 0 < Real.log (1 / (k * ε)) := log_one_div_pos_level (mul_pos hk0 hε.1) hkε_lt_1
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_level hε.1 hε_lt_1
    have hle1 : A (k * ε) / (Real.log (1 / (k * ε)) : EReal) ≤
        B ε / (Real.log (1 / (k * ε)) : EReal) + (herr ε : EReal) := by
      refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hεk)).trans_eq
        ?_
      exact ereal_add_div_pos_level (B ε) (herr ε) hd₁
    have hkε_exp : k * ε < Real.exp (-(1 + 1 / δ) * Real.log k) :=
      (lt_div_iff₀' hk0).mp (hε.2.trans_le (min_le_right _ _))
    have hle2 : B ε / (Real.log (1 / (k * ε)) : EReal) ≤
        ((1 + δ : ℝ) : EReal) * (B ε / (Real.log (1 / ε) : EReal)) :=
      ereal_div_le_mul_div_pos_level (hB_nn ε hεk) hd₁ hd₂ (by positivity)
        (log_ratio_mul_le_of_gt_one hk hδ hε.1 hkε_exp)
    exact hle1.trans (add_le_add hle2 (EReal.coe_le_coe_iff.mpr herr_le))
  rcases eq_top_or_lt_top L with htop | hfin
  · rw [htop]; exact le_top
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, L = r := by
      cases hL : L with
      | top => exact (hfin.ne hL).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le hRHS_nn).ne' hL).elim
      | coe r => exact ⟨r, rfl⟩
    rw [hr] at hstep ⊢
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * r + 1 / ((m : ℝ) + 1))
        atTop (𝓝 r) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul
        (tendsto_const_nhds (x := r))).add h0
    have hcoe : Tendsto (fun m : ℕ ↦
        (((1 + 1 / ((m : ℝ) + 1)) : ℝ) : EReal) * (r : EReal) +
          ((1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
      ((continuous_coe_real_ereal.tendsto r).comp hlim).congr fun _ ↦ by
        simp only [Function.comp_apply, EReal.coe_add, EReal.coe_mul]
    exact ge_of_tendsto hcoe (Eventually.of_forall hstep)

private lemma liminf_div_log_mul_le_of_gt_one {k : ℝ} (hk : 1 < k) (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / k), 0 ≤ B ε)
    (herr : ℝ → ℝ) (herr_lim : Tendsto herr (𝓝[>] 0) (𝓝 0))
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / k),
      A (k * ε) ≤ B ε + ((herr ε * Real.log (1 / (k * ε)) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_lt1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [← liminf_comp_mul_nhdsGT_zero_level hk0]
  set L : EReal := liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) with hL_def
  have hRHS_nn : 0 ≤ L := by
    rw [hL_def, ← liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hk0)] with ε hε
    have hd := log_one_div_pos_level hε.1 (hε.2.trans h1k_lt1)
    exact EReal.div_nonneg (hB_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      liminf (fun ε : ℝ ↦ A (k * ε) / (Real.log (1 / (k * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L +
          ((1 / ((m : ℝ) + 1) : ℝ) : EReal) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / k) (Real.exp (-(1 + 1 / δ) * Real.log k) / k)
    have hη_pos : 0 < η := lt_min (one_div_pos.mpr hk0) (div_pos (Real.exp_pos _) hk0)
    have herr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), herr ε ≤ δ := by
      have hball := (Metric.tendsto_nhds.mp herr_lim) δ hδ
      filter_upwards [hball] with ε hε
      rw [Real.dist_eq, sub_zero] at hε
      exact (le_abs_self _).trans hε.le
    rw [hL_def, ← liminf_mul_pos_real_level (c := 1 + δ) (by positivity), ← liminf_add_real_level]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos, herr_ev] with ε hε herr_le
    have hεk : ε ∈ Ioo (0 : ℝ) (1 / k) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hkε_lt_1 : k * ε < 1 := (lt_div_iff₀' hk0).mp (by simpa [one_div] using hεk.2)
    have hε_lt_1 : ε < 1 := hεk.2.trans h1k_lt1
    have hd₁ : 0 < Real.log (1 / (k * ε)) := log_one_div_pos_level (mul_pos hk0 hε.1) hkε_lt_1
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_level hε.1 hε_lt_1
    have hle1 : A (k * ε) / (Real.log (1 / (k * ε)) : EReal) ≤
        B ε / (Real.log (1 / (k * ε)) : EReal) + (herr ε : EReal) := by
      refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hεk)).trans_eq
        ?_
      exact ereal_add_div_pos_level (B ε) (herr ε) hd₁
    have hkε_exp : k * ε < Real.exp (-(1 + 1 / δ) * Real.log k) :=
      (lt_div_iff₀' hk0).mp (hε.2.trans_le (min_le_right _ _))
    have hle2 : B ε / (Real.log (1 / (k * ε)) : EReal) ≤
        ((1 + δ : ℝ) : EReal) * (B ε / (Real.log (1 / ε) : EReal)) :=
      ereal_div_le_mul_div_pos_level (hB_nn ε hεk) hd₁ hd₂ (by positivity)
        (log_ratio_mul_le_of_gt_one hk hδ hε.1 hkε_exp)
    exact hle1.trans (add_le_add hle2 (EReal.coe_le_coe_iff.mpr herr_le))
  rcases eq_top_or_lt_top L with htop | hfin
  · rw [htop]; exact le_top
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, L = r := by
      cases hL : L with
      | top => exact (hfin.ne hL).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le hRHS_nn).ne' hL).elim
      | coe r => exact ⟨r, rfl⟩
    rw [hr] at hstep ⊢
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * r + 1 / ((m : ℝ) + 1))
        atTop (𝓝 r) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul
        (tendsto_const_nhds (x := r))).add h0
    have hcoe : Tendsto (fun m : ℕ ↦
        (((1 + 1 / ((m : ℝ) + 1)) : ℝ) : EReal) * (r : EReal) +
          ((1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
      ((continuous_coe_real_ereal.tendsto r).comp hlim).congr fun _ ↦ by
        simp only [Function.comp_apply, EReal.coe_add, EReal.coe_mul]
    exact ge_of_tendsto hcoe (Eventually.of_forall hstep)

end PrivateHelpers

/-! ## Section 1: Multifractal Level-Set Spanning and Separated Capacities (§2.4) -/

section ApproxLevelSets

variable {X : Type*}

/-- Finite-time approximate Birkhoff level set
$P(\alpha, \delta, n) = \{x \in X : |\frac{1}{n} \sum_{j=0}^{n-1} \varphi(f^j x) - \alpha| <
\delta\}$. -/
def approxLevelSet (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) : Set X :=
  {x : X | |birkhoffAverage ℝ f φ n x - α| < δ}

/-- Definitional unfolding of `approxLevelSet`. -/
lemma approxLevelSet_def (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) :
    approxLevelSet f φ α δ n = {x : X | |birkhoffAverage ℝ f φ n x - α| < δ} := by rfl

/-- Membership characterization for `approxLevelSet`. -/
@[simp] theorem mem_approxLevelSet {f : X → X} {φ : X → ℝ} {α δ : ℝ} {n : ℕ} {x : X} :
    x ∈ approxLevelSet f φ α δ n ↔ |birkhoffAverage ℝ f φ n x - α| < δ := Iff.rfl

/-- Monotonicity of `approxLevelSet` in the tolerance `δ`. -/
theorem approxLevelSet_mono_delta (f : X → X) (φ : X → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (n : ℕ) : approxLevelSet f φ α δ₁ n ⊆ approxLevelSet f φ α δ₂ n :=
  fun _ hx ↦ lt_of_lt_of_le hx hδ

/-- Tail intersection of approximate level sets
$G(\alpha, \delta, k) = \bigcap_{n \ge k + 1} P(\alpha, \delta, n)$. -/
def tailApproxLevelSet (f : X → X) (φ : X → ℝ) (α δ : ℝ) (k : ℕ) : Set X :=
  ⋂ (n : ℕ) (_ : k + 1 ≤ n), approxLevelSet f φ α δ n

/-- Definitional unfolding of `tailApproxLevelSet`. -/
lemma tailApproxLevelSet_def (f : X → X) (φ : X → ℝ) (α δ : ℝ) (k : ℕ) :
    tailApproxLevelSet f φ α δ k = ⋂ (n : ℕ) (_ : k + 1 ≤ n), approxLevelSet f φ α δ n := by rfl

/-- Every point of `birkhoffLevelSet f φ α` belongs to `⋃ k : ℕ, tailApproxLevelSet f φ α δ k`
for any `δ > 0`. -/
theorem birkhoffLevelSet_subset_iUnion_tailApproxLevelSet (f : X → X) (φ : X → ℝ) (α : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    birkhoffLevelSet f φ α ⊆ ⋃ k : ℕ, tailApproxLevelSet f φ α δ k := fun x hx ↦ by
  rw [mem_birkhoffLevelSet, Metric.tendsto_atTop] at hx
  obtain ⟨K, hK⟩ := hx δ hδ
  refine mem_iUnion.mpr ⟨K, mem_iInter₂.mpr fun n hn ↦ ?_⟩
  simpa [approxLevelSet_def, Real.dist_eq] using hK n (by omega)

private lemma potWeight_zero_add_const (f : X → X) (ε : ℝ) (ψ : X → ℝ) (c : ℝ) (x : X) (n : ℕ) :
    potWeight f ε 0 (fun y ↦ ψ y + c) x n =
      ENNReal.ofReal (Real.exp ((c * Real.log (1 / ε)) * (n : ℝ))) * potWeight f ε 0 ψ x n := by
  rw [potWeight_add_const, potWeight_mul_factor f ε 0 (0 - c * Real.log (1 / ε)) ψ x n]
  simp

end ApproxLevelSets

section LevelSetCapacities

variable {X : Type*} [PseudoMetricSpace X]

/-- Potential-weighted spanning sum $N(\alpha, \delta, n, \varepsilon, \psi)$ on
`approxLevelSet f φ α δ n`. -/
noncomputable def levelSpanSum (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ)
    (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨅ (F : Finset X) (_ : Dynamics.IsMetricSpanning f (approxLevelSet f φ α δ n) n ε F),
    ∑ x ∈ F, potWeight f ε 0 ψ x n

/-- Definitional unfolding of `levelSpanSum`. -/
lemma levelSpanSum_def (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    levelSpanSum f φ α δ n ε ψ =
      ⨅ (F : Finset X) (_ : Dynamics.IsMetricSpanning f (approxLevelSet f φ α δ n) n ε F),
        ∑ x ∈ F, potWeight f ε 0 ψ x n := by rfl

/-- Potential-weighted separated sum $M(\alpha, \delta, n, \varepsilon, \psi)$ on
`approxLevelSet f φ α δ n`. -/
noncomputable def levelSepSum (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ)
    (ψ : X → ℝ) : ℝ≥0∞ :=
  ⨆ (E : Finset X) (_ : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε E),
    ∑ x ∈ E, potWeight f ε 0 ψ x n

/-- Definitional unfolding of `levelSepSum`. -/
lemma levelSepSum_def (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    levelSepSum f φ α δ n ε ψ =
      ⨆ (E : Finset X) (_ : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε E),
        ∑ x ∈ E, potWeight f ε 0 ψ x n := by rfl

/-- Upper bound on `levelSpanSum` from any finite `(n, ε)`-spanning set. -/
theorem levelSpanSum_le_sum {f : X → X} {φ : X → ℝ} {α δ : ℝ} {n : ℕ} {ε : ℝ} {ψ : X → ℝ}
    {F : Finset X} (hF : Dynamics.IsMetricSpanning f (approxLevelSet f φ α δ n) n ε F) :
    levelSpanSum f φ α δ n ε ψ ≤ ∑ x ∈ F, potWeight f ε 0 ψ x n :=
  iInf₂_le F hF

/-- Lower bound on `levelSepSum` from any finite `(n, ε)`-separated set. -/
theorem le_levelSepSum {f : X → X} {φ : X → ℝ} {α δ : ℝ} {n : ℕ} {ε : ℝ} {ψ : X → ℝ}
    {E : Finset X} (hE : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε E) :
    (∑ x ∈ E, potWeight f ε 0 ψ x n) ≤ levelSepSum f φ α δ n ε ψ :=
  le_iSup₂ (f := fun (S : Finset X)
    (_ : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε S) ↦
    ∑ x ∈ S, potWeight f ε 0 ψ x n) E hE

/-- Monotonicity of `levelSpanSum` in `δ`. -/
theorem levelSpanSum_mono_delta (f : X → X) (φ : X → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (n : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    levelSpanSum f φ α δ₁ n ε ψ ≤ levelSpanSum f φ α δ₂ n ε ψ :=
  iInf_mono fun _ ↦ iInf_mono' fun hF ↦
    ⟨Dynamics.isMetricSpanning_iff.mpr fun y hy ↦
      Dynamics.isMetricSpanning_iff.mp hF y (approxLevelSet_mono_delta f φ α hδ n hy), le_rfl⟩

/-- Monotonicity of `levelSepSum` in `δ`. -/
theorem levelSepSum_mono_delta (f : X → X) (φ : X → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂)
    (n : ℕ) (ε : ℝ) (ψ : X → ℝ) :
    levelSepSum f φ α δ₁ n ε ψ ≤ levelSepSum f φ α δ₂ n ε ψ :=
  iSup₂_mono' fun E hE ↦
    ⟨E, ⟨Dynamics.isMetricSeparated_iff.mpr
      ⟨(Dynamics.isMetricSeparated_iff.mp hE).1.trans (approxLevelSet_mono_delta f φ α hδ n),
        (Dynamics.isMetricSeparated_iff.mp hE).2⟩, le_rfl⟩⟩

/-- Constant-shift identity for `levelSpanSum`. -/
theorem levelSpanSum_add_const (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    levelSpanSum f φ α δ n ε (fun x ↦ ψ x + c) =
      ENNReal.ofReal (Real.exp ((c * Real.log (1 / ε)) * (n : ℝ))) *
        levelSpanSum f φ α δ n ε ψ := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((c * Real.log (1 / ε)) * (n : ℝ)))
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  let iso := mulPosENNRealIso a ha0 hatop
  change levelSpanSum f φ α δ n ε (fun x ↦ ψ x + c) = iso (levelSpanSum f φ α δ n ε ψ)
  rw [levelSpanSum_def, levelSpanSum_def, iso.map_iInf]
  congr 1 with F
  rw [iso.map_iInf]
  congr 1 with _
  change (∑ x ∈ F, potWeight f ε 0 (fun y ↦ ψ y + c) x n) = a * ∑ x ∈ F, potWeight f ε 0 ψ x n
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ potWeight_zero_add_const f ε ψ c x n

/-- Constant-shift identity for `levelSepSum`. -/
theorem levelSepSum_add_const (f : X → X) (φ : X → ℝ) (α δ : ℝ) (n : ℕ) (ε : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    levelSepSum f φ α δ n ε (fun x ↦ ψ x + c) =
      ENNReal.ofReal (Real.exp ((c * Real.log (1 / ε)) * (n : ℝ))) *
        levelSepSum f φ α δ n ε ψ := by
  rw [levelSepSum_def, levelSepSum_def, ENNReal.mul_iSup]
  congr 1 with E
  rw [ENNReal.mul_iSup]
  congr 1 with _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ potWeight_zero_add_const f ε ψ c x n

private lemma isOpen_bowenBall_level {f : X → X} (hf : Continuous f) (n : ℕ) (x : X) (r : ℝ) :
    IsOpen (Dynamics.bowenBall f n x r) := by
  have heq : Dynamics.bowenBall f n x r =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] x) r := by
    ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball

private lemma exists_finset_spanning_univ [CompactSpace X] {f : X → X} (hf : Continuous f)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset X, Dynamics.IsMetricSpanning f Set.univ n ε F := by
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Dynamics.bowenBall f n z ε)
    (fun z ↦ isOpen_bowenBall_level hf n z ε)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, by rw [Dynamics.mem_bowenBall_iff]; intro _ _; simpa using hε⟩)
  refine ⟨F, Dynamics.isMetricSpanning_iff.mpr fun y hy ↦ ?_⟩
  obtain ⟨z, hzF, hyz⟩ := mem_iUnion₂.mp (hFcov hy)
  exact ⟨z, hzF, hyz⟩

private lemma card_le_of_isMetricSeparated [CompactSpace X] {f : X → X} (hf : Continuous f)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ E : Finset X, Dynamics.IsMetricSeparated f Set.univ n ε E → E.card ≤ M := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun E hE ↦ Dynamics.card_le_one_of_isMetricSeparated_zero hE⟩
  · obtain ⟨F, hF⟩ := exists_finset_spanning_univ hf n (half_pos hε)
    refine ⟨F.card, fun E hE ↦ ?_⟩
    have hmap : ∀ x ∈ E, ∃ z ∈ F, x ∈ Dynamics.bowenBall f n z (ε / 2) := fun x _ ↦
      Dynamics.isMetricSpanning_iff.mp hF x (mem_univ x)
    choose g hgF hgx using hmap
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ E then g x hx else x)
      (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · simp only [Finset.mem_coe] at hx ⊢
      rw [dite_eq_left hx]
      exact hgF x hx
    · simp only [Finset.mem_coe] at hx hy
      dsimp only at hxy
      rw [dite_eq_left hx, dite_eq_left hy] at hxy
      by_contra hne
      have hsep := (Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE |>.2 hx hy hne
      have h1 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hgx x hx)
      have h2 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hgx y hy)
      rw [hxy] at h1
      have htri := Dynamics.bowenDist_triangle f n x (g y hy) y
      rw [Dynamics.bowenDist_comm f n (g y hy) y] at htri
      linarith

/-- **Proposition 2.5, first inequality** (`\label{prop:2.2}`, `main.tex` line 331):
on a compact pseudometric space with continuous `f : X → X` and `0 < ε`,
`levelSpanSum f φ α δ n ε ψ ≤ levelSepSum f φ α δ n ε ψ`. -/
theorem levelSpanSum_le_levelSepSum [CompactSpace X] {f : X → X} (hf : Continuous f)
    (φ : X → ℝ) (α δ : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (ψ : X → ℝ) :
    levelSpanSum f φ α δ n ε ψ ≤ levelSepSum f φ α δ n ε ψ := by
  classical
  let P := approxLevelSet f φ α δ n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases P.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · have hsp : Dynamics.IsMetricSpanning f P 0 ε (∅ : Finset X) := by
        rw [Dynamics.isMetricSpanning_iff]; intro y hy; rw [hemp] at hy; exact hy.elim
      exact (levelSpanSum_le_sum hsp).trans (by simp)
    · have hsp : Dynamics.IsMetricSpanning f P 0 ε ({x₀} : Finset X) := by
        rw [Dynamics.isMetricSpanning_iff]; intro y _; exact ⟨x₀, by simp, by simp⟩
      have hsep : Dynamics.IsMetricSeparated f P 0 ε ({x₀} : Finset X) := by
        rw [Dynamics.isMetricSeparated_iff]; simp [hx₀]
      exact (levelSpanSum_le_sum hsp).trans (le_levelSepSum hsep)
  · obtain ⟨M, hM⟩ := card_le_of_isMetricSeparated hf n hε
    let S : Set ℕ := {k : ℕ | ∃ E : Finset X, Dynamics.IsMetricSeparated f P n ε E ∧ E.card = k}
    have hS_ne : S.Nonempty :=
      ⟨0, ∅, Dynamics.isMetricSeparated_iff.mpr ⟨by simp, by simp⟩, rfl⟩
    have hS_bdd : BddAbove S := ⟨M, by
      rintro _ ⟨E, hE, rfl⟩
      exact hM E (Dynamics.isMetricSeparated_iff.mpr
        ⟨subset_univ _, (Dynamics.isMetricSeparated_iff.mp hE).2⟩)⟩
    obtain ⟨E, hE_sep, hE_card⟩ : ∃ E : Finset X,
        Dynamics.IsMetricSeparated f P n ε E ∧ E.card = sSup S :=
      Nat.sSup_mem hS_ne hS_bdd
    have hE_span : Dynamics.IsMetricSpanning f P n ε E := by
      rw [Dynamics.isMetricSpanning_iff]
      intro y hy
      by_cases hyE : y ∈ E
      · refine ⟨y, hyE, ?_⟩
        rw [Dynamics.mem_bowenBall_iff_bowenDist_lt hn, Dynamics.bowenDist_self]
        exact hε
      · by_contra! hfar
        have hins_sep : Dynamics.IsMetricSeparated f P n ε ((insert y E : Finset X) : Set X) := by
          rw [Dynamics.isMetricSeparated_iff_bowenDist hn]
          have hbase := (Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE_sep
          refine ⟨by simpa [Finset.coe_insert, insert_subset_iff] using ⟨hy, hbase.1⟩, ?_⟩
          rw [Finset.coe_insert, Set.pairwise_insert]
          refine ⟨hbase.2, fun z hz _ ↦ ?_⟩
          have hge_zy : ε ≤ Dynamics.bowenDist f n z y := by
            by_contra! hlt
            rw [Dynamics.bowenDist_comm] at hlt
            exact hfar z hz ((Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mpr hlt)
          exact ⟨by rwa [Dynamics.bowenDist_comm], hge_zy⟩
        have hmem_ins : (insert y E).card ∈ S := ⟨insert y E, hins_sep, rfl⟩
        have hle_sup := le_csSup hS_bdd hmem_ins
        rw [Finset.card_insert_of_notMem hyE, hE_card] at hle_sup
        omega
    exact (levelSpanSum_le_sum hE_span).trans (le_levelSepSum hE_sep)

/-- **Proposition 2.5, sharp explicit second inequality** (`main.tex` line 351):
for a continuous potential `ψ : X → ℝ` with `∀ x, |ψ x| ≤ B` on a compact pseudometric space `X`
and `0 < ε < 1`,
`levelSepSum f φ α δ n ε ψ ≤ exp(n * (B * log 2 + potentialOsc ψ (ε / 2) * log (1 / ε))) *
  levelSpanSum f φ α δ n (ε / 2) ψ`. -/
theorem levelSepSum_le_levelSpanSum_half_mul [CompactSpace X] (f : X → X) (φ : X → ℝ)
    (α δ : ℝ) (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {ψ : X → ℝ} (hψ : Continuous ψ)
    {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    levelSepSum f φ α δ n ε ψ ≤
      ENNReal.ofReal (Real.exp
        ((n : ℝ) * (B * Real.log 2 + potentialOsc ψ (ε / 2) * Real.log (1 / ε)))) *
        levelSpanSum f φ α δ n (ε / 2) ψ := by
  classical
  let C : ℝ := B * Real.log 2 + potentialOsc ψ (ε / 2) * Real.log (1 / ε)
  let factor : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * C))
  have hf0 : factor ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hftop : factor ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff hf0 hftop]
  refine le_iInf₂ fun F hF ↦ ?_
  rw [ENNReal.div_le_iff hf0 hftop, mul_comm]
  refine iSup₂_le fun E hE ↦ ?_
  have hE_sub := (Dynamics.isMetricSeparated_iff.mp hE).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hcard : E.card ≤ 1 := Dynamics.card_le_one_of_isMetricSeparated_zero hE
      have huniq := Finset.card_le_one.mp hcard
      have hE_eq : E = {x₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y hy ↦ huniq y hy x₀ hx₀⟩
      obtain ⟨y₀, hy₀, _⟩ := Dynamics.isMetricSpanning_iff.mp hF x₀ (hE_sub hx₀)
      have hF_ge : (1 : ℝ≥0∞) ≤ ∑ y ∈ F, potWeight f (ε / 2) 0 ψ y 0 :=
        (le_of_eq (by simp [potWeight_def, birkhoffSum])).trans
          (Finset.single_le_sum (fun _ _ ↦ bot_le) hy₀)
      have hE_eq1 : (∑ x ∈ E, potWeight f ε 0 ψ x 0) = 1 := by
        simp [hE_eq, potWeight_def, birkhoffSum]
      have hfac1 : factor = 1 := by simp [factor]
      rw [hE_eq1, hfac1, one_mul]; exact hF_ge
  · have hmap : ∀ x ∈ E, ∃ y ∈ F, x ∈ Dynamics.bowenBall f n y (ε / 2) := fun x hx ↦
      Dynamics.isMetricSpanning_iff.mp hF x (hE_sub hx)
    choose Φ hΦF hΦ_ball using hmap
    let g : X → X := fun x ↦ if hx : x ∈ E then Φ x hx else x
    have hg_eq : ∀ {x : X} (hx : x ∈ E), g x = Φ x hx := fun {x} hx ↦
      dite_eq_left hx
    have hg_inj : Set.InjOn g E := fun x₁ hx₁ x₂ hx₂ h12 ↦ by
      simp only [Finset.mem_coe] at hx₁ hx₂
      rw [hg_eq hx₁, hg_eq hx₂] at h12
      by_contra hne
      have hsep := (Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE |>.2 hx₁ hx₂ hne
      have hb1 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hΦ_ball x₁ hx₁)
      have hb2 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hΦ_ball x₂ hx₂)
      rw [h12] at hb1
      have htri := Dynamics.bowenDist_triangle f n x₁ (Φ x₂ hx₂) x₂
      rw [Dynamics.bowenDist_comm f n (Φ x₂ hx₂) x₂] at htri
      linarith
    have hg_sub : E.image g ⊆ F := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [hg_eq hx]; exact hΦF x hx
    have hlog_pos : 0 < Real.log (1 / ε) := log_one_div_pos_level h0 h1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_half : Real.log (1 / (ε / 2)) = Real.log (1 / ε) + Real.log 2 := by
      rw [one_div (ε / 2), inv_div, div_eq_mul_inv, Real.log_mul two_pos.ne' (inv_ne_zero h0.ne'),
        ← one_div, add_comm]
    have hterm : ∀ x ∈ E, potWeight f ε 0 ψ x n ≤ factor * potWeight f (ε / 2) 0 ψ (g x) n := by
      intro x hx
      rw [hg_eq hx, potWeight_def, potWeight_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hosc : birkhoffSum f ψ n x - birkhoffSum f ψ n (Φ x hx) ≤
          (n : ℝ) * potentialOsc ψ (ε / 2) :=
        (le_abs_self _).trans (abs_birkhoffSum_sub_le_potentialOsc hψ (hΦ_ball x hx))
      have hbirk_abs : -(n : ℝ) * B ≤ birkhoffSum f ψ n (Φ x hx) := by
        have habs : |birkhoffSum f ψ n (Φ x hx)| ≤ (n : ℝ) * B := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact (Finset.sum_le_sum fun k _ ↦ hB (f^[k] (Φ x hx))).trans_eq (by simp)
        linarith [neg_abs_le (birkhoffSum f ψ n (Φ x hx))]
      have hmul1 := mul_le_mul_of_nonneg_right hosc hlog_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right hbirk_abs hlog2_pos.le
      rw [hlog_half]
      dsimp only [C]
      linarith
    calc ∑ x ∈ E, potWeight f ε 0 ψ x n
        ≤ ∑ x ∈ E, factor * potWeight f (ε / 2) 0 ψ (g x) n := Finset.sum_le_sum hterm
      _ = factor * ∑ x ∈ E, potWeight f (ε / 2) 0 ψ (g x) n := (Finset.mul_sum _ _ _).symm
      _ = factor * ∑ y ∈ E.image g, potWeight f (ε / 2) 0 ψ y n := by
          rw [Finset.sum_image hg_inj]
      _ ≤ factor * ∑ y ∈ F, potWeight f (ε / 2) 0 ψ y n :=
          mul_le_mul_right (Finset.sum_le_sum_of_subset hg_sub) _

/-- **Proposition 2.5** (`\label{prop:2.2}`, existential form matching `main.tex` lines 330–331):
for `0 < ε < 1` and continuous `f, ψ` on a compact pseudometric space `X`, there exists `C > 0`
such that for all `α, δ : ℝ` and `n : ℕ`,
`levelSpanSum f φ α δ n ε ψ ≤ levelSepSum f φ α δ n ε ψ` and
`levelSepSum f φ α δ n ε ψ ≤ levelSpanSum f φ α δ n (ε / 2) ψ * exp(C * n)`. -/
theorem exists_pos_levelSepSum_le_levelSpanSum_half_mul [CompactSpace X] {f : X → X}
    (hf : Continuous f) (φ : X → ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {ψ : X → ℝ}
    (hψ : Continuous ψ) :
    ∃ C > 0, ∀ (α δ : ℝ) (n : ℕ),
      levelSpanSum f φ α δ n ε ψ ≤ levelSepSum f φ α δ n ε ψ ∧
      levelSepSum f φ α δ n ε ψ ≤
        levelSpanSum f φ α δ n (ε / 2) ψ * ENNReal.ofReal (Real.exp (C * (n : ℝ))) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ x : X, |ψ x| ≤ B := fun x ↦ by
    have hx : |ψ x| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ (ψ x) ⟨x, mem_univ x, rfl⟩
    exact hx.trans (le_max_left _ _)
  let C₀ : ℝ := B * Real.log 2 + potentialOsc ψ (ε / 2) * Real.log (1 / ε)
  have hC₀_nn : 0 ≤ C₀ := add_nonneg
    (mul_nonneg hB_nn (Real.log_nonneg (by norm_num)))
    (mul_nonneg (potentialOsc_nonneg _ _) (log_one_div_pos_level h0 h1).le)
  refine ⟨C₀ + 1, by linarith, fun α δ n ↦ ⟨levelSpanSum_le_levelSepSum hf φ α δ n h0 ψ, ?_⟩⟩
  rw [mul_comm]
  refine (levelSepSum_le_levelSpanSum_half_mul f φ α δ n h0 h1 hψ hB).trans ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
  have hn_nn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

/-- Non-negative-potential refinement of Proposition 2.5: when `∀ x, 0 ≤ ψ x` and `0 < ε < 1`,
`levelSepSum f φ α δ n ε ψ ≤ exp(n * potentialOsc ψ (ε / 2) * log (1 / ε)) *
  levelSpanSum f φ α δ n (ε / 2) ψ` with zero `‖ψ‖ log 2` term. -/
theorem levelSepSum_le_levelSpanSum_half_mul_of_nonneg [CompactSpace X] (f : X → X) (φ : X → ℝ)
    (α δ : ℝ) (n : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {ψ : X → ℝ} (hψ : Continuous ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) :
    levelSepSum f φ α δ n ε ψ ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (potentialOsc ψ (ε / 2) * Real.log (1 / ε)))) *
        levelSpanSum f φ α δ n (ε / 2) ψ := by
  classical
  let C : ℝ := potentialOsc ψ (ε / 2) * Real.log (1 / ε)
  let factor : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((n : ℝ) * C))
  have hf0 : factor ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hftop : factor ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff hf0 hftop]
  refine le_iInf₂ fun F hF ↦ ?_
  rw [ENNReal.div_le_iff hf0 hftop, mul_comm]
  refine iSup₂_le fun E hE ↦ ?_
  have hE_sub := (Dynamics.isMetricSeparated_iff.mp hE).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hcard : E.card ≤ 1 := Dynamics.card_le_one_of_isMetricSeparated_zero hE
      have huniq := Finset.card_le_one.mp hcard
      have hE_eq : E = {x₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun y hy ↦ huniq y hy x₀ hx₀⟩
      obtain ⟨y₀, hy₀, _⟩ := Dynamics.isMetricSpanning_iff.mp hF x₀ (hE_sub hx₀)
      have hF_ge : (1 : ℝ≥0∞) ≤ ∑ y ∈ F, potWeight f (ε / 2) 0 ψ y 0 :=
        (le_of_eq (by simp [potWeight_def, birkhoffSum])).trans
          (Finset.single_le_sum (fun _ _ ↦ bot_le) hy₀)
      simpa [hE_eq, potWeight_def, birkhoffSum, factor] using hF_ge
  · have hmap : ∀ x ∈ E, ∃ y ∈ F, x ∈ Dynamics.bowenBall f n y (ε / 2) := fun x hx ↦
      Dynamics.isMetricSpanning_iff.mp hF x (hE_sub hx)
    choose Φ hΦF hΦ_ball using hmap
    let g : X → X := fun x ↦ if hx : x ∈ E then Φ x hx else x
    have hg_eq : ∀ {x : X} (hx : x ∈ E), g x = Φ x hx := fun {x} hx ↦
      dite_eq_left hx
    have hg_inj : Set.InjOn g E := fun x₁ hx₁ x₂ hx₂ h12 ↦ by
      simp only [Finset.mem_coe] at hx₁ hx₂
      rw [hg_eq hx₁, hg_eq hx₂] at h12
      by_contra hne
      have hsep := (Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE |>.2 hx₁ hx₂ hne
      have hb1 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hΦ_ball x₁ hx₁)
      have hb2 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mp (hΦ_ball x₂ hx₂)
      rw [h12] at hb1
      have htri := Dynamics.bowenDist_triangle f n x₁ (Φ x₂ hx₂) x₂
      rw [Dynamics.bowenDist_comm f n (Φ x₂ hx₂) x₂] at htri
      linarith
    have hg_sub : E.image g ⊆ F := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      rw [hg_eq hx]; exact hΦF x hx
    have hlog_pos : 0 < Real.log (1 / ε) := log_one_div_pos_level h0 h1
    have hlog_le : Real.log (1 / ε) ≤ Real.log (1 / (ε / 2)) :=
      Real.log_le_log (one_div_pos.mpr h0) (one_div_le_one_div_of_le (half_pos h0) (by linarith))
    have hterm : ∀ x ∈ E, potWeight f ε 0 ψ x n ≤ factor * potWeight f (ε / 2) 0 ψ (g x) n := by
      intro x hx
      rw [hg_eq hx, potWeight_def, potWeight_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hosc : birkhoffSum f ψ n x - birkhoffSum f ψ n (Φ x hx) ≤
          (n : ℝ) * potentialOsc ψ (ε / 2) :=
        (le_abs_self _).trans (abs_birkhoffSum_sub_le_potentialOsc hψ (hΦ_ball x hx))
      have hb_nn : 0 ≤ birkhoffSum f ψ n (Φ x hx) := Finset.sum_nonneg fun _ _ ↦ hψ_nn _
      have hmul1 := mul_le_mul_of_nonneg_right hosc hlog_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hlog_le hb_nn
      dsimp only [C]
      linarith
    calc ∑ x ∈ E, potWeight f ε 0 ψ x n
        ≤ ∑ x ∈ E, factor * potWeight f (ε / 2) 0 ψ (g x) n := Finset.sum_le_sum hterm
      _ = factor * ∑ x ∈ E, potWeight f (ε / 2) 0 ψ (g x) n := (Finset.mul_sum _ _ _).symm
      _ = factor * ∑ y ∈ E.image g, potWeight f (ε / 2) 0 ψ y n := by
          rw [Finset.sum_image hg_inj]
      _ ≤ factor * ∑ y ∈ F, potWeight f (ε / 2) 0 ψ y n :=
          mul_le_mul_right (Finset.sum_le_sum_of_subset hg_sub) _

/-- Scale pressure $\Lambda_\varphi^\psi(\alpha, \varepsilon) =
\inf_{\delta > 0} \liminf_{n \to \infty} \frac{1}{n} \log N(\alpha, \delta, n, \varepsilon, \psi)$.
-/
noncomputable def lambdaScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) : EReal :=
  ⨅ δ > (0 : ℝ), liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε ψ).log / (n : EReal)) atTop

/-- Definitional unfolding of `lambdaScale`. -/
lemma lambdaScale_def (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    lambdaScale f φ α ε ψ =
      ⨅ δ > (0 : ℝ), liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε ψ).log / (n : EReal)) atTop := by
  rfl

/-- Separated scale pressure $\Gamma_\varphi^\psi(\alpha, \varepsilon) =
\inf_{\delta > 0} \liminf_{n \to \infty} \frac{1}{n} \log M(\alpha, \delta, n, \varepsilon, \psi)$
(Equation (2.1), `main.tex` line 358). -/
noncomputable def gammaScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) : EReal :=
  ⨅ δ > (0 : ℝ), liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop

/-- Definitional unfolding of `gammaScale`. -/
lemma gammaScale_def (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    gammaScale f φ α ε ψ =
      ⨅ δ > (0 : ℝ), liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop := by
  rfl

/-- Upper-horizon separated scale pressure $\overline{\Gamma}_\varphi^\psi(\alpha, \varepsilon) =
\inf_{\delta > 0} \limsup_{n \to \infty} \frac{1}{n} \log M(\alpha, \delta, n, \varepsilon, \psi)$.
-/
noncomputable def gammaUpperScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) : EReal :=
  ⨅ δ > (0 : ℝ), limsup (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop

/-- Definitional unfolding of `gammaUpperScale`. -/
lemma gammaUpperScale_def (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    gammaUpperScale f φ α ε ψ =
      ⨅ δ > (0 : ℝ), limsup (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop := by
  rfl

/-- Convergence $\lim_{\delta \to 0^+} \liminf_{n \to \infty} \frac{1}{n}
\log N(\alpha, \delta, n, \varepsilon, \psi) = \Lambda_\varphi^\psi(\alpha, \varepsilon)$. -/
theorem tendsto_lambdaScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    Tendsto (fun δ : ℝ ↦ liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε ψ).log / (n : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (lambdaScale f φ α ε ψ)) := by
  have hmono : Monotone (fun δ : ℝ ↦
      liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε ψ).log / (n : EReal)) atTop) :=
    fun _ _ hδ ↦ liminf_le_liminf <| Eventually.of_forall fun n ↦
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr n.cast_nonneg)
        (ENNReal.log_monotone (levelSpanSum_mono_delta f φ α hδ n ε ψ))
  simpa [lambdaScale_def, sInf_image] using hmono.tendsto_nhdsGT 0

/-- Convergence $\lim_{\delta \to 0^+} \liminf_{n \to \infty} \frac{1}{n}
\log M(\alpha, \delta, n, \varepsilon, \psi) = \Gamma_\varphi^\psi(\alpha, \varepsilon)$. -/
theorem tendsto_gammaScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    Tendsto (fun δ : ℝ ↦ liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop)
      (𝓝[>] 0) (𝓝 (gammaScale f φ α ε ψ)) := by
  have hmono : Monotone (fun δ : ℝ ↦
      liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop) :=
    fun _ _ hδ ↦ liminf_le_liminf <| Eventually.of_forall fun n ↦
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr n.cast_nonneg)
        (ENNReal.log_monotone (levelSepSum_mono_delta f φ α hδ n ε ψ))
  simpa [gammaScale_def, sInf_image] using hmono.tendsto_nhdsGT 0

private lemma log_ofReal_exp_mul_div_nat (k : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ≥0∞) :
    (ENNReal.ofReal (Real.exp (k * (n : ℝ))) * y).log / (n : EReal) =
      y.log / (n : EReal) + (k : EReal) := by
  have hexp_nle : ¬ Real.exp (k * (n : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
  rw [← @EReal.coe_natCast n, ENNReal.log_mul_add, ENNReal.log_ofReal, ite_eq_right hexp_nle,
    Real.log_exp, add_comm ((k * (n : ℝ) : ℝ) : EReal) y.log]
  exact ereal_add_div_pos_level y.log k (Nat.cast_pos.mpr hn)

/-- Constant-shift identity for `lambdaScale`. -/
theorem lambdaScale_add_const (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) (c : ℝ) :
    lambdaScale f φ α ε (fun x ↦ ψ x + c) =
      lambdaScale f φ α ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let iso := addRealIsoLevel k
  change lambdaScale f φ α ε (fun x ↦ ψ x + c) = iso (lambdaScale f φ α ε ψ)
  rw [lambdaScale_def, lambdaScale_def, iso.map_iInf]
  congr 1 with δ
  rw [iso.map_iInf]
  congr 1 with _
  change liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε (fun x ↦ ψ x + c)).log / (n : EReal))
      atTop =
    liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n ε ψ).log / (n : EReal)) atTop + (k : EReal)
  rw [← liminf_add_real_level]
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [levelSpanSum_add_const, log_ofReal_exp_mul_div_nat k hn]

/-- Constant-shift identity for `gammaScale`. -/
theorem gammaScale_add_const (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) (c : ℝ) :
    gammaScale f φ α ε (fun x ↦ ψ x + c) =
      gammaScale f φ α ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let iso := addRealIsoLevel k
  change gammaScale f φ α ε (fun x ↦ ψ x + c) = iso (gammaScale f φ α ε ψ)
  rw [gammaScale_def, gammaScale_def, iso.map_iInf]
  congr 1 with δ
  rw [iso.map_iInf]
  congr 1 with _
  change liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε (fun x ↦ ψ x + c)).log / (n : EReal))
      atTop =
    liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop + (k : EReal)
  rw [← liminf_add_real_level]
  refine liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [levelSepSum_add_const, log_ofReal_exp_mul_div_nat k hn]

/-- Constant-shift identity for `gammaUpperScale`. -/
theorem gammaUpperScale_add_const (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) (c : ℝ) :
    gammaUpperScale f φ α ε (fun x ↦ ψ x + c) =
      gammaUpperScale f φ α ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let iso := addRealIsoLevel k
  change gammaUpperScale f φ α ε (fun x ↦ ψ x + c) = iso (gammaUpperScale f φ α ε ψ)
  rw [gammaUpperScale_def, gammaUpperScale_def, iso.map_iInf]
  congr 1 with δ
  rw [iso.map_iInf]
  congr 1 with _
  change limsup (fun n : ℕ ↦ (levelSepSum f φ α δ n ε (fun x ↦ ψ x + c)).log / (n : EReal))
      atTop =
    limsup (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop + (k : EReal)
  rw [← limsup_add_real_level]
  refine limsup_congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [levelSepSum_add_const, log_ofReal_exp_mul_div_nat k hn]

/-- On a compact pseudometric space with continuous `f` and `0 < ε`,
`lambdaScale f φ α ε ψ ≤ gammaScale f φ α ε ψ`. -/
theorem lambdaScale_le_gammaScale [CompactSpace X] {f : X → X} (hf : Continuous f)
    (φ : X → ℝ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : X → ℝ) :
    lambdaScale f φ α ε ψ ≤ gammaScale f φ α ε ψ :=
  iInf₂_mono fun δ _ ↦ liminf_le_liminf <| Eventually.of_forall fun n ↦
    EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr n.cast_nonneg)
      (ENNReal.log_monotone (levelSpanSum_le_levelSepSum hf φ α δ n hε ψ))

/-- Non-negative-potential scale inequality from Proposition 2.5: when `∀ x, 0 ≤ ψ x` and
`0 < ε < 1`, `gammaScale f φ α ε ψ ≤ lambdaScale f φ α (ε / 2) ψ +
  potentialOsc ψ (ε / 2) * Real.log (1 / ε)`. -/
theorem gammaScale_le_lambdaScale_half_add_of_nonneg [CompactSpace X] (f : X → X) (φ : X → ℝ)
    (α : ℝ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {ψ : X → ℝ} (hψ : Continuous ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) :
    gammaScale f φ α ε ψ ≤
      lambdaScale f φ α (ε / 2) ψ +
        ((potentialOsc ψ (ε / 2) * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := potentialOsc ψ (ε / 2) * Real.log (1 / ε)
  let iso := addRealIsoLevel k
  change gammaScale f φ α ε ψ ≤ iso (lambdaScale f φ α (ε / 2) ψ)
  rw [gammaScale_def, lambdaScale_def, iso.map_iInf]
  refine iInf_mono fun δ ↦ ?_
  rw [iso.map_iInf]
  refine iInf_mono fun _ ↦ ?_
  change liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop ≤
    liminf (fun n : ℕ ↦ (levelSpanSum f φ α δ n (ε / 2) ψ).log / (n : EReal)) atTop + (k : EReal)
  rw [← liminf_add_real_level]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle := levelSepSum_le_levelSpanSum_half_mul_of_nonneg f φ α δ n h0 h1 hψ hψ_nn
  have hmul : (n : ℝ) * k = k * (n : ℝ) := mul_comm _ _
  rw [hmul] at hle
  exact (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr n.cast_nonneg)
    (ENNReal.log_monotone hle)).trans_eq
    (log_ofReal_exp_mul_div_nat k hn (levelSpanSum f φ α δ n (ε / 2) ψ))

private lemma nonneg_lambdaScale_of_nonempty {f : X → X}
    {φ : X → ℝ} {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) :
    (0 : EReal) ≤ lambdaScale f φ α ε ψ := by
  obtain ⟨x₀, hx₀⟩ := hK
  rw [mem_birkhoffLevelSet, Metric.tendsto_atTop] at hx₀
  refine le_iInf₂ fun δ hδ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := hx₀ δ hδ
  rw [← liminf_const (f := (atTop : Filter ℕ)) (0 : EReal)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hx₀_mem : x₀ ∈ approxLevelSet f φ α δ n := by
    simpa [approxLevelSet_def, Real.dist_eq] using hN₀ n (le_of_max_le_left hn)
  have hge1 : (1 : ℝ≥0∞) ≤ levelSpanSum f φ α δ n ε ψ := by
    refine le_iInf₂ fun F hF ↦ ?_
    obtain ⟨y₀, hy₀, _⟩ := Dynamics.isMetricSpanning_iff.mp hF x₀ hx₀_mem
    have hw1 : (1 : ℝ≥0∞) ≤ potWeight f ε 0 ψ y₀ n := by
      rw [potWeight_def, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have hb_nn : 0 ≤ birkhoffSum f ψ n y₀ := Finset.sum_nonneg fun _ _ ↦ hψ_nn _
      have hlog_pos := log_one_div_pos_level h0 h1
      have := mul_nonneg hb_nn hlog_pos.le
      linarith
    exact hw1.trans
      (Finset.single_le_sum (f := fun x ↦ potWeight f ε 0 ψ x n) (fun _ _ ↦ bot_le) hy₀)
  have hlog_nn : (0 : EReal) ≤ (levelSpanSum f φ α δ n ε ψ).log := by
    have h1_log : (1 : ℝ≥0∞).log = (0 : EReal) := by
      rw [← ENNReal.ofReal_one, ENNReal.log_ofReal,
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), Real.log_one, EReal.coe_zero]
    exact h1_log ▸ ENNReal.log_monotone hge1
  exact EReal.div_nonneg hlog_nn (EReal.coe_nonneg.mpr n.cast_nonneg)

/-- Auxiliary upper metric mean dimension with potential
$\Lambda_\varphi \overline{\mathrm{mdim}}_M(f, K_\alpha, d, \psi) =
\limsup_{\varepsilon \to 0^+} \Lambda_\varphi^\psi(\alpha, \varepsilon) / \log(1 / \varepsilon)$. -/
noncomputable def lambdaUpperMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ lambdaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `lambdaUpperMetricMeanDimPot`. -/
lemma lambdaUpperMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    lambdaUpperMetricMeanDimPot f φ α ψ =
      limsup (fun ε : ℝ ↦ lambdaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Auxiliary lower metric mean dimension with potential
$\Lambda_\varphi \underline{\mathrm{mdim}}_M(f, K_\alpha, d, \psi) =
\liminf_{\varepsilon \to 0^+} \Lambda_\varphi^\psi(\alpha, \varepsilon) / \log(1 / \varepsilon)$. -/
noncomputable def lambdaLowerMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) : EReal :=
  liminf (fun ε : ℝ ↦ lambdaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `lambdaLowerMetricMeanDimPot`. -/
lemma lambdaLowerMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    lambdaLowerMetricMeanDimPot f φ α ψ =
      liminf (fun ε : ℝ ↦ lambdaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Constant-shift covariance of `lambdaUpperMetricMeanDimPot`. -/
theorem lambdaUpperMetricMeanDimPot_add_const (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    lambdaUpperMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      lambdaUpperMetricMeanDimPot f φ α ψ + (c : EReal) :=
  limsup_div_log_add_const_level (fun ε ↦ lambdaScale f φ α ε ψ)
    (fun ε ↦ lambdaScale f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ lambdaScale_add_const f φ α ε ψ c)

/-- Constant-shift covariance of `lambdaLowerMetricMeanDimPot`. -/
theorem lambdaLowerMetricMeanDimPot_add_const (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) (c : ℝ) :
    lambdaLowerMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      lambdaLowerMetricMeanDimPot f φ α ψ + (c : EReal) :=
  liminf_div_log_add_const_level (fun ε ↦ lambdaScale f φ α ε ψ)
    (fun ε ↦ lambdaScale f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ lambdaScale_add_const f φ α ε ψ c)

/-- **Equation (2.2), upper version** (`main.tex` line 362): on a compact pseudometric space with
continuous `f : X → X`, continuous `ψ : X → ℝ`, and `(birkhoffLevelSet f φ α).Nonempty`,
`lambdaUpperMetricMeanDimPot f φ α ψ =
  limsup (fun ε ↦ gammaScale f φ α ε ψ / log (1 / ε)) (𝓝[>] 0)`. -/
theorem lambdaUpperMetricMeanDimPot_eq_limsup_gammaScale [CompactSpace X] {f : X → X}
    (hf : Continuous f) (φ : X → ℝ) {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaUpperMetricMeanDimPot f φ α ψ =
      limsup (fun ε : ℝ ↦ gammaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have : Nonempty X := hK.nonempty
  obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  let ψ' : X → ℝ := fun x ↦ ψ x + C
  have hψ'_cont : Continuous ψ' := hψ.add continuous_const
  have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
    have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
    dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
  have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
  have hnn_eq : lambdaUpperMetricMeanDimPot f φ α ψ' =
      limsup (fun ε : ℝ ↦ gammaScale f φ α ε ψ' / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [lambdaUpperMetricMeanDimPot_def]
    refine le_antisymm ?_ ?_
    · refine limsup_le_limsup ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact EReal.div_le_div_right_of_nonneg
        (EReal.coe_nonneg.mpr (log_one_div_pos_level hε.1 hε.2).le)
        (lambdaScale_le_gammaScale hf φ α hε.1 ψ')
    · refine limsup_div_log_mul_le_of_gt_one one_lt_two
        (fun ε ↦ gammaScale f φ α ε ψ') (fun ε ↦ lambdaScale f φ α ε ψ')
        (fun ε hε ↦ nonneg_lambdaScale_of_nonempty hK hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' ε) (tendsto_potentialOsc_zero hψ'_cont)
        fun ε hε ↦ ?_
      have hraw := gammaScale_le_lambdaScale_half_add_of_nonneg f φ α (ε := 2 * ε)
        (by linarith [hε.1]) (by linarith [hε.2]) hψ'_cont hψ'_nn
      rwa [mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] at hraw
  rw [hψ_eq, lambdaUpperMetricMeanDimPot_add_const,
    limsup_div_log_add_const_level (fun ε ↦ gammaScale f φ α ε ψ')
      (fun ε ↦ gammaScale f φ α ε (fun x ↦ ψ' x + (-C))) (-C)
      (fun ε _ ↦ gammaScale_add_const f φ α ε ψ' (-C)),
    hnn_eq]

/-- **Equation (2.2), lower version**: on a compact pseudometric space with continuous `f : X → X`,
continuous `ψ : X → ℝ`, and `(birkhoffLevelSet f φ α).Nonempty`,
`lambdaLowerMetricMeanDimPot f φ α ψ =
  liminf (fun ε ↦ gammaScale f φ α ε ψ / log (1 / ε)) (𝓝[>] 0)`. -/
theorem lambdaLowerMetricMeanDimPot_eq_liminf_gammaScale [CompactSpace X] {f : X → X}
    (hf : Continuous f) (φ : X → ℝ) {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaLowerMetricMeanDimPot f φ α ψ =
      liminf (fun ε : ℝ ↦ gammaScale f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have : Nonempty X := hK.nonempty
  obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  let ψ' : X → ℝ := fun x ↦ ψ x + C
  have hψ'_cont : Continuous ψ' := hψ.add continuous_const
  have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
    have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
    dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
  have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
  have hnn_eq : lambdaLowerMetricMeanDimPot f φ α ψ' =
      liminf (fun ε : ℝ ↦ gammaScale f φ α ε ψ' / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [lambdaLowerMetricMeanDimPot_def]
    refine le_antisymm ?_ ?_
    · refine liminf_le_liminf ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact EReal.div_le_div_right_of_nonneg
        (EReal.coe_nonneg.mpr (log_one_div_pos_level hε.1 hε.2).le)
        (lambdaScale_le_gammaScale hf φ α hε.1 ψ')
    · refine liminf_div_log_mul_le_of_gt_one one_lt_two
        (fun ε ↦ gammaScale f φ α ε ψ') (fun ε ↦ lambdaScale f φ α ε ψ')
        (fun ε hε ↦ nonneg_lambdaScale_of_nonempty hK hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' ε) (tendsto_potentialOsc_zero hψ'_cont)
        fun ε hε ↦ ?_
      have hraw := gammaScale_le_lambdaScale_half_add_of_nonneg f φ α (ε := 2 * ε)
        (by linarith [hε.1]) (by linarith [hε.2]) hψ'_cont hψ'_nn
      rwa [mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] at hraw
  rw [hψ_eq, lambdaLowerMetricMeanDimPot_add_const,
    liminf_div_log_add_const_level (fun ε ↦ gammaScale f φ α ε ψ')
      (fun ε ↦ gammaScale f φ α ε (fun x ↦ ψ' x + (-C))) (-C)
      (fun ε _ ↦ gammaScale_add_const f φ α ε ψ' (-C)),
    hnn_eq]

end LevelSetCapacities

/-! ## Section 2: Proposition 3.1 (`bowen ≤ lambda`, Upper and Lower) -/

section Proposition31

variable {X : Type*} [PseudoMetricSpace X]

private lemma tendsto_exp_neg_gamma_zero {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-γ * (n : ℝ)))) atTop (𝓝 0) := by
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp <| Real.tendsto_exp_atBot.comp <|
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_natCast_atTop_atTop

/-- Fixed-scale core of Proposition 3.1: for every map `f : X → X`,
observables `φ, ψ : X → ℝ`, level `α : ℝ`, and scale `ε : ℝ`,
`bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤ lambdaScale f φ α ε ψ`. -/
theorem bowenPotCrit_le_lambdaScale (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤ lambdaScale f φ α ε ψ := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_top_or_lt_top y with rfl | _
  · exact le_top
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨s, hrs, hs_lt⟩ := EReal.exists_between_coe_real hr_lt
  have hrs_real : r < s := EReal.coe_lt_coe_iff.mp hrs
  rw [lambdaScale_def, iInf_lt_iff] at hr_gt
  obtain ⟨δ, hr_gt⟩ := hr_gt
  rw [iInf_lt_iff] at hr_gt
  obtain ⟨hδ, hliminf_lt⟩ := hr_gt
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hliminf_lt
  have hmeas_zero : ∀ k : ℕ, bowenPotMeasure f (tailApproxLevelSet f φ α δ k) ε s ψ = 0 :=
    fun k ↦ by
      refine nonpos_iff_eq_zero.mp ?_
      rw [bowenPotMeasure_def]
      refine iSup_le fun N ↦ ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
      rw [zero_add]
      have hev_small : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (Real.exp (-(s - r) * (n : ℝ))) ≤ (η : ℝ≥0∞) :=
        (tendsto_exp_neg_gamma_zero (sub_pos.mpr hrs_real)).eventually
          (Iic_mem_nhds (ENNReal.coe_pos.mpr hη))
      obtain ⟨n, hn_lt, hn_ge, hn_eta⟩ :=
        (hfreq.and_eventually ((eventually_ge_atTop (max (k + 1) (N + 1))).and hev_small)).exists
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_er : (n : EReal) = ((n : ℝ) : EReal) := (@EReal.coe_natCast n).symm
      rw [hn_er] at hn_lt
      have hlog_lt : (levelSpanSum f φ α δ n ε ψ).log < ((r * (n : ℝ) : ℝ) : EReal) := by
        cases hval : (levelSpanSum f φ α δ n ε ψ).log with
        | bot => exact EReal.bot_lt_coe _
        | top =>
          rw [hval, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)]
            at hn_lt
          exact (not_top_lt hn_lt).elim
        | coe v =>
          rw [hval, ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ hn_pos] at hn_lt
          exact EReal.coe_lt_coe_iff.mpr hn_lt
      have hspan_lt : levelSpanSum f φ α δ n ε ψ < ENNReal.ofReal (Real.exp (r * (n : ℝ))) := by
        have hexp_pos : ¬ Real.exp (r * (n : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
        have hlog_rhs : (ENNReal.ofReal (Real.exp (r * (n : ℝ)))).log =
            ((r * (n : ℝ) : ℝ) : EReal) := by
          rw [ENNReal.log_ofReal, ite_eq_right hexp_pos, Real.log_exp]
        rw [← hlog_rhs] at hlog_lt
        exact ENNReal.log_strictMono.lt_iff_lt.mp hlog_lt
      rw [levelSpanSum_def, iInf_lt_iff] at hspan_lt
      obtain ⟨F, hspan_lt⟩ := hspan_lt
      rw [iInf_lt_iff] at hspan_lt
      obtain ⟨hF_span, hF_sum⟩ := hspan_lt
      let e : X ↪ X × ℕ := ⟨fun x ↦ (x, n), fun _ _ h ↦ (Prod.mk.inj h).1⟩
      let I : Set (X × ℕ) := e '' (F : Set X)
      have hI_cnt : I.Countable := (F.finite_toSet.image e).countable
      have hI_N : ∀ p ∈ I, N + 1 ≤ p.2 := by
        rintro _ ⟨_, _, rfl⟩; exact le_of_max_le_right hn_ge
      have hI_cov : tailApproxLevelSet f φ α δ k ⊆ ⋃ p ∈ I, Dynamics.bowenBall f p.2 p.1 ε := by
        intro z hz
        have hzn : z ∈ approxLevelSet f φ α δ n :=
          mem_iInter₂.mp hz n (le_of_max_le_left hn_ge)
        obtain ⟨x, hxF, hzx⟩ := Dynamics.isMetricSpanning_iff.mp hF_span z hzn
        exact mem_iUnion₂.mpr ⟨(x, n), ⟨x, hxF, rfl⟩, hzx⟩
      have hsum_I : (∑' p : I, potWeight f ε s ψ p.1.1 p.1.2) =
          ENNReal.ofReal (Real.exp (-s * (n : ℝ))) * ∑ x ∈ F, potWeight f ε 0 ψ x n := by
        have hbij : (∑' p : I, potWeight f ε s ψ p.1.1 p.1.2) =
            ∑ x ∈ F, potWeight f ε s ψ x n := by
          have _ : Fintype I := (F.finite_toSet.image e).fintype
          rw [tsum_fintype]
          refine Finset.sum_bij (fun p _ ↦ p.1.1) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
            (fun x hx ↦ ⟨⟨(x, n), ⟨x, hx, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun p _ ↦ ?_)
          · obtain ⟨x, hx, heq⟩ := p.2
            have hfst : p.1.1 = x := congrArg Prod.fst heq.symm
            rwa [hfst]
          · apply Subtype.ext; apply Prod.ext
            · exact h
            · obtain ⟨_, _, h1⟩ := p₁.2
              obtain ⟨_, _, h2⟩ := p₂.2
              have hs1 : p₁.1.2 = n := (congrArg Prod.snd h1).symm
              have hs2 : p₂.1.2 = n := (congrArg Prod.snd h2).symm
              exact hs1.trans hs2.symm
          · obtain ⟨_, _, heq⟩ := p.2
            have hsnd : p.1.2 = n := congrArg Prod.snd heq.symm
            rw [hsnd]
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simpa using potWeight_mul_factor f ε 0 s ψ x n
      calc bowenPotPremeasure f (tailApproxLevelSet f φ α δ k) (N + 1) ε s ψ
          ≤ ∑' p : I, potWeight f ε s ψ p.1.1 p.1.2 :=
            bowenPotPremeasure_le_tsum hI_cnt hI_N hI_cov
        _ = ENNReal.ofReal (Real.exp (-s * (n : ℝ))) * ∑ x ∈ F, potWeight f ε 0 ψ x n := hsum_I
        _ ≤ ENNReal.ofReal (Real.exp (-s * (n : ℝ))) *
              ENNReal.ofReal (Real.exp (r * (n : ℝ))) :=
            mul_le_mul_right hF_sum.le _
        _ = ENNReal.ofReal (Real.exp (-(s - r) * (n : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
        _ ≤ (η : ℝ≥0∞) := hn_eta
  have hK_le : bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤ (s : EReal) := by
    refine (bowenPotCrit_mono_subset
      (birkhoffLevelSet_subset_iUnion_tailApproxLevelSet f φ α hδ) ε ψ).trans ?_
    rw [bowenPotCrit_iUnion]
    refine iSup_le fun k ↦ ?_
    rw [bowenPotCrit_def]
    exact sInf_le ⟨s, hmeas_zero k, rfl⟩
  exact hK_le.trans hs_lt.le

/-- **Proposition 3.1, upper version** (`\label{prop 3.1}`, `main.tex` lines 401–404):
`bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤ lambdaUpperMetricMeanDimPot f φ α ψ`
unconditionally for every map `f : X → X` and functions `φ, ψ : X → ℝ`. -/
theorem bowenUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot (f : X → X) (φ : X → ℝ)
    (α : ℝ) (ψ : X → ℝ) :
    bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
      lambdaUpperMetricMeanDimPot f φ α ψ := by
  rw [bowenUpperMetricMeanDimPot_def, lambdaUpperMetricMeanDimPot_def]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_level hε.1 hε.2).le)
    (bowenPotCrit_le_lambdaScale f φ α ε ψ)

/-- **Proposition 3.1, lower version**:
`bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤ lambdaLowerMetricMeanDimPot f φ α ψ`
unconditionally for every map `f : X → X` and functions `φ, ψ : X → ℝ`. -/
theorem bowenLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot (f : X → X) (φ : X → ℝ)
    (α : ℝ) (ψ : X → ℝ) :
    bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
      lambdaLowerMetricMeanDimPot f φ α ψ := by
  rw [bowenLowerMetricMeanDimPot_def, lambdaLowerMetricMeanDimPot_def]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_level hε.1 hε.2).le)
    (bowenPotCrit_le_lambdaScale f φ α ε ψ)

end Proposition31

end Papers.arxiv_2407_15027
