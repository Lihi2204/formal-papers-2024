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

public import Papers.arxiv_2407_15027.MoranBallBounds

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Pressure Distribution and Proposition 3.5

This module builds on `MoranBallBounds` (`\label{lem 3.14}`–`\label{lem 3.20}`) and the generalized
pressure distribution principle to establish under standard Lean axioms:
1. Simultaneous nonemptiness of `invMeasureLevelSet f φ α` and `birkhoffLevelSet f φ α` under
   `Dynamics.HasSpecification f` (`birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty`,
   `invMeasureLevelSet_nonempty_of_birkhoffLevelSet_nonempty`, and
   `invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty`).
2. Fixed-scale Proposition 3.5 inequalities:
   - `hRomagnoliScalePot_le_bowenPotCrit_add` (arbitrary continuous `f` with specification),
   - `hScalePot_le_bowenPotCrit_add_homeomorph` (homeomorphisms `e : X ≃ₜ X` with specification).
3. Asymptotic Proposition 3.5 inequalities unconditionally across finite, `⊥`,
   and `⊤` values:
   - `hRomagnoliUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot`,
   - `hRomagnoliLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot`,
   - `hUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot`,
   - `hLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot`.

## Main declarations

- `Papers.arxiv_2407_15027.birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty`,
  `Papers.arxiv_2407_15027.invMeasureLevelSet_nonempty_of_birkhoffLevelSet_nonempty`,
  `Papers.arxiv_2407_15027.invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty`.
- `Papers.arxiv_2407_15027.hRomagnoliScalePot_le_bowenPotCrit_add`,
  `Papers.arxiv_2407_15027.hScalePot_le_bowenPotCrit_add_homeomorph`.
- `Papers.arxiv_2407_15027.hRomagnoliUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hRomagnoliLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §3, lines
1107–1121 (combining `\label{lem 3.13}`–`\label{lem 3.21}` into Proposition 3.5).

## Formalization Notes

- In `main.tex` line 1108, the oscillation remainder omits the `log (1 / (5 * ε₀))` factor
  (counterexample in `OscillationCounterexamples.lean`). Retaining `potentialOsc ψ ε₀ *
  Real.log (1 / (5 * ε₀))` still vanishes upon dividing by `Real.log (1 / ε)` as `ε → 0⁺`.
- `hRomagnoliUpperMetricMeanDimPot` and `hRomagnoliLowerMetricMeanDimPot` use Romagnoli
  open-cover entropy for non-invertible continuous `f` (matching `ScaleCounterexamples.lean`),
  while both Romagnoli and small-diameter partition variational inequalities hold for
  homeomorphisms `e : X ≃ₜ X`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology BoundedContinuousFunction

/-! ## Private `EReal`, Scale, and Nonnegativity Helpers -/

section PrivateHelpers

private noncomputable def mulPosRealIsoMP (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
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

private noncomputable def addRealIsoMP (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private lemma limsup_add_real_mp {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) :=
  ((addRealIsoMP c).limsup_apply).symm

private lemma liminf_add_real_mp {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) :=
  ((addRealIsoMP c).liminf_apply).symm

private lemma limsup_mul_pos_real_mp {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    limsup (fun x ↦ (c : EReal) * u x) l = (c : EReal) * limsup u l :=
  ((mulPosRealIsoMP c hc).limsup_apply).symm

private lemma liminf_mul_pos_real_mp {α : Type*} {l : Filter α} {c : ℝ} (hc : 0 < c)
    (u : α → EReal) :
    liminf (fun x ↦ (c : EReal) * u x) l = (c : EReal) * liminf u l :=
  ((mulPosRealIsoMP c hc).liminf_apply).symm

private lemma log_one_div_pos_mp {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma ereal_add_div_pos_mp (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (a + ((c * d : ℝ) : EReal)) / (d : EReal) = a / (d : EReal) + (c : EReal) := by
  have hd_er : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases a with
  | bot => rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top hd_er hd_top, EReal.bot_add]
  | top => rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hd_er hd_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
    congr 1; rw [add_div, mul_div_cancel_right₀ c hd.ne']

private lemma map_mul_nhdsGT_zero_mp {k : ℝ} (hk : 0 < k) :
    Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  have hle : ∀ {c : ℝ}, 0 < c → Filter.map (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) ≤ 𝓝[>] 0 :=
    fun {c} hc ↦ by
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
        Filter.map_map.symm
    _ ≤ Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) := Filter.map_mono (hle (inv_pos.mpr hk))

private lemma limsup_comp_mul_nhdsGT_zero_mp {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    limsup (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = limsup u (𝓝[>] 0) := by
  change limsup u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) = limsup u (𝓝[>] 0)
  rw [map_mul_nhdsGT_zero_mp hk]

private lemma liminf_comp_mul_nhdsGT_zero_mp {k : ℝ} (hk : 0 < k) (u : ℝ → EReal) :
    liminf (fun ε : ℝ ↦ u (k * ε)) (𝓝[>] 0) = liminf u (𝓝[>] 0) := by
  change liminf u (Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0)) = liminf u (𝓝[>] 0)
  rw [map_mul_nhdsGT_zero_mp hk]

private lemma tendsto_potentialOsc_ten_mul_zero {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    Tendsto (fun ε : ℝ ↦ potentialOsc ψ (10 * ε)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_potentialOsc_zero hψ).comp
    (le_of_eq (map_mul_nhdsGT_zero_mp (by norm_num : (0 : ℝ) < 10)))

private lemma ereal_div_le_mul_div_pos_mp {a : EReal} (ha : 0 ≤ a) {d₁ d₂ c : ℝ}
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

private lemma log_ratio_mul_le_mp {k δ ε : ℝ} (hk : 1 < k) (hδ : 0 < δ) (hε0 : 0 < ε)
    (hkε : k * ε < Real.exp (-(1 + 1 / δ) * Real.log k)) :
    Real.log (1 / ε) ≤ (1 + δ) * Real.log (1 / (k * ε)) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hlogk : 0 < Real.log k := Real.log_pos hk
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
    have h1 := mul_lt_mul_of_pos_left hlog_gt hδ
    have hsimpl : δ * ((1 + 1 / δ) * Real.log k) = δ * Real.log k + Real.log k := by
      field_simp [hδ.ne']
    have h2 : 0 < δ * Real.log k := mul_pos hδ hlogk
    linarith
  linarith

private lemma eventually_div_log_mul_le_mp {k : ℝ} (hk : 1 < k) (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / k), 0 ≤ B ε)
    (herr : ℝ → ℝ) (herr_lim : Tendsto herr (𝓝[>] 0) (𝓝 0))
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / k),
      A (k * ε) ≤ B ε + ((herr ε * Real.log (1 / (k * ε)) : ℝ) : EReal)) (m : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      A (k * ε) / (Real.log (1 / (k * ε)) : EReal) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * (B ε / (Real.log (1 / ε) : EReal)) +
          ((1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_lt1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let η : ℝ := min (1 / k) (Real.exp (-(1 + 1 / δ) * Real.log k) / k)
  have hη_pos : 0 < η := lt_min (one_div_pos.mpr hk0) (div_pos (Real.exp_pos _) hk0)
  have herr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), herr ε ≤ δ := by
    filter_upwards [(Metric.tendsto_nhds.mp herr_lim) δ hδ] with ε hε
    rw [Real.dist_eq, sub_zero] at hε
    exact (le_abs_self _).trans hε.le
  filter_upwards [Ioo_mem_nhdsGT hη_pos, herr_ev] with ε hε herr_le
  have hεk : ε ∈ Ioo (0 : ℝ) (1 / k) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hkε_lt_1 : k * ε < 1 := (lt_div_iff₀' hk0).mp (by simpa [one_div] using hεk.2)
  have hε_lt_1 : ε < 1 := hεk.2.trans h1k_lt1
  have hd₁ : 0 < Real.log (1 / (k * ε)) := log_one_div_pos_mp (mul_pos hk0 hε.1) hkε_lt_1
  have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_mp hε.1 hε_lt_1
  have hle1 : A (k * ε) / (Real.log (1 / (k * ε)) : EReal) ≤
      B ε / (Real.log (1 / (k * ε)) : EReal) + (herr ε : EReal) := by
    refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hεk)).trans_eq ?_
    exact ereal_add_div_pos_mp (B ε) (herr ε) hd₁
  have hkε_exp : k * ε < Real.exp (-(1 + 1 / δ) * Real.log k) :=
    (lt_div_iff₀' hk0).mp (hε.2.trans_le (min_le_right _ _))
  have hle2 : B ε / (Real.log (1 / (k * ε)) : EReal) ≤
      ((1 + δ : ℝ) : EReal) * (B ε / (Real.log (1 / ε) : EReal)) :=
    ereal_div_le_mul_div_pos_mp (hB_nn ε hεk) hd₁ hd₂ (by positivity)
      (log_ratio_mul_le_mp hk hδ hε.1 hkε_exp)
  exact hle1.trans (add_le_add hle2 (EReal.coe_le_coe_iff.mpr herr_le))

private lemma ereal_le_of_forall_one_add_div_le {a L : EReal} (hL_nn : 0 ≤ L)
    (hstep : ∀ m : ℕ,
      a ≤ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L + ((1 / ((m : ℝ) + 1) : ℝ) : EReal)) :
    a ≤ L := by
  rcases eq_top_or_lt_top L with rfl | hfin
  · exact le_top
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, L = r := by
    cases L with
    | top => exact (hfin.ne rfl).elim
    | bot => exact (((EReal.bot_lt_coe 0).trans_le hL_nn).ne' rfl).elim
    | coe r => exact ⟨r, rfl⟩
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

private lemma limsup_div_log_mul_le_mp {k : ℝ} (hk : 1 < k) (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / k), 0 ≤ B ε)
    (herr : ℝ → ℝ) (herr_lim : Tendsto herr (𝓝[>] 0) (𝓝 0))
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / k),
      A (k * ε) ≤ B ε + ((herr ε * Real.log (1 / (k * ε)) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_lt1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [← limsup_comp_mul_nhdsGT_zero_mp hk0]
  set L : EReal := limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) with hL_def
  have hRHS_nn : 0 ≤ L := by
    rw [hL_def, ← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hk0)] with ε hε
    exact EReal.div_nonneg (hB_nn ε hε)
      (EReal.coe_nonneg.mpr (log_one_div_pos_mp hε.1 (hε.2.trans h1k_lt1)).le)
  refine ereal_le_of_forall_one_add_div_le hRHS_nn fun m ↦ ?_
  rw [hL_def, ← limsup_mul_pos_real_mp (c := 1 + 1 / ((m : ℝ) + 1)) (by positivity),
    ← limsup_add_real_mp]
  exact limsup_le_limsup (eventually_div_log_mul_le_mp hk A B hB_nn herr herr_lim hAB m)

private lemma liminf_div_log_mul_le_mp {k : ℝ} (hk : 1 < k) (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / k), 0 ≤ B ε)
    (herr : ℝ → ℝ) (herr_lim : Tendsto herr (𝓝[>] 0) (𝓝 0))
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / k),
      A (k * ε) ≤ B ε + ((herr ε * Real.log (1 / (k * ε)) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_lt1 : 1 / k < 1 := (div_lt_one hk0).mpr hk
  rw [← liminf_comp_mul_nhdsGT_zero_mp hk0]
  set L : EReal := liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) with hL_def
  have hRHS_nn : 0 ≤ L := by
    rw [hL_def, ← liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hk0)] with ε hε
    exact EReal.div_nonneg (hB_nn ε hε)
      (EReal.coe_nonneg.mpr (log_one_div_pos_mp hε.1 (hε.2.trans h1k_lt1)).le)
  refine ereal_le_of_forall_one_add_div_le hRHS_nn fun m ↦ ?_
  rw [hL_def, ← liminf_mul_pos_real_mp (c := 1 + 1 / ((m : ℝ) + 1)) (by positivity),
    ← liminf_add_real_mp]
  exact liminf_le_liminf (eventually_div_log_mul_le_mp hk A B hB_nn herr herr_lim hAB m)

private lemma ereal_coe_le_of_sub_div_le {a : ℝ} {B : EReal}
    (h : ∀ m : ℕ, ((a - 5 / ((m : ℝ) + 2) : ℝ) : EReal) ≤ B) :
    (a : EReal) ≤ B := by
  cases B with
  | top => exact le_top
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe b =>
    rw [EReal.coe_le_coe_iff]
    have hdiv : Tendsto (fun m : ℕ ↦ (5 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv] using (tendsto_const_nhds (x := (5 : ℝ))).mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun m ↦ by dsimp only [Function.comp_apply]; rw [one_div]; push_cast; ring)
    have hlim : Tendsto (fun m : ℕ ↦ a - 5 / ((m : ℝ) + 2)) atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.sub hdiv
    exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ EReal.coe_le_coe_iff.mp (h m))

private lemma exists_nonneg_shift_mp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    ∃ C : ℝ, ∀ x : X, 0 ≤ ψ x + C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  refine ⟨C, fun x ↦ ?_⟩
  have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
  linarith [neg_abs_le (ψ x)]

private lemma nonneg_bowenPotCrit_of_nonempty {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {Z : Set X} (hZ : Z.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) :
    0 ≤ bowenPotCrit f Z ε ψ := by
  have h0 : (0 : EReal) ≤ bowenPotCrit f Z ε 0 := by
    rw [bowenPotCrit_zero_eq_of_nonempty f hZ ε]
    exact EReal.coe_ennreal_nonneg _
  rw [bowenPotCrit_def] at h0
  rw [bowenPotCrit_def]
  refine h0.trans (sInf_le_sInf ?_)
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨s, nonpos_iff_eq_zero.mp ?_, rfl⟩
  rw [← hs, bowenPotMeasure_def, bowenPotMeasure_def]
  refine iSup_mono fun N ↦ ?_
  rw [bowenPotPremeasure_def, bowenPotPremeasure_def]
  refine iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    tsum_le_tsum fun p ↦ ?_
  rw [potWeight_def, potWeight_def]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have hb0 : birkhoffSum f (0 : X → ℝ) p.1.2 p.1.1 = 0 := by simp [birkhoffSum]
  have hb_nn : 0 ≤ birkhoffSum f ψ p.1.2 p.1.1 := Finset.sum_nonneg fun _ _ ↦ hψ_nn _
  have hlog_pos := log_one_div_pos_mp hε0 hε1
  rw [hb0, zero_mul, add_zero]
  linarith [mul_nonneg hb_nn hlog_pos.le]

end PrivateHelpers

/-! ## Section 3: Pressure Distribution and Proposition 3.5 -/

section Proposition35

private lemma coe_le_bowenPotCrit_of_stage_seq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) {α ε₀ γ C_rate : ℝ} (hε₀ : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 5)
    (hγ : 0 < γ)
    {n m : ℕ → ℕ} {S : ℕ → Finset X}
    (hn : ∀ k, 1 ≤ n k) (hS_ne : ∀ k, (S k).Nonempty)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k))
    (hm_div_n : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0))
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    {err : ℕ → ℝ} (herr_lim : Tendsto err atTop (𝓝 0))
    (hS_birk : ∀ k, ∀ x ∈ S k, |birkhoffAverage ℝ f φ (n k) x - α| < err k)
    (hpart : ∀ k, Real.exp ((n k : ℝ) * (C_rate - 4 * γ)) ≤ moranStagePartSum f ψ ε₀ (n k) (S k)) :
    ((C_rate - 5 * γ - potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)) : ℝ) : EReal) ≤
        bowenPotCrit f (birkhoffLevelSet f φ α) (ε₀ / 2) ψ ∧
      (birkhoffLevelSet f φ α).Nonempty := by
  let N : ℕ → ℕ := moranRepCount n m
  have hN : ∀ k, 1 ≤ N k := one_le_moranRepCount n m
  let F : Set X := moranFractal (S := S) hn hN hgap hε₀
  have hF_sub : F ⊆ birkhoffLevelSet f φ α :=
    moranFractal_moranRepCount_subset_birkhoffLevelSet hφ hn hgap hε₀ herr_lim hS_birk hm_div_n
  have hF_ne : F.Nonempty := moranFractal_nonempty hf hn hN hgap hε₀ hS_ne
  have hK_ne : (birkhoffLevelSet f φ α).Nonempty := hF_ne.mono hF_sub
  let μSeq : ℕ → ProbabilityMeasure X := moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne
  obtain ⟨ν, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt (u := μSeq) (f := atTop) (by simp)
  have hνF : (ν : Measure X) F = 1 :=
    measure_moranFractal_eq_one_of_mapClusterPt hf ψ hn hN hgap hε₀ hS_ne hcluster
  have hνF_pos : 0 < (ν : Measure X) F := hνF ▸ zero_lt_one
  obtain ⟨L₀, hL₀⟩ := limsup_moranTreeProbMeasure_bowenBall_le hf hψ hψ_nn hn hN hgap hε₀ hε₀_lt
    hγ hS_ne hS_sep hm_div_n (tendsto_add_div_moranRepCount n m) hpart
  have hF_le : ((C_rate - 5 * γ - potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)) : ℝ) : EReal) ≤
      bowenPotCrit f F (ε₀ / 2) ψ :=
    le_bowenPotCrit_of_limsup_measure_bowenBall_le_five hf hε₀ (C := 1) one_pos hψ_nn hcluster
      hνF_pos (N := L₀) fun len hlen q _ ↦ by
        rw [ENNReal.ofReal_one, one_mul]
        exact hL₀ len hlen q
  exact ⟨hF_le.trans (bowenPotCrit_mono_subset hF_sub (ε₀ / 2) ψ), hK_ne⟩

/-- Whenever `invMeasureLevelSet f φ α` is nonempty and `f` has `Dynamics.HasSpecification f`,
the Birkhoff level set `birkhoffLevelSet f φ α` is also nonempty. -/
theorem birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ}
    (hinv : (invMeasureLevelSet f φ α).Nonempty) :
    (birkhoffLevelSet f φ α).Nonempty := by
  obtain ⟨μ, hμ⟩ := hinv
  have hε₀ : (0 : ℝ) < 1 / 10 := by norm_num
  have hγ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hC : ((-1 : ℝ) : EReal) ≤
      (romagnoliSmallDiamEntropy f (μ : Measure X) (5 * (1 / 10)) : EReal) +
        ((Real.log (1 / (5 * (1 / 10))) * ∫ x, (0 : X → ℝ) x ∂(μ : Measure X) : ℝ) : EReal) := by
    simp only [Pi.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    exact (EReal.coe_le_coe_iff.mpr (by norm_num)).trans (EReal.coe_ennreal_nonneg _)
  obtain ⟨n, m, S, hbase, hm_div_n, hS_sep, hS_birk, _⟩ :=
    exists_moran_stage_seq_romagnoli hf hspec hφ continuous_const hε₀ hγ hμ hC
  refine (moranFractal_nonempty hf (fun k ↦ (hbase k).1) (one_le_moranRepCount n m)
    (fun k ↦ (hbase k).2.2) hε₀ (fun k ↦ (hbase k).2.1)).mono ?_
  exact moranFractal_moranRepCount_subset_birkhoffLevelSet hφ (fun k ↦ (hbase k).1)
    (fun k ↦ (hbase k).2.2) hε₀
    (by simpa only [add_zero] using
      (tendsto_potentialOsc_dyadic_zero hφ hε₀ 6).add tendsto_one_div_add_atTop_nhds_zero_nat)
    hS_birk hm_div_n

/-- Whenever `birkhoffLevelSet f φ α` is nonempty on a compact Borel metric space, Krylov–Bogolyubov
averaging produces an invariant probability measure in `invMeasureLevelSet f φ α`. -/
theorem invMeasureLevelSet_nonempty_of_birkhoffLevelSet_nonempty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ) {α : ℝ}
    (hK : (birkhoffLevelSet f φ α).Nonempty) :
    (invMeasureLevelSet f φ α).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hK
  rw [mem_birkhoffLevelSet] at hx₀
  let μSeq : ℕ → ProbabilityMeasure X := fun k ↦
    ⟨ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (k + 1),
        Measure.dirac (f^[i] x₀), ⟨by
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hk_pos.le),
        inv_mul_cancel₀ hk_pos.ne', ENNReal.ofReal_one]⟩⟩
  have hint_μ : ∀ (k : ℕ) (g : X → ℝ), Continuous g →
      ∫ y, g y ∂(μSeq k : Measure X) = birkhoffAverage ℝ f g (k + 1) x₀ := fun k g hg ↦ by
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    change ∫ y, g y ∂(ENNReal.ofReal (((k + 1 : ℕ) : ℝ)⁻¹) •
      ∑ i ∈ Finset.range (k + 1), Measure.dirac (f^[i] x₀)) = _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hk_pos.le), smul_eq_mul,
      integral_finsetSum_measure fun i _ ↦
        hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_dirac' g (f^[i] x₀) hg.stronglyMeasurable
  obtain ⟨ν, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt (u := μSeq) (f := atTop) (by simp)
  obtain ⟨ℱ, hℱ_le, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hν_inv : MeasurePreserving f (ν : Measure X) (ν : Measure X) := by
    have : IsProbabilityMeasure ((ν : Measure X).map f) :=
      ⟨by rw [Measure.map_apply hf.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨hf.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun gb ↦ ?_⟩
    rw [integral_map hf.aemeasurable gb.continuous.aestronglyMeasurable]
    let gbf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨gb ∘ f, gb.continuous.comp hf⟩
    have hlim1 : Tendsto (fun k ↦ ∫ y, gbf y ∂(μSeq k : Measure X)) ℱ
        (𝓝 (∫ y, gbf y ∂(ν : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hℱ_lim) gbf
    have hlim2 : Tendsto (fun k ↦ ∫ y, gb y ∂(μSeq k : Measure X)) ℱ
        (𝓝 (∫ y, gb y ∂(ν : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hℱ_lim) gb
    have hdiff : Tendsto
        (fun k ↦ (∫ y, (gb ∘ f) y ∂(μSeq k : Measure X)) - ∫ y, gb y ∂(μSeq k : Measure X))
        ℱ (𝓝 ((∫ y, (gb ∘ f) y ∂(ν : Measure X)) - ∫ y, gb y ∂(ν : Measure X))) :=
      hlim1.sub hlim2
    have hzero : Tendsto
        (fun k ↦ (∫ y, (gb ∘ f) y ∂(μSeq k : Measure X)) - ∫ y, gb y ∂(μSeq k : Measure X))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ 2 * ‖gb‖ / ((k + 1 : ℕ) : ℝ)) (fun k ↦ ?_)
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
      rw [Real.norm_eq_abs, hint_μ k (gb ∘ f) (gb.continuous.comp hf), hint_μ k gb gb.continuous]
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib,
        Function.comp_apply]
      have hstep : ∀ i : ℕ, gb (f (f^[i] x₀)) = gb (f^[i + 1] x₀) := fun i ↦ by
        rw [Function.iterate_succ_apply']
      simp_rw [hstep]
      rw [Finset.sum_range_sub (fun i ↦ gb (f^[i] x₀)) (k + 1), abs_mul, abs_inv, Nat.abs_cast,
        inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      linarith [abs_sub (gb (f^[k + 1] x₀)) (gb (f^[0] x₀)),
        (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm (f^[k + 1] x₀),
        (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm (f^[0] x₀)]
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (hzero.mono_left hℱ_le))
  have hν_φ : ∫ y, φ y ∂(ν : Measure X) = α := by
    let φb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
    have h1 : Tendsto (fun k ↦ ∫ y, φ y ∂(μSeq k : Measure X)) ℱ (𝓝 (∫ y, φ y ∂(ν : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hℱ_lim) φb
    have h2 : Tendsto (fun k ↦ ∫ y, φ y ∂(μSeq k : Measure X)) atTop (𝓝 α) :=
      (hx₀.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ (hint_μ k φ hφ).symm
    exact tendsto_nhds_unique h1 (h2.mono_left hℱ_le)
  exact ⟨ν, mem_invMeasureLevelSet.mpr ⟨hν_inv, hν_φ⟩⟩

/-- Under `Dynamics.HasSpecification f`, `invMeasureLevelSet f φ α` and `birkhoffLevelSet f φ α`
are simultaneously nonempty or simultaneously empty. -/
theorem invMeasureLevelSet_nonempty_iff_birkhoffLevelSet_nonempty
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) :
    (invMeasureLevelSet f φ α).Nonempty ↔ (birkhoffLevelSet f φ α).Nonempty :=
  ⟨birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty hf hspec hφ,
    invMeasureLevelSet_nonempty_of_birkhoffLevelSet_nonempty hf hφ⟩

private lemma scalePot_le_bowenPotCrit_add_of_stage
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hψ_nn : ∀ x, 0 ≤ ψ x) {α ε C_rate : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 10))
    (hseq : ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ (n m : ℕ → ℕ) (S : ℕ → Finset X),
      (∀ k, 1 ≤ n k ∧ (S k).Nonempty ∧ IsSpecGap f ((2 * ε) / 2 ^ (k + 7)) (m k)) ∧
      Tendsto (fun k : ℕ ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0) ∧
      (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y →
        9 * (2 * ε) / 8 < Dynamics.bowenDist f (n k) x y) ∧
      (∀ k, ∀ x ∈ S k,
        |birkhoffAverage ℝ f φ (n k) x - α| <
          potentialOsc φ ((2 * ε) / 2 ^ (k + 6)) + 1 / ((k : ℝ) + 1)) ∧
      (∀ k, Real.exp ((n k : ℝ) * (C_rate - 4 * γ)) ≤
        moranStagePartSum f ψ (2 * ε) (n k) (S k))) :
    (C_rate : EReal) ≤
      bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ +
        ((potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε)) : ℝ) : EReal) := by
  let ε₀ : ℝ := 2 * ε
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith [hε.1]
  have hε₀_lt : ε₀ < 1 / 5 := by dsimp [ε₀]; linarith [hε.2]
  have hε₀_half : ε₀ / 2 = ε := by dsimp [ε₀]; ring
  have h5ε₀ : 5 * ε₀ = 10 * ε := by dsimp [ε₀]; ring
  have hrate : ∀ m : ℕ,
      ((C_rate - 5 / ((m : ℝ) + 2) : ℝ) : EReal) ≤
        bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ +
          ((potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)) : ℝ) : EReal) := fun m ↦ by
    let γ : ℝ := 1 / ((m : ℝ) + 2)
    have hγ : γ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
    obtain ⟨n, s, S, hbase, hm_div_n, hS_sep, hS_birk, hpart⟩ := hseq γ hγ
    have hcrit := (coe_le_bowenPotCrit_of_stage_seq hf hφ hψ hψ_nn hε₀ hε₀_lt hγ.1
      (fun k ↦ (hbase k).1) (fun k ↦ (hbase k).2.1) (fun k ↦ (hbase k).2.2) hm_div_n hS_sep
      (by simpa only [add_zero] using
        (tendsto_potentialOsc_dyadic_zero hφ hε₀ 6).add tendsto_one_div_add_atTop_nhds_zero_nat)
      hS_birk hpart).1
    rw [hε₀_half] at hcrit
    have hle : ((C_rate - 5 / ((m : ℝ) + 2) : ℝ) : EReal) =
        ((C_rate - 5 * γ - potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)) : ℝ) : EReal) +
          ((potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)) : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; dsimp only [γ]; ring
    rw [hle]
    exact add_le_add hcrit le_rfl
  refine (ereal_coe_le_of_sub_div_le hrate).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_))
  rw [h5ε₀]
  exact mul_le_mul_of_nonneg_right
    (potentialOsc_mono hψ (by dsimp only [ε₀]; linarith [hε.1]))
    (log_one_div_pos_mp (by linarith [hε.1]) (by linarith [hε.2])).le

/-- Fixed-scale Proposition 3.5 inequality (Romagnoli entropy, arbitrary continuous `f`):
for `ε ∈ (0, 1 / 10)` and nonnegative continuous `ψ`,
`hRomagnoliScalePot f φ α (10 * ε) ψ ≤
  bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ +
    potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε))`. -/
theorem hRomagnoliScalePot_le_bowenPotCrit_add
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 10))
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    hRomagnoliScalePot f φ α (10 * ε) ψ ≤
      bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ +
        ((potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε)) : ℝ) : EReal) := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | _
  · exact bot_le
  obtain ⟨C_rate, hy_lt, hC_lt⟩ := EReal.exists_between_coe_real hy
  rw [hRomagnoliScalePot_def, lt_iSup_iff] at hC_lt
  obtain ⟨μ, hC_lt⟩ := hC_lt
  rw [lt_iSup_iff] at hC_lt
  obtain ⟨hμ, hC_lt⟩ := hC_lt
  have h52 : (10 * ε) = 5 * (2 * ε) := by ring
  rw [h52] at hC_lt
  refine hy_lt.le.trans (scalePot_le_bowenPotCrit_add_of_stage hf hφ hψ hψ_nn hε fun γ hγ ↦ ?_)
  exact exists_moran_stage_seq_romagnoli hf hspec hφ hψ (by linarith [hε.1]) hγ hμ hC_lt.le

/-- Fixed-scale Proposition 3.5 inequality (partition entropy, homeomorphism `e : X ≃ₜ X`):
for `ε ∈ (0, 1 / 10)` and nonnegative continuous `ψ`,
`hScalePot ⇑e φ α (10 * ε) ψ ≤
  bowenPotCrit ⇑e (birkhoffLevelSet ⇑e φ α) ε ψ +
    potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε))`. -/
theorem hScalePot_le_bowenPotCrit_add_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 10))
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    hScalePot (e : X → X) φ α (10 * ε) ψ ≤
      bowenPotCrit (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ε ψ +
        ((potentialOsc ψ (10 * ε) * Real.log (1 / (10 * ε)) : ℝ) : EReal) := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | _
  · exact bot_le
  obtain ⟨C_rate, hy_lt, hC_lt⟩ := EReal.exists_between_coe_real hy
  rw [hScalePot_def, lt_iSup_iff] at hC_lt
  obtain ⟨μ, hC_lt⟩ := hC_lt
  rw [lt_iSup_iff] at hC_lt
  obtain ⟨hμ, hC_lt⟩ := hC_lt
  have h52 : (10 * ε) = 5 * (2 * ε) := by ring
  rw [h52] at hC_lt
  refine hy_lt.le.trans (scalePot_le_bowenPotCrit_add_of_stage e.continuous hφ hψ hψ_nn hε
    fun γ hγ ↦ ?_)
  exact exists_moran_stage_seq_homeomorph e hspec hφ hψ (by linarith [hε.1]) hγ hμ hC_lt.le

/-- **Proposition 3.5, upper Romagnoli version**: on a compact Borel metric
space with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and continuous
observables `φ, ψ : X → ℝ`,
`hRomagnoliUpperMetricMeanDimPot f φ α ψ ≤
  bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ`. -/
theorem hRomagnoliUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hRomagnoliUpperMetricMeanDimPot f φ α ψ ≤
      bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ := by
  rcases (invMeasureLevelSet f φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hRomagnoliScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mp hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hRomagnoliUpperMetricMeanDimPot_def, limsup_congr hev, limsup_const]
    exact bot_le
  · have hK_ne : (birkhoffLevelSet f φ α).Nonempty :=
      birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty hf hspec hφ hne
    obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_mp hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : hRomagnoliUpperMetricMeanDimPot f φ α ψ' ≤
        bowenUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ' := by
      rw [hRomagnoliUpperMetricMeanDimPot_def, bowenUpperMetricMeanDimPot_def]
      exact limsup_div_log_mul_le_mp (by norm_num : (1 : ℝ) < 10)
        (fun ε ↦ hRomagnoliScalePot f φ α ε ψ')
        (fun ε ↦ bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ')
        (fun ε hε ↦ nonneg_bowenPotCrit_of_nonempty hK_ne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' (10 * ε)) (tendsto_potentialOsc_ten_mul_zero hψ'_cont)
        (fun ε hε ↦ hRomagnoliScalePot_le_bowenPotCrit_add hf hspec hφ α hε hψ'_cont hψ'_nn)
    rw [hψ_eq, hRomagnoliUpperMetricMeanDimPot_add_const f φ α hψ'_cont (-C),
      bowenUpperMetricMeanDimPot_add_const]
    exact add_le_add hnn_le le_rfl

/-- **Proposition 3.5, lower Romagnoli version**: on a compact Borel metric
space with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and continuous
observables `φ, ψ : X → ℝ`,
`hRomagnoliLowerMetricMeanDimPot f φ α ψ ≤
  bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ`. -/
theorem hRomagnoliLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hRomagnoliLowerMetricMeanDimPot f φ α ψ ≤
      bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ := by
  rcases (invMeasureLevelSet f φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hRomagnoliScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mp hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hRomagnoliLowerMetricMeanDimPot_def, liminf_congr hev, liminf_const]
    exact bot_le
  · have hK_ne : (birkhoffLevelSet f φ α).Nonempty :=
      birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty hf hspec hφ hne
    obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_mp hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : hRomagnoliLowerMetricMeanDimPot f φ α ψ' ≤
        bowenLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ' := by
      rw [hRomagnoliLowerMetricMeanDimPot_def, bowenLowerMetricMeanDimPot_def]
      exact liminf_div_log_mul_le_mp (by norm_num : (1 : ℝ) < 10)
        (fun ε ↦ hRomagnoliScalePot f φ α ε ψ')
        (fun ε ↦ bowenPotCrit f (birkhoffLevelSet f φ α) ε ψ')
        (fun ε hε ↦ nonneg_bowenPotCrit_of_nonempty hK_ne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' (10 * ε)) (tendsto_potentialOsc_ten_mul_zero hψ'_cont)
        (fun ε hε ↦ hRomagnoliScalePot_le_bowenPotCrit_add hf hspec hφ α hε hψ'_cont hψ'_nn)
    rw [hψ_eq, hRomagnoliLowerMetricMeanDimPot_add_const f φ α hψ'_cont (-C),
      bowenLowerMetricMeanDimPot_add_const]
    exact add_le_add hnn_le le_rfl

/-- **Proposition 3.5, upper partition version for homeomorphisms**:
on a compact Borel metric space with homeomorphism `e : X ≃ₜ X` satisfying
`Dynamics.HasSpecification ⇑e` and continuous `φ, ψ : X → ℝ`,
`hUpperMetricMeanDimPot ⇑e φ α ψ ≤ bowenUpperMetricMeanDimPot ⇑e (birkhoffLevelSet ⇑e φ α) ψ`. -/
theorem hUpperMetricMeanDimPot_le_bowenUpperMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hUpperMetricMeanDimPot (e : X → X) φ α ψ ≤
      bowenUpperMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ := by
  rcases (invMeasureLevelSet (e : X → X) φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hScalePot (e : X → X) φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mp hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hUpperMetricMeanDimPot_def, limsup_congr hev, limsup_const]
    exact bot_le
  · have hK_ne : (birkhoffLevelSet (e : X → X) φ α).Nonempty :=
      birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty e.continuous hspec hφ hne
    obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_mp hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : hUpperMetricMeanDimPot (e : X → X) φ α ψ' ≤
        bowenUpperMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ' := by
      rw [hUpperMetricMeanDimPot_def, bowenUpperMetricMeanDimPot_def]
      exact limsup_div_log_mul_le_mp (by norm_num : (1 : ℝ) < 10)
        (fun ε ↦ hScalePot (e : X → X) φ α ε ψ')
        (fun ε ↦ bowenPotCrit (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ε ψ')
        (fun ε hε ↦ nonneg_bowenPotCrit_of_nonempty hK_ne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' (10 * ε)) (tendsto_potentialOsc_ten_mul_zero hψ'_cont)
        (fun ε hε ↦ hScalePot_le_bowenPotCrit_add_homeomorph e hspec hφ α hε hψ'_cont hψ'_nn)
    rw [hψ_eq, hUpperMetricMeanDimPot_add_const (e : X → X) φ α hψ'_cont (-C),
      bowenUpperMetricMeanDimPot_add_const]
    exact add_le_add hnn_le le_rfl

/-- **Proposition 3.5, lower partition version for homeomorphisms**:
on a compact Borel metric space with homeomorphism `e : X ≃ₜ X` satisfying
`Dynamics.HasSpecification ⇑e` and continuous `φ, ψ : X → ℝ`,
`hLowerMetricMeanDimPot ⇑e φ α ψ ≤ bowenLowerMetricMeanDimPot ⇑e (birkhoffLevelSet ⇑e φ α) ψ`. -/
theorem hLowerMetricMeanDimPot_le_bowenLowerMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (hspec : Dynamics.HasSpecification (e : X → X))
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hLowerMetricMeanDimPot (e : X → X) φ α ψ ≤
      bowenLowerMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ := by
  rcases (invMeasureLevelSet (e : X → X) φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hScalePot (e : X → X) φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mp hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hLowerMetricMeanDimPot_def, liminf_congr hev, liminf_const]
    exact bot_le
  · have hK_ne : (birkhoffLevelSet (e : X → X) φ α).Nonempty :=
      birkhoffLevelSet_nonempty_of_invMeasureLevelSet_nonempty e.continuous hspec hφ hne
    obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_mp hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : hLowerMetricMeanDimPot (e : X → X) φ α ψ' ≤
        bowenLowerMetricMeanDimPot (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ψ' := by
      rw [hLowerMetricMeanDimPot_def, bowenLowerMetricMeanDimPot_def]
      exact liminf_div_log_mul_le_mp (by norm_num : (1 : ℝ) < 10)
        (fun ε ↦ hScalePot (e : X → X) φ α ε ψ')
        (fun ε ↦ bowenPotCrit (e : X → X) (birkhoffLevelSet (e : X → X) φ α) ε ψ')
        (fun ε hε ↦ nonneg_bowenPotCrit_of_nonempty hK_ne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε ↦ potentialOsc ψ' (10 * ε)) (tendsto_potentialOsc_ten_mul_zero hψ'_cont)
        (fun ε hε ↦ hScalePot_le_bowenPotCrit_add_homeomorph e hspec hφ α hε hψ'_cont hψ'_nn)
    rw [hψ_eq, hLowerMetricMeanDimPot_add_const (e : X → X) φ α hψ'_cont (-C),
      bowenLowerMetricMeanDimPot_add_const]
    exact add_le_add hnn_le le_rfl

end Proposition35

end Papers.arxiv_2407_15027
