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

public import Papers.arxiv_2407_15027.LevelSets
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MisiurewiczFixedScale
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension

/-!
# Variational Measure-Entropy Functionals and Proposition 3.2

This module formalizes under standard Lean axioms:
1. The variational measure-entropy functionals (§2.5), including both small-diameter partition
   entropy and Romagnoli small-diameter open-cover entropy formulations, together with their
   constant-shift covariance identities.
2. Proposition 3.2 (`main.tex` lines 450–499, both upper and lower versions), proving
   `packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤ lambdaUpperMetricMeanDimPot f φ α ψ`
   and
   `packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤ lambdaLowerMetricMeanDimPot f φ α ψ`
   via horizon-grouped packing estimates against `gammaUpperScale` combined with specification
   block-gluing from `gammaUpperScale` to `gammaScale`.

## Main declarations

- `Papers.arxiv_2407_15027.invMeasureLevelSet`,
  `Papers.arxiv_2407_15027.romagnoliSmallDiamEntropy`,
  `Papers.arxiv_2407_15027.hScalePot`, `Papers.arxiv_2407_15027.hRomagnoliScalePot`,
  `Papers.arxiv_2407_15027.hUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hLowerMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hRomagnoliUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hRomagnoliLowerMetricMeanDimPot`: variational measure-entropy
  functionals (§2.5).
- `Papers.arxiv_2407_15027.packingPotCrit_le_gammaUpperScale`: unconditional horizon-grouped
  packing bound on compact pseudometric spaces.
- `Papers.arxiv_2407_15027.gammaUpperScale_two_mul_le_gammaScale_of_nonneg`: specification
  block-gluing comparison between `limsup`-horizon and `liminf`-horizon separated pressures.
- `Papers.arxiv_2407_15027.packingUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.packingLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot`:
  Proposition 3.2 (upper and lower).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §2.5 (`main.tex` lines 366–382).
- §3, Proposition 3.2 (`main.tex` lines 450–499).

## Formalization Notes

- In the proof of Proposition 3.2 (`main.tex` lines 469–482), `packingPotPremeasure` takes a
  supremum over countable disjoint closed Bowen-ball packings with **variable** horizons `n_p ≥ N`
  rather than a single fixed horizon `n`, so bounding `packingPotLim` requires summing over all
  horizons `n ≥ N` (`packingPotCrit_le_gammaUpperScale`, involving `limsup_{n → ∞}`) and then using
  `Dynamics.HasSpecification f` (assumed via Theorem 1.1) to glue separated blocks across arbitrary
  large horizons (`gammaUpperScale_two_mul_le_gammaScale_of_nonneg`). Line 478 also has a harmless
  notation typo `\Lambda_\varphi^\psi` for `\Gamma_\varphi^\psi`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Topology Bornology ENNReal MeasureTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Private `EReal` Rescaling Helpers -/

section PrivateHelpers

private noncomputable def addRealIsoPackLevel (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private noncomputable def mulPosRealIsoPackLevel (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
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

private lemma log_one_div_pos_packLevel {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma ereal_add_div_pos_packLevel (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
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

private lemma limsup_div_log_add_const_packLevel (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    limsup (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_packLevel (M ε) c (log_one_div_pos_packLevel hε.1 hε.2)]
  rw [limsup_congr hev]
  exact ((addRealIsoPackLevel c).limsup_apply).symm

private lemma liminf_div_log_add_const_packLevel (M G : ℝ → EReal) (c : ℝ)
    (hG : ∀ ε ∈ Ioo (0 : ℝ) 1, G ε = M ε + ((c * Real.log (1 / ε) : ℝ) : EReal)) :
    liminf (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) + (c : EReal) := by
  have hev : (fun ε : ℝ ↦ G ε / (Real.log (1 / ε) : EReal)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ M ε / (Real.log (1 / ε) : EReal) + (c : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [hG ε hε, ereal_add_div_pos_packLevel (M ε) c (log_one_div_pos_packLevel hε.1 hε.2)]
  rw [liminf_congr hev]
  exact ((addRealIsoPackLevel c).liminf_apply).symm

private lemma map_mul_nhdsGT_zero_packLevel {k : ℝ} (hk : 0 < k) :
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

private lemma ereal_div_le_mul_div_pos_packLevel {a : EReal} (ha : 0 ≤ a) {d₁ d₂ c : ℝ}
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

private lemma log_ratio_two_mul_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε)
    (h2ε : 2 * ε < Real.exp (-(1 + 1 / δ) * Real.log 2)) :
    Real.log (1 / ε) ≤ (1 + δ) * Real.log (1 / (2 * ε)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδlog2_pos : 0 < δ * Real.log 2 := mul_pos hδ hlog2_pos
  have hlog_gt : (1 + 1 / δ) * Real.log 2 < Real.log (1 / (2 * ε)) := by
    have h1 := Real.log_lt_log (by linarith) h2ε
    rw [Real.log_exp] at h1
    rw [one_div (2 * ε), Real.log_inv]
    linarith
  have hlog_id : Real.log (1 / ε) = Real.log (1 / (2 * ε)) + Real.log 2 := by
    rw [one_div ε, one_div (2 * ε), Real.log_inv, Real.log_inv,
      Real.log_mul two_pos.ne' hε0.ne', neg_add]
    ring
  have hmul_δ : Real.log 2 < δ * Real.log (1 / (2 * ε)) := by
    have := mul_lt_mul_of_pos_left hlog_gt hδ
    have hsimpl : δ * ((1 + 1 / δ) * Real.log 2) = δ * Real.log 2 + Real.log 2 := by
      field_simp [hδ.ne']
    linarith
  linarith

private lemma tendsto_one_add_mul_ereal_packLevel {L : EReal} (hL : 0 ≤ L) :
    Tendsto (fun m : ℕ ↦ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L) atTop (𝓝 L) := by
  rcases eq_top_or_lt_top L with rfl | hL_top
  · exact tendsto_const_nhds.congr fun m ↦
      (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, L = r := by
      cases h : L with
      | top => exact (hL_top.ne h).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le hL).ne' h).elim
      | coe r => exact ⟨r, rfl⟩
    rw [hr]
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).mul (tendsto_const_nhds (x := r))
    exact ((continuous_coe_real_ereal.tendsto r).comp hlim).congr fun _ ↦ by
      simp only [Function.comp_apply, EReal.coe_mul]

private lemma limsup_div_log_two_mul_le (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ B ε)
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), A (2 * ε) ≤ B ε) :
    limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hcomp : limsup (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    calc limsup ((fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) ∘ fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0)
        = limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal))
            (Filter.map (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0)) := by
          simp only [Filter.limsup, Filter.map_map]
      _ = limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
          rw [map_mul_nhdsGT_zero_packLevel two_pos]
  rw [← hcomp]
  have hRHS_nn : 0 ≤ limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
    have hd := log_one_div_pos_packLevel hε.1 (by linarith [hε.2])
    exact EReal.div_nonneg (hB_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      limsup (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) *
          limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / 2) (Real.exp (-(1 + 1 / δ) * Real.log 2) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    change limsup (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) ≤
      (mulPosRealIsoPackLevel (1 + δ) (by positivity))
        (limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0))
    rw [(mulPosRealIsoPackLevel (1 + δ) (by positivity)).limsup_apply]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε2 : ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hd₁ : 0 < Real.log (1 / (2 * ε)) :=
      log_one_div_pos_packLevel (by linarith [hε.1]) (by linarith [hε2.2])
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_packLevel hε.1 (by linarith [hε2.2])
    have hle1 : A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal) ≤
        B ε / (Real.log (1 / (2 * ε)) : EReal) :=
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hε2)
    have h2ε_lt : 2 * ε < Real.exp (-(1 + 1 / δ) * Real.log 2) := by
      have := hε.2.trans_le (min_le_right _ _)
      linarith
    exact hle1.trans (ereal_div_le_mul_div_pos_packLevel (hB_nn ε hε2) hd₁ hd₂ (by positivity)
      (log_ratio_two_mul_le hδ hε.1 h2ε_lt))
  exact ge_of_tendsto (tendsto_one_add_mul_ereal_packLevel hRHS_nn) (Eventually.of_forall hstep)

private lemma liminf_div_log_two_mul_le (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), 0 ≤ B ε)
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), A (2 * ε) ≤ B ε) :
    liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hcomp : liminf (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    calc liminf ((fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) ∘ fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0)
        = liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal))
            (Filter.map (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0)) := by
          simp only [Filter.liminf, Filter.map_map]
      _ = liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
          rw [map_mul_nhdsGT_zero_packLevel two_pos]
  rw [← hcomp]
  have hRHS_nn : 0 ≤ liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with ε hε
    have hd := log_one_div_pos_packLevel hε.1 (by linarith [hε.2])
    exact EReal.div_nonneg (hB_nn ε hε) (EReal.coe_nonneg.mpr hd.le)
  have hstep : ∀ m : ℕ,
      liminf (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) ≤
        ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) *
          liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let η : ℝ := min (1 / 2) (Real.exp (-(1 + 1 / δ) * Real.log 2) / 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    change liminf (fun ε : ℝ ↦ A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal)) (𝓝[>] 0) ≤
      (mulPosRealIsoPackLevel (1 + δ) (by positivity))
        (liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0))
    rw [(mulPosRealIsoPackLevel (1 + δ) (by positivity)).liminf_apply]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with ε hε
    have hε2 : ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hd₁ : 0 < Real.log (1 / (2 * ε)) :=
      log_one_div_pos_packLevel (by linarith [hε.1]) (by linarith [hε2.2])
    have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_packLevel hε.1 (by linarith [hε2.2])
    have hle1 : A (2 * ε) / (Real.log (1 / (2 * ε)) : EReal) ≤
        B ε / (Real.log (1 / (2 * ε)) : EReal) :=
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hε2)
    have h2ε_lt : 2 * ε < Real.exp (-(1 + 1 / δ) * Real.log 2) := by
      have := hε.2.trans_le (min_le_right _ _)
      linarith
    exact hle1.trans (ereal_div_le_mul_div_pos_packLevel (hB_nn ε hε2) hd₁ hd₂ (by positivity)
      (log_ratio_two_mul_le hδ hε.1 h2ε_lt))
  exact ge_of_tendsto (tendsto_one_add_mul_ereal_packLevel hRHS_nn) (Eventually.of_forall hstep)

end PrivateHelpers

/-! ## Section 1: Variational Measure-Entropy Functionals (§2.5) -/

section MeasureEntropyDefs

variable {X : Type*} [MeasurableSpace X]

/-- Invariant probability measure level set
$\mathcal{M}_f(X, \varphi, \alpha) = \{\mu \in \mathcal{M}_f(X) : \int \varphi \, d\mu = \alpha\}$.
-/
def invMeasureLevelSet (f : X → X) (φ : X → ℝ) (α : ℝ) :
    Set (ProbabilityMeasure X) :=
  {μ : ProbabilityMeasure X |
    MeasurePreserving f (μ : Measure X) (μ : Measure X) ∧ ∫ x, φ x ∂(μ : Measure X) = α}

/-- Definitional unfolding of `invMeasureLevelSet`. -/
lemma invMeasureLevelSet_def (f : X → X) (φ : X → ℝ) (α : ℝ) :
    invMeasureLevelSet f φ α =
      {μ : ProbabilityMeasure X |
        MeasurePreserving f (μ : Measure X) (μ : Measure X) ∧
          ∫ x, φ x ∂(μ : Measure X) = α} := by rfl

/-- Membership characterization for `invMeasureLevelSet`. -/
@[simp] theorem mem_invMeasureLevelSet {f : X → X} {φ : X → ℝ} {α : ℝ}
    {μ : ProbabilityMeasure X} :
    μ ∈ invMeasureLevelSet f φ α ↔
      MeasurePreserving f (μ : Measure X) (μ : Measure X) ∧ ∫ x, φ x ∂(μ : Measure X) = α :=
  Iff.rfl

end MeasureEntropyDefs

section VariationalDimensions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Small-diameter Romagnoli open-cover entropy at scale `ε`: infimum over finite open covers `𝒰`
of `Set.univ` whose elements are bounded of diameter `< ε` of
`ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰)`. -/
noncomputable def romagnoliSmallDiamEntropy (f : X → X) (μ : Measure X) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (𝒰 : Finset (Set X))
    (_ : Dynamics.IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
      ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < ε),
    ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ (𝒰 : Set (Set X)))

/-- Definitional unfolding of `romagnoliSmallDiamEntropy`. -/
lemma romagnoliSmallDiamEntropy_def (f : X → X) (μ : Measure X) (ε : ℝ) :
    romagnoliSmallDiamEntropy f μ ε =
      ⨅ (𝒰 : Finset (Set X))
        (_ : Dynamics.IsOpenCover Set.univ (𝒰 : Set (Set X)) ∧
          ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < ε),
        ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ (𝒰 : Set (Set X))) := by rfl

/-- Any finite open cover `𝒰` of `Set.univ` with bounded elements of diameter `< ε` bounds
`romagnoliSmallDiamEntropy f μ ε` from above. -/
theorem romagnoliSmallDiamEntropy_le_of_openCover (f : X → X) (μ : Measure X) {ε : ℝ}
    {𝒰 : Finset (Set X)} (hcov : Dynamics.IsOpenCover Set.univ (𝒰 : Set (Set X)))
    (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < ε) :
    romagnoliSmallDiamEntropy f μ ε ≤
      ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ (𝒰 : Set (Set X))) :=
  iInf₂_le 𝒰 ⟨hcov, hdiam⟩

/-- Antitonicity of `romagnoliSmallDiamEntropy` in the diameter scale `ε`. -/
theorem romagnoliSmallDiamEntropy_anti (f : X → X) (μ : Measure X) :
    Antitone (romagnoliSmallDiamEntropy f μ) := fun _ _ hε ↦
  le_iInf₂ fun _ ⟨hcov, hdiam⟩ ↦ romagnoliSmallDiamEntropy_le_of_openCover f μ hcov
    fun U hU ↦ ⟨(hdiam U hU).1, (hdiam U hU).2.trans_le hε⟩

/-- Scale variational pressure with small-diameter partition entropy:
$\sup_{\mu \in \mathcal{M}_f(X, \varphi, \alpha)}
(\inf_{\mathrm{diam}\,\xi < \varepsilon} h_\mu(f, \xi) + \log(1/\varepsilon) \int \psi \, d\mu)$. -/
noncomputable def hScalePot (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) : EReal :=
  ⨆ μ ∈ invMeasureLevelSet f φ α,
    ((Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal))

/-- Definitional unfolding of `hScalePot`. -/
lemma hScalePot_def (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    hScalePot f φ α ε ψ =
      ⨆ μ ∈ invMeasureLevelSet f φ α,
        ((Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) := by rfl

/-- Scale variational pressure with Romagnoli small-diameter open-cover entropy:
$\sup_{\mu \in \mathcal{M}_f(X, \varphi, \alpha)}
(\inf_{\mathrm{diam}\,\mathcal{U} < \varepsilon} h_\mu^+(f, \mathcal{U}) +
\log(1/\varepsilon) \int \psi \, d\mu)$. -/
noncomputable def hRomagnoliScalePot (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) : EReal :=
  ⨆ μ ∈ invMeasureLevelSet f φ α,
    ((romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal))

/-- Definitional unfolding of `hRomagnoliScalePot`. -/
lemma hRomagnoliScalePot_def (f : X → X) (φ : X → ℝ) (α ε : ℝ) (ψ : X → ℝ) :
    hRomagnoliScalePot f φ α ε ψ =
      ⨆ μ ∈ invMeasureLevelSet f φ α,
        ((romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) := by rfl

/-- Lower bound on `hScalePot` from any `μ ∈ invMeasureLevelSet f φ α`. -/
theorem le_hScalePot {f : X → X} {φ : X → ℝ} {α ε : ℝ} {ψ : X → ℝ} {μ : ProbabilityMeasure X}
    (hμ : μ ∈ invMeasureLevelSet f φ α) :
    (Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal) ≤
        hScalePot f φ α ε ψ :=
  le_iSup₂ (f := fun (ν : ProbabilityMeasure X) (_ : ν ∈ invMeasureLevelSet f φ α) ↦
    (Dynamics.smallDiamPartitionEntropy f (ν : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal)) μ hμ

/-- Lower bound on `hRomagnoliScalePot` from any `μ ∈ invMeasureLevelSet f φ α`. -/
theorem le_hRomagnoliScalePot {f : X → X} {φ : X → ℝ} {α ε : ℝ} {ψ : X → ℝ}
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invMeasureLevelSet f φ α) :
    (romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal) ≤
        hRomagnoliScalePot f φ α ε ψ :=
  le_iSup₂ (f := fun (ν : ProbabilityMeasure X) (_ : ν ∈ invMeasureLevelSet f φ α) ↦
    (romagnoliSmallDiamEntropy f (ν : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal)) μ hμ

/-- Upper variational measure-entropy metric mean dimension with potential
$\mathrm{H}_\varphi \overline{\mathrm{mdim}}_M(f, K_\alpha, d, \psi)$ (`main.tex` lines 375–376). -/
noncomputable def hUpperMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `hUpperMetricMeanDimPot`. -/
lemma hUpperMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    hUpperMetricMeanDimPot f φ α ψ =
      limsup (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Lower variational measure-entropy metric mean dimension with potential
$\mathrm{H}_\varphi \underline{\mathrm{mdim}}_M(f, K_\alpha, d, \psi)$ (`main.tex` lines 377–378).
-/
noncomputable def hLowerMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) : EReal :=
  liminf (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `hLowerMetricMeanDimPot`. -/
lemma hLowerMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    hLowerMetricMeanDimPot f φ α ψ =
      liminf (fun ε : ℝ ↦ hScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by rfl

/-- Upper Romagnoli variational measure-entropy metric mean dimension with potential. -/
noncomputable def hRomagnoliUpperMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `hRomagnoliUpperMetricMeanDimPot`. -/
lemma hRomagnoliUpperMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    hRomagnoliUpperMetricMeanDimPot f φ α ψ =
      limsup (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rfl

/-- Lower Romagnoli variational measure-entropy metric mean dimension with potential. -/
noncomputable def hRomagnoliLowerMetricMeanDimPot (f : X → X) (φ : X → ℝ) (α : ℝ)
    (ψ : X → ℝ) : EReal :=
  liminf (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0)

/-- Definitional unfolding of `hRomagnoliLowerMetricMeanDimPot`. -/
lemma hRomagnoliLowerMetricMeanDimPot_def (f : X → X) (φ : X → ℝ) (α : ℝ) (ψ : X → ℝ) :
    hRomagnoliLowerMetricMeanDimPot f φ α ψ =
      liminf (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  rfl

private lemma integrable_of_continuous_compact [CompactSpace X] [OpensMeasurableSpace X]
    {ψ : X → ℝ} (hψ : Continuous ψ) (μ : Measure X) [IsProbabilityMeasure μ] : Integrable ψ μ := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact Integrable.of_bound hψ.measurable.aestronglyMeasurable 0
      (Eventually.of_forall fun x ↦ isEmptyElim x)
  · obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    exact Integrable.of_bound hψ.measurable.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC (ψ x) ⟨x, mem_univ x, rfl⟩)

/-- Constant-shift identity for `hScalePot` on a compact space with continuous `ψ`. -/
theorem hScalePot_add_const [CompactSpace X] [OpensMeasurableSpace X] (f : X → X) (φ : X → ℝ)
    (α ε : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hScalePot f φ α ε (fun x ↦ ψ x + c) =
      hScalePot f φ α ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let iso := addRealIsoPackLevel k
  change hScalePot f φ α ε (fun x ↦ ψ x + c) = iso (hScalePot f φ α ε ψ)
  rw [hScalePot_def, hScalePot_def, iso.map_iSup]
  congr 1 with μ
  rw [iso.map_iSup]
  congr 1 with _
  have hint : Integrable ψ (μ : Measure X) := integrable_of_continuous_compact hψ (μ : Measure X)
  have hint_add : ∫ x, (ψ x + c) ∂(μ : Measure X) = (∫ x, ψ x ∂(μ : Measure X)) + c := by
    rw [integral_add hint (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, (ψ x + c) ∂(μ : Measure X) : ℝ) : EReal) =
    ((Dynamics.smallDiamPartitionEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) + (k : EReal)
  rw [hint_add, add_assoc, ← EReal.coe_add]
  congr 2; dsimp only [k]; ring

/-- Constant-shift identity for `hRomagnoliScalePot` on a compact space with continuous `ψ`. -/
theorem hRomagnoliScalePot_add_const [CompactSpace X] [OpensMeasurableSpace X] (f : X → X)
    (φ : X → ℝ) (α ε : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hRomagnoliScalePot f φ α ε (fun x ↦ ψ x + c) =
      hRomagnoliScalePot f φ α ε ψ + ((c * Real.log (1 / ε) : ℝ) : EReal) := by
  let k : ℝ := c * Real.log (1 / ε)
  let iso := addRealIsoPackLevel k
  change hRomagnoliScalePot f φ α ε (fun x ↦ ψ x + c) = iso (hRomagnoliScalePot f φ α ε ψ)
  rw [hRomagnoliScalePot_def, hRomagnoliScalePot_def, iso.map_iSup]
  congr 1 with μ
  rw [iso.map_iSup]
  congr 1 with _
  have hint : Integrable ψ (μ : Measure X) := integrable_of_continuous_compact hψ (μ : Measure X)
  have hint_add : ∫ x, (ψ x + c) ∂(μ : Measure X) = (∫ x, ψ x ∂(μ : Measure X)) + c := by
    rw [integral_add hint (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]
  change (romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, (ψ x + c) ∂(μ : Measure X) : ℝ) : EReal) =
    ((romagnoliSmallDiamEntropy f (μ : Measure X) ε : EReal) +
      ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ : Measure X) : ℝ) : EReal)) + (k : EReal)
  rw [hint_add, add_assoc, ← EReal.coe_add]
  congr 2; dsimp only [k]; ring

/-- Constant-shift covariance of `hUpperMetricMeanDimPot`. -/
theorem hUpperMetricMeanDimPot_add_const [CompactSpace X] [OpensMeasurableSpace X] (f : X → X)
    (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hUpperMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      hUpperMetricMeanDimPot f φ α ψ + (c : EReal) :=
  limsup_div_log_add_const_packLevel (fun ε ↦ hScalePot f φ α ε ψ)
    (fun ε ↦ hScalePot f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ hScalePot_add_const f φ α ε hψ c)

/-- Constant-shift covariance of `hLowerMetricMeanDimPot`. -/
theorem hLowerMetricMeanDimPot_add_const [CompactSpace X] [OpensMeasurableSpace X] (f : X → X)
    (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hLowerMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      hLowerMetricMeanDimPot f φ α ψ + (c : EReal) :=
  liminf_div_log_add_const_packLevel (fun ε ↦ hScalePot f φ α ε ψ)
    (fun ε ↦ hScalePot f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ hScalePot_add_const f φ α ε hψ c)

/-- Constant-shift covariance of `hRomagnoliUpperMetricMeanDimPot`. -/
theorem hRomagnoliUpperMetricMeanDimPot_add_const [CompactSpace X] [OpensMeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hRomagnoliUpperMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      hRomagnoliUpperMetricMeanDimPot f φ α ψ + (c : EReal) :=
  limsup_div_log_add_const_packLevel (fun ε ↦ hRomagnoliScalePot f φ α ε ψ)
    (fun ε ↦ hRomagnoliScalePot f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ hRomagnoliScalePot_add_const f φ α ε hψ c)

/-- Constant-shift covariance of `hRomagnoliLowerMetricMeanDimPot`. -/
theorem hRomagnoliLowerMetricMeanDimPot_add_const [CompactSpace X] [OpensMeasurableSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) (c : ℝ) :
    hRomagnoliLowerMetricMeanDimPot f φ α (fun x ↦ ψ x + c) =
      hRomagnoliLowerMetricMeanDimPot f φ α ψ + (c : EReal) :=
  liminf_div_log_add_const_packLevel (fun ε ↦ hRomagnoliScalePot f φ α ε ψ)
    (fun ε ↦ hRomagnoliScalePot f φ α ε (fun x ↦ ψ x + c)) c
    (fun ε _ ↦ hRomagnoliScalePot_add_const f φ α ε hψ c)

end VariationalDimensions

/-! ## Section 2: Proposition 3.2 (`packing ≤ lambda`, Upper and Lower) -/

section Proposition32

variable {X : Type*} [PseudoMetricSpace X]

private lemma isOpen_bowenBall_packLevel {f : X → X} (hf : Continuous f) (n : ℕ) (x : X) (r : ℝ) :
    IsOpen (Dynamics.bowenBall f n x r) := by
  have heq : Dynamics.bowenBall f n x r =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] x) r := by
    ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball

private lemma card_le_of_isMetricSeparated_packLevel [CompactSpace X] {f : X → X}
    (hf : Continuous f) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ E : Finset X, Dynamics.IsMetricSeparated f Set.univ n ε E → E.card ≤ M := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun E hE ↦ Dynamics.card_le_one_of_isMetricSeparated_zero hE⟩
  · obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
      (fun z : X ↦ Dynamics.bowenBall f n z (ε / 2))
      (fun z ↦ isOpen_bowenBall_packLevel hf n z (ε / 2))
      (fun z _ ↦ mem_iUnion.mpr
        ⟨z, by rw [Dynamics.mem_bowenBall_iff]; intro _ _; simpa using half_pos hε⟩)
    refine ⟨F.card, fun E hE ↦ ?_⟩
    have hmap : ∀ x ∈ E, ∃ z ∈ F, x ∈ Dynamics.bowenBall f n z (ε / 2) := fun x _ ↦ by
      obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hFcov (mem_univ x))
      exact ⟨z, hzF, hxz⟩
    choose g hgF hgx using hmap
    refine Finset.card_le_card_of_injOn (fun x ↦ if hx : x ∈ E then g x hx else x)
      (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    · simp only [Finset.mem_coe] at hx ⊢
      rw [dite_eq_left hx]; exact hgF x hx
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

/-- Unconditional horizon-grouped packing bound on compact pseudometric spaces: for continuous
`f : X → X` and `0 < ε`, `packingPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤
  gammaUpperScale f φ α ε ψ`. -/
theorem packingPotCrit_le_gammaUpperScale [CompactSpace X] {f : X → X} (hf : Continuous f)
    (φ : X → ℝ) (α : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : X → ℝ) :
    packingPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤ gammaUpperScale f φ α ε ψ := by
  classical
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  rcases eq_top_or_lt_top y with rfl | _
  · exact le_top
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨s, hrs, hs_lt⟩ := EReal.exists_between_coe_real hr_lt
  have hrs_real : r < s := EReal.coe_lt_coe_iff.mp hrs
  let s₁ : ℝ := (r + s) / 2
  have hrs₁ : r < s₁ := by dsimp only [s₁]; linarith
  have hs₁s : s₁ < s := by dsimp only [s₁]; linarith
  rw [gammaUpperScale_def, iInf_lt_iff] at hr_gt
  obtain ⟨δ, hr_gt⟩ := hr_gt
  rw [iInf_lt_iff] at hr_gt
  obtain ⟨hδ, hlimsup_lt⟩ := hr_gt
  have hev_lt := eventually_lt_of_limsup_lt hlimsup_lt (by isBoundedDefault)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_lt
  have hsep_bound : ∀ n ≥ max N₀ 1,
      levelSepSum f φ α δ n ε ψ ≤ ENNReal.ofReal (Real.exp (r * (n : ℝ))) := fun n hn ↦ by
    have hn_lt := hN₀ n (le_of_max_le_left hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hn)
    have hn_er : (n : EReal) = ((n : ℝ) : EReal) := (@EReal.coe_natCast n).symm
    rw [hn_er] at hn_lt
    have hlog_lt : (levelSepSum f φ α δ n ε ψ).log < ((r * (n : ℝ) : ℝ) : EReal) := by
      cases hval : (levelSepSum f φ α δ n ε ψ).log with
      | bot => exact EReal.bot_lt_coe _
      | top =>
        rw [hval, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)]
          at hn_lt
        exact (not_top_lt hn_lt).elim
      | coe v =>
        rw [hval, ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ hn_pos] at hn_lt
        exact EReal.coe_lt_coe_iff.mpr hn_lt
    have hexp_nle : ¬ Real.exp (r * (n : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
    have hlog_rhs : (ENNReal.ofReal (Real.exp (r * (n : ℝ)))).log =
        ((r * (n : ℝ) : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal, ite_eq_right hexp_nle, Real.log_exp]
    rw [← hlog_rhs] at hlog_lt
    exact (ENNReal.log_strictMono.lt_iff_lt.mp hlog_lt).le
  let q_geo : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(s₁ - r)))
  have hq_lt1 : q_geo < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have htsum_fin : (∑' n : ℕ, q_geo ^ n) < ⊤ := tsum_geometric_lt_top.mpr hq_lt1
  have hmeas_zero : ∀ k : ℕ, packingPotMeasure f (tailApproxLevelSet f φ α δ k) ε s ψ = 0 :=
    fun k ↦ by
      let G := tailApproxLevelSet f φ α δ k
      let M : ℕ := max (k + 1) (max N₀ 1)
      have hpre_le : packingPotPremeasure f G M ε s₁ ψ ≤ ∑' n : ℕ, q_geo ^ n := by
        rw [packingPotPremeasure_def]
        refine iSup₂_le fun I hI ↦ ?_
        rw [isDisjointClosedBowenPacking_iff] at hI
        have hsigma : (∑' p : I, potWeight f ε s₁ ψ p.1.1 p.1.2) =
            ∑' (n : ℕ) (q : {p : I // p.1.2 = n}), potWeight f ε s₁ ψ q.1.1.1 q.1.1.2 := by
          rw [← Equiv.tsum_eq (Equiv.sigmaFiberEquiv fun p : I ↦ p.1.2), tsum_sigma']
          rfl
        rw [hsigma]
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hnM : M ≤ n
        · have hn1 : 1 ≤ n := (le_of_max_le_right (le_of_max_le_right hnM))
          have hnk : k + 1 ≤ n := le_of_max_le_left hnM
          have hnN : max N₀ 1 ≤ n := le_of_max_le_right hnM
          let Jn := {p : I // p.1.2 = n}
          let ι : Jn ↪ X := ⟨fun q ↦ q.1.1.1, fun q₁ q₂ h12 ↦ by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · exact h12
            · exact q₁.2.trans q₂.2.symm⟩
          have hsep_finset : ∀ S : Finset Jn,
              Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε (S.map ι) := fun S ↦ by
            rw [Dynamics.isMetricSeparated_iff_bowenDist (Nat.pos_of_ne_zero (by omega))]
            refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
            · obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
              have hqG : q.1.1.1 ∈ tailApproxLevelSet f φ α δ k := (hI.2.1 q.1.1 q.1.2).1
              rw [tailApproxLevelSet_def] at hqG
              exact mem_iInter₂.mp hqG n hnk
            · obtain ⟨q₁, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
              obtain ⟨q₂, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
              have hq_ne : q₁.1.1 ≠ q₂.1.1 := fun heq ↦ hne (congrArg Prod.fst heq)
              have hdisj := hI.2.2 q₁.1.2 q₂.1.2 hq_ne
              have hmem2 : q₂.1.1.1 ∈ Dynamics.bowenClosedBall f q₂.1.1.2 q₂.1.1.1 ε := by
                rw [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_self]; exact hε.le
              have hnot1 : ι q₂ ∉ Dynamics.bowenClosedBall f q₁.1.1.2 q₁.1.1.1 ε := fun h1 ↦
                Set.disjoint_left.mp hdisj h1 hmem2
              rw [q₁.2, Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_comm] at hnot1
              exact le_of_not_ge hnot1
          obtain ⟨Bn, hBn⟩ := card_le_of_isMetricSeparated_packLevel hf n hε
          have hfin_Jn : Finite Jn := by
            by_contra hinf
            have : Infinite Jn := not_finite_iff_infinite.mp hinf
            obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq Jn (Bn + 1)
            have hSub := hsep_finset S
            have hUniv : Dynamics.IsMetricSeparated f Set.univ n ε (S.map ι) :=
              Dynamics.isMetricSeparated_iff.mpr
                ⟨subset_univ _, (Dynamics.isMetricSeparated_iff.mp hSub).2⟩
            have hle_B := hBn (S.map ι) hUniv
            rw [Finset.card_map, hScard] at hle_B
            omega
          have : Fintype Jn := Fintype.ofFinite Jn
          let E : Finset X := Finset.univ.map ι
          have htsum_eq : (∑' q : Jn, potWeight f ε s₁ ψ q.1.1.1 q.1.1.2) =
              ∑ x ∈ E, potWeight f ε s₁ ψ x n := by
            rw [tsum_fintype]
            symm
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [q.2]; rfl
          have hfac : (∑ x ∈ E, potWeight f ε s₁ ψ x n) =
              ENNReal.ofReal (Real.exp (-s₁ * (n : ℝ))) * ∑ x ∈ E, potWeight f ε 0 ψ x n := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by simpa using potWeight_mul_factor f ε 0 s₁ ψ x n
          have hgeo_eq : ENNReal.ofReal (Real.exp (-s₁ * (n : ℝ))) *
              ENNReal.ofReal (Real.exp (r * (n : ℝ))) = q_geo ^ n := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
            dsimp only [q_geo]
            rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
            congr 2; ring
          calc (∑' q : Jn, potWeight f ε s₁ ψ q.1.1.1 q.1.1.2)
              = ENNReal.ofReal (Real.exp (-s₁ * (n : ℝ))) * ∑ x ∈ E, potWeight f ε 0 ψ x n :=
                htsum_eq.trans hfac
            _ ≤ ENNReal.ofReal (Real.exp (-s₁ * (n : ℝ))) * levelSepSum f φ α δ n ε ψ :=
                mul_le_mul_right (le_levelSepSum (hsep_finset Finset.univ)) _
            _ ≤ ENNReal.ofReal (Real.exp (-s₁ * (n : ℝ))) *
                  ENNReal.ofReal (Real.exp (r * (n : ℝ))) :=
                mul_le_mul_right (hsep_bound n hnN) _
            _ = q_geo ^ n := hgeo_eq
        · have hemp : IsEmpty {p : I // p.1.2 = n} :=
            ⟨fun q ↦ hnM (q.2 ▸ (hI.2.1 q.1.1 q.1.2).2)⟩
          simp
      have hlim_fin : packingPotLim f G ε s₁ ψ < ⊤ := by
        rw [packingPotLim_eq_iInf]
        exact (iInf_le (fun N ↦ packingPotPremeasure f G N ε s₁ ψ) M).trans_lt
          (hpre_le.trans_lt htsum_fin)
      have hlim_zero : packingPotLim f G ε s ψ = 0 := packingPotLim_eq_zero_of_lt_top hs₁s hlim_fin
      exact nonpos_iff_eq_zero.mp
        ((packingPotMeasure_le_packingPotLim f G ε s ψ).trans_eq hlim_zero)
  have hK_le : packingPotCrit f (birkhoffLevelSet f φ α) ε ψ ≤ (s : EReal) := by
    refine (packingPotCrit_mono_subset
      (birkhoffLevelSet_subset_iUnion_tailApproxLevelSet f φ α hδ) ε ψ).trans ?_
    rw [packingPotCrit_iUnion]
    refine iSup_le fun k ↦ ?_
    rw [packingPotCrit_def]
    exact sInf_le ⟨s, hmeas_zero k, rfl⟩
  exact hK_le.trans hs_lt.le

private lemma birkhoffSum_blocks_sub_le [CompactSpace X] {f : X → X}
    {φ : X → ℝ} (hφ : Continuous φ) {α δ' η B : ℝ}
    (hB : ∀ x : X, |φ x - α| ≤ B)
    {m g q n : ℕ} (hqn : q * (m + g) ≤ n) {z : X} {w : Fin q → X}
    (hw_lev : ∀ j : Fin q, w j ∈ approxLevelSet f φ α δ' m)
    (hz_shad : ∀ j : Fin q, f^[j.1 * (m + g)] z ∈ Dynamics.bowenBall f m (w j) η) :
    |birkhoffSum f φ n z - (n : ℝ) * α| ≤
      ((q * m : ℕ) : ℝ) * (δ' + potentialOsc φ η) + ((n - q * m : ℕ) : ℝ) * B := by
  have hsum_alpha : birkhoffSum f φ n z - (n : ℝ) * α =
      ∑ t ∈ Finset.range n, (φ (f^[t] z) - α) := by
    rw [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let blockSet : Fin q → Finset ℕ := fun j ↦
    (Finset.range m).map (addRightEmbedding (j.1 * (m + g)))
  have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint blockSet := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp ht1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp ht2
    simp only [addRightEmbedding_apply] at heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hj_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hlt1 : j₁.1 + 1 ≤ j₂.1 := hlt
      have hle := Nat.mul_le_mul_right (m + g) hlt1
      have hexp : (j₁.1 + 1) * (m + g) = j₁.1 * (m + g) + m + g := by ring
      omega
    · have hgt1 : j₂.1 + 1 ≤ j₁.1 := hgt
      have hle := Nat.mul_le_mul_right (m + g) hgt1
      have hexp : (j₂.1 + 1) * (m + g) = j₂.1 * (m + g) + m + g := by ring
      omega
  let U : Finset ℕ := Finset.univ.biUnion blockSet
  have hU_sub : U ⊆ Finset.range n := by
    intro t ht
    obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp htj
    simp only [addRightEmbedding_apply, Finset.mem_range] at hi ⊢
    have hj1 : (j.1 + 1) * (m + g) ≤ q * (m + g) := Nat.mul_le_mul_right (m + g) j.2
    have hj2 : (j.1 + 1) * (m + g) = j.1 * (m + g) + m + g := by ring
    omega
  have hU_card : U.card = q * m := by
    rw [Finset.card_biUnion hdisj]
    simp [blockSet]
  have hsplit : (∑ t ∈ Finset.range n, (φ (f^[t] z) - α)) =
      (∑ t ∈ U, (φ (f^[t] z) - α)) + ∑ t ∈ Finset.range n \ U, (φ (f^[t] z) - α) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hU_sub]
  have hblock_each : ∀ j : Fin q,
      |∑ t ∈ blockSet j, (φ (f^[t] z) - α)| ≤ (m : ℝ) * (δ' + potentialOsc φ η) := fun j ↦ by
    have heq_sum : (∑ t ∈ blockSet j, (φ (f^[t] z) - α)) =
        (birkhoffSum f φ m (f^[j.1 * (m + g)] z) - birkhoffSum f φ m (w j)) +
          (birkhoffSum f φ m (w j) - (m : ℝ) * α) := by
      rw [Finset.sum_map]
      simp only [addRightEmbedding_apply]
      have h1 : (∑ i ∈ Finset.range m, (φ (f^[i + j.1 * (m + g)] z) - α)) =
          birkhoffSum f φ m (f^[j.1 * (m + g)] z) - (m : ℝ) * α := by
        rw [birkhoffSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.iterate_add_apply]
      linarith
    rw [heq_sum]
    have hosc := abs_birkhoffSum_sub_le_potentialOsc hφ (hz_shad j)
    have hlev : |birkhoffSum f φ m (w j) - (m : ℝ) * α| ≤ (m : ℝ) * δ' := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [birkhoffSum]
      · have hw := mem_approxLevelSet.mp (hw_lev j)
        rw [birkhoffAverage, smul_eq_mul] at hw
        have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        have hmul := mul_lt_mul_of_pos_left hw hm_r
        have hident : |birkhoffSum f φ m (w j) - (m : ℝ) * α| =
            (m : ℝ) * |((m : ℝ))⁻¹ * birkhoffSum f φ m (w j) - α| := by
          calc |birkhoffSum f φ m (w j) - (m : ℝ) * α|
              = |(m : ℝ) * (((m : ℝ))⁻¹ * birkhoffSum f φ m (w j) - α)| := by
                congr 1; field_simp [hm_r.ne']
            _ = (m : ℝ) * |((m : ℝ))⁻¹ * birkhoffSum f φ m (w j) - α| := by
                rw [abs_mul, abs_of_pos hm_r]
        linarith
    linarith [abs_add_le (birkhoffSum f φ m (f^[j.1 * (m + g)] z) - birkhoffSum f φ m (w j))
      (birkhoffSum f φ m (w j) - (m : ℝ) * α)]
  have hU_bound : |∑ t ∈ U, (φ (f^[t] z) - α)| ≤ ((q * m : ℕ) : ℝ) * (δ' + potentialOsc φ η) := by
    rw [Finset.sum_biUnion hdisj]
    calc |∑ j : Fin q, ∑ t ∈ blockSet j, (φ (f^[t] z) - α)|
        ≤ ∑ j : Fin q, |∑ t ∈ blockSet j, (φ (f^[t] z) - α)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, (m : ℝ) * (δ' + potentialOsc φ η) :=
          Finset.sum_le_sum fun j _ ↦ hblock_each j
      _ = ((q * m : ℕ) : ℝ) * (δ' + potentialOsc φ η) := by simp [Nat.cast_mul, mul_assoc]
  have hrem_bound : |∑ t ∈ Finset.range n \ U, (φ (f^[t] z) - α)| ≤
      ((n - q * m : ℕ) : ℝ) * B := by
    calc |∑ t ∈ Finset.range n \ U, (φ (f^[t] z) - α)|
        ≤ ∑ t ∈ Finset.range n \ U, |φ (f^[t] z) - α| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range n \ U, B := Finset.sum_le_sum fun t _ ↦ hB (f^[t] z)
      _ = ((n - q * m : ℕ) : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub,
            Finset.card_range, hU_card, nsmul_eq_mul]
  rw [hsum_alpha, hsplit]
  exact (abs_add_le _ _).trans (add_le_add hU_bound hrem_bound)

private lemma birkhoffSum_blocks_nonneg_ge [CompactSpace X] {f : X → X}
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x : X, 0 ≤ ψ x) {η : ℝ}
    {m g q n : ℕ} (hqn : q * (m + g) ≤ n) {z : X} {w : Fin q → X}
    (hz_shad : ∀ j : Fin q, f^[j.1 * (m + g)] z ∈ Dynamics.bowenBall f m (w j) η) :
    (∑ j : Fin q, (birkhoffSum f ψ m (w j) - (m : ℝ) * potentialOsc ψ η)) ≤
      birkhoffSum f ψ n z := by
  let blockSet : Fin q → Finset ℕ := fun j ↦
    (Finset.range m).map (addRightEmbedding (j.1 * (m + g)))
  have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint blockSet := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp ht1
    obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp ht2
    simp only [addRightEmbedding_apply] at heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hj_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · have hlt1 : j₁.1 + 1 ≤ j₂.1 := hlt
      have hle := Nat.mul_le_mul_right (m + g) hlt1
      have hexp : (j₁.1 + 1) * (m + g) = j₁.1 * (m + g) + m + g := by ring
      omega
    · have hgt1 : j₂.1 + 1 ≤ j₁.1 := hgt
      have hle := Nat.mul_le_mul_right (m + g) hgt1
      have hexp : (j₂.1 + 1) * (m + g) = j₂.1 * (m + g) + m + g := by ring
      omega
  let U : Finset ℕ := Finset.univ.biUnion blockSet
  have hU_sub : U ⊆ Finset.range n := by
    intro t ht
    obtain ⟨j, _, htj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp htj
    simp only [addRightEmbedding_apply, Finset.mem_range] at hi ⊢
    have hj1 : (j.1 + 1) * (m + g) ≤ q * (m + g) := Nat.mul_le_mul_right (m + g) j.2
    have hj2 : (j.1 + 1) * (m + g) = j.1 * (m + g) + m + g := by ring
    omega
  have hge_U : (∑ t ∈ U, ψ (f^[t] z)) ≤ birkhoffSum f ψ n z := by
    rw [birkhoffSum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun t _ _ ↦ hψ_nn (f^[t] z)
  rw [Finset.sum_biUnion hdisj] at hge_U
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hge_U
  have hblock_eq : (∑ t ∈ blockSet j, ψ (f^[t] z)) = birkhoffSum f ψ m (f^[j.1 * (m + g)] z) := by
    rw [Finset.sum_map, birkhoffSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [addRightEmbedding_apply, Function.iterate_add_apply]
  rw [hblock_eq]
  have hosc := abs_birkhoffSum_sub_le_potentialOsc hψ (hz_shad j)
  linarith [neg_abs_le (birkhoffSum f ψ m (f^[j.1 * (m + g)] z) - birkhoffSum f ψ m (w j))]

/-- Specification block-gluing inequality for non-negative continuous potentials: when
`Dynamics.HasSpecification f` holds on a compact pseudometric space and `0 < ε`, `2 * ε < 1`,
`gammaUpperScale f φ α (2 * ε) ψ ≤ gammaScale f φ α ε ψ`. -/
theorem gammaUpperScale_two_mul_le_gammaScale_of_nonneg [CompactSpace X] {f : X → X}
    (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ)
    {ε : ℝ} (h0 : 0 < ε) (h2ε : 2 * ε < 1)
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) :
    gammaUpperScale f φ α (2 * ε) ψ ≤ gammaScale f φ α ε ψ := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | _
  · exact bot_le
  obtain ⟨r, hy_r, hr_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨s, hrs, hs_lt⟩ := EReal.exists_between_coe_real hr_lt
  have hrs_real : r < s := EReal.coe_lt_coe_iff.mp hrs
  have hε1 : ε < 1 := by linarith
  have hlog_ε : 0 < Real.log (1 / ε) := log_one_div_pos_packLevel h0 hε1
  have hlog_le : Real.log (1 / (2 * ε)) ≤ Real.log (1 / ε) :=
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le h0 (by linarith))
  rw [gammaScale_def]
  refine hy_r.le.trans (le_iInf₂ fun δ hδ ↦ ?_)
  have hδ3 : 0 < δ / 3 := by linarith
  have hsup_gt : (s : EReal) <
      limsup (fun m : ℕ ↦ (levelSepSum f φ α (δ / 3) m (2 * ε) ψ).log / (m : EReal)) atTop := by
    refine hs_lt.trans_le ?_
    rw [gammaUpperScale_def]
    exact iInf₂_le (δ / 3) hδ3
  have hfreq := frequently_lt_of_lt_limsup (by isBoundedDefault) hsup_gt
  have hNE : Nonempty X := by
    obtain ⟨m, hm_gt, hm_ge1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
    have hne0 : levelSepSum f φ α (δ / 3) m (2 * ε) ψ ≠ 0 := by
      intro h0_sep
      rw [h0_sep, ENNReal.log_zero, ← @EReal.coe_natCast m,
        EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hm_pos) (EReal.coe_ne_top _)] at hm_gt
      exact (not_lt_bot hm_gt).elim
    have hpos_sep : 0 < levelSepSum f φ α (δ / 3) m (2 * ε) ψ := pos_iff_ne_zero.mpr hne0
    rw [levelSepSum_def, lt_iSup_iff] at hpos_sep
    obtain ⟨E, hpos_sep⟩ := hpos_sep
    rw [lt_iSup_iff] at hpos_sep
    obtain ⟨_, hsum_pos⟩ := hpos_sep
    obtain ⟨x₀, _⟩ := Finset.nonempty_of_ne_empty (s := E) fun hemp ↦ by
      rw [hemp] at hsum_pos; simp at hsum_pos
    exact ⟨x₀⟩
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.image (hφ.sub continuous_const)).isBounded.exists_norm_le
  let B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : ∀ x : X, |φ x - α| ≤ B := fun x ↦ by
    have hx : |φ x - α| ≤ B₀ := by
      simpa [Real.norm_eq_abs] using hB₀ (φ x - α) ⟨x, mem_univ x, rfl⟩
    exact hx.trans (le_max_left _ _)
  let γ : ℝ := (s - r) / (3 * Real.log (1 / ε))
  have hγ_pos : 0 < γ := div_pos (sub_pos.mpr hrs_real) (mul_pos (by norm_num) hlog_ε)
  have hev_osc_φ : ∀ᶠ η : ℝ in 𝓝[>] 0, potentialOsc φ η < δ / 3 :=
    (tendsto_potentialOsc_zero hφ).eventually (Iio_mem_nhds hδ3)
  have hev_osc_ψ : ∀ᶠ η : ℝ in 𝓝[>] 0, potentialOsc ψ η < γ :=
    (tendsto_potentialOsc_zero hψ).eventually (Iio_mem_nhds hγ_pos)
  obtain ⟨η, hη_Ioo, hosc_φ, hosc_ψ⟩ :=
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (half_pos h0))).and
      (hev_osc_φ.and hev_osc_ψ)).exists
  obtain ⟨g, hg_spec⟩ := hasSpecification_iff_strict_interval_bowenDist.mp hspec η hη_Ioo.1
  have hlim_ratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) / ((m : ℝ) + (g : ℝ))) * s) atTop (𝓝 s) := by
    have hdiv : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + (g : ℝ))) atTop (𝓝 1) := by
      have h0_g : Tendsto (fun m : ℕ ↦ (g : ℝ) / ((m : ℝ) + (g : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0_g
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hden : (m : ℝ) + (g : ℝ) ≠ 0 := by positivity
      field_simp [hden]; ring
    simpa using hdiv.mul (tendsto_const_nhds (x := s))
  have hev_m1 : ∀ᶠ m : ℕ in atTop, ((g : ℝ) / ((m : ℝ) + (g : ℝ))) * B < δ / 6 := by
    have h0_gb : Tendsto (fun m : ℕ ↦ ((g : ℝ) / ((m : ℝ) + (g : ℝ))) * B) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul
        (tendsto_const_nhds (x := B))
    exact h0_gb.eventually (Iio_mem_nhds (by linarith))
  have hev_m2 : ∀ᶠ m : ℕ in atTop,
      r + (s - r) / 3 < ((m : ℝ) / ((m : ℝ) + (g : ℝ))) * s - (s - r) / 3 := by
    have hlim2 := hlim_ratio.sub (tendsto_const_nhds (x := (s - r) / 3))
    exact hlim2.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨m, hm_gt, hm_ge1, hm_gap_B, hm_rate⟩ :=
    (hfreq.and_eventually ((eventually_ge_atTop 1).and (hev_m1.and hev_m2))).exists
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_ge1
  have hmg_pos : 0 < m + g := by omega
  have hmg_rpos : (0 : ℝ) < ((m + g : ℕ) : ℝ) := Nat.cast_pos.mpr hmg_pos
  have hsep_gt : ENNReal.ofReal (Real.exp (s * (m : ℝ))) <
      levelSepSum f φ α (δ / 3) m (2 * ε) ψ := by
    rw [← @EReal.coe_natCast m] at hm_gt
    have hlog_gt : ((s * (m : ℝ) : ℝ) : EReal) <
        (levelSepSum f φ α (δ / 3) m (2 * ε) ψ).log := by
      cases hval : (levelSepSum f φ α (δ / 3) m (2 * ε) ψ).log with
      | bot =>
        rw [hval, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hm_pos) (EReal.coe_ne_top _)]
          at hm_gt
        exact (not_lt_bot hm_gt).elim
      | top => exact EReal.coe_lt_top _
      | coe v =>
        rw [hval, ← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff₀ hm_pos] at hm_gt
        exact EReal.coe_lt_coe_iff.mpr hm_gt
    have hexp_nle : ¬ Real.exp (s * (m : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
    have hlog_lhs : (ENNReal.ofReal (Real.exp (s * (m : ℝ)))).log =
        ((s * (m : ℝ) : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal, ite_eq_right hexp_nle, Real.log_exp]
    rw [← hlog_lhs] at hlog_gt
    exact ENNReal.log_strictMono.lt_iff_lt.mp hlog_gt
  rw [levelSepSum_def, lt_iSup_iff] at hsep_gt
  obtain ⟨E, hsep_gt⟩ := hsep_gt
  rw [lt_iSup_iff] at hsep_gt
  obtain ⟨hE_sep, hE_sum⟩ := hsep_gt
  have hE_real : Real.exp (s * (m : ℝ)) ≤
      ∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε))) := by
    have hsum_eq : (∑ x ∈ E, potWeight f (2 * ε) 0 ψ x m) =
        ENNReal.ofReal (∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε)))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [potWeight_def]
    rw [hsum_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_nonneg _)] at hE_sum
    exact hE_sum.le
  let c_block : ℝ := (m : ℝ) * s - (m : ℝ) * γ * Real.log (1 / ε)
  have hc_block_eq : c_block = (m : ℝ) * (s - (s - r) / 3) := by
    dsimp only [c_block, γ]
    field_simp [hlog_ε.ne']
  have hq_div_lim : Tendsto (fun n : ℕ ↦ ((n / (m + g) : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / ((m + g : ℕ) : ℝ))) := by
    have hrem : Tendsto (fun n : ℕ ↦ ((n % (m + g) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := ((m + g : ℕ) : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_r.le)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt n hmg_pos).le) hn_r.le
    have hlin := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrem).mul
      (tendsto_const_nhds (x := 1 / ((m + g : ℕ) : ℝ)))
    rw [sub_zero, one_mul] at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_r : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hdiv_mod : (n : ℝ) = ((n / (m + g) : ℕ) : ℝ) * ((m + g : ℕ) : ℝ) +
        ((n % (m + g) : ℕ) : ℝ) := by
      have hnat : n = n / (m + g) * (m + g) + n % (m + g) := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      exact_mod_cast hnat
    field_simp [hn_r, hmg_rpos.ne']
    linarith
  have hlim_rate_n : Tendsto (fun n : ℕ ↦ (((n / (m + g) : ℕ) : ℝ) * c_block) / (n : ℝ))
      atTop (𝓝 ((1 / ((m + g : ℕ) : ℝ)) * c_block)) := by
    simpa [mul_div_right_comm] using hq_div_lim.mul (tendsto_const_nhds (x := c_block))
  have htarget_gt : r < (1 / ((m + g : ℕ) : ℝ)) * c_block := by
    rw [hc_block_eq]
    have hmg_cast : ((m + g : ℕ) : ℝ) = (m : ℝ) + (g : ℝ) := Nat.cast_add m g
    rw [hmg_cast]
    have hm_le1 : (m : ℝ) / ((m : ℝ) + (g : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) g])
    have hsr_pos : 0 < (s - r) / 3 := by linarith
    have hmul_le : ((m : ℝ) / ((m : ℝ) + (g : ℝ))) * ((s - r) / 3) ≤ (s - r) / 3 :=
      mul_le_of_le_one_left hsr_pos.le hm_le1
    have hexpand : (1 / ((m : ℝ) + (g : ℝ))) * ((m : ℝ) * (s - (s - r) / 3)) =
        ((m : ℝ) / ((m : ℝ) + (g : ℝ))) * s -
          ((m : ℝ) / ((m : ℝ) + (g : ℝ))) * ((s - r) / 3) := by ring
    linarith
  have hev_n_rate := hlim_rate_n.eventually (Ioi_mem_nhds htarget_gt)
  have hev_n_rem : ∀ᶠ n : ℕ in atTop, (((m + g : ℕ) : ℝ) / (n : ℝ)) * B < δ / 6 := by
    have h0_rem : Tendsto (fun n : ℕ ↦ (((m + g : ℕ) : ℝ) / (n : ℝ)) * B) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := ((m + g : ℕ) : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).mul (tendsto_const_nhds (x := B))
    exact h0_rem.eventually (Iio_mem_nhds (by linarith))
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (m + g), hev_n_rate, hev_n_rem] with n hn_ge hn_rate hn_rem
  let q : ℕ := n / (m + g)
  have hq_pos : 0 < q := Nat.div_pos hn_ge hmg_pos
  have hqn : q * (m + g) ≤ n := Nat.div_mul_le_self n (m + g)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let W : Finset (Fin q → X) := Fintype.piFinset fun _ : Fin q ↦ E
  have hW_mem : ∀ w ∈ W, ∀ j : Fin q, w j ∈ E := fun w hw j ↦ Fintype.mem_piFinset.mp hw j
  have hshadow_all : ∀ w : Fin q → X, ∃ z : X,
      ∀ j : Fin q, f^[j.1 * (m + g)] z ∈ Dynamics.bowenBall f m (w j) η := fun w ↦ by
    let a : Fin q → ℕ := fun j ↦ j.1 * (m + g)
    let b : Fin q → ℕ := fun j ↦ j.1 * (m + g) + m
    obtain ⟨z, hz⟩ := hg_spec q hq_pos w a b (fun j ↦ by dsimp only [a, b]; omega)
      (fun j hj ↦ by
        dsimp only [a, b]
        calc j * (m + g) + m + g = (j + 1) * (m + g) := by ring
          _ ≤ (j + 1) * (m + g) := le_rfl)
    refine ⟨z, fun j ↦ ?_⟩
    have hzj := hz j
    have hbm : b j - a j = m := by dsimp only [a, b]; omega
    rw [hbm] at hzj
    exact (Dynamics.mem_bowenBall_iff_bowenDist_lt hm_ge1).mpr hzj
  choose zfn hzfn using hshadow_all
  have hzfn_inj : Set.InjOn zfn W := fun w₁ hw₁ w₂ hw₂ hz12 ↦ by
    by_contra hne
    have hex_j : ∃ j : Fin q, w₁ j ≠ w₂ j := by
      by_contra! hall; exact hne (funext hall)
    obtain ⟨j, hj_ne⟩ := hex_j
    have hw1E : w₁ j ∈ (E : Set X) := hW_mem w₁ hw₁ j
    have hw2E : w₂ j ∈ (E : Set X) := hW_mem w₂ hw₂ j
    have hsep_m := (Dynamics.isMetricSeparated_iff_bowenDist hm_ge1).mp hE_sep |>.2 hw1E hw2E hj_ne
    have hb1 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hm_ge1).mp (hzfn w₁ j)
    have hb2 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hm_ge1).mp (hzfn w₂ j)
    rw [hz12] at hb1
    have htri := Dynamics.bowenDist_triangle f m (w₁ j) (f^[j.1 * (m + g)] (zfn w₂)) (w₂ j)
    rw [Dynamics.bowenDist_comm f m (w₁ j) (f^[j.1 * (m + g)] (zfn w₂))] at htri
    linarith [hη_Ioo.2]
  have hzfn_sep : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε (W.image zfn) := by
    rw [Dynamics.isMetricSeparated_iff_bowenDist (by omega)]
    have hE_sub := (Dynamics.isMetricSeparated_iff.mp hE_sep).1
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
    · obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      rw [mem_approxLevelSet, birkhoffAverage, smul_eq_mul]
      have hdiv_eq : |((n : ℝ))⁻¹ * birkhoffSum f φ n (zfn w) - α| =
          |birkhoffSum f φ n (zfn w) - (n : ℝ) * α| / (n : ℝ) := by
        calc |((n : ℝ))⁻¹ * birkhoffSum f φ n (zfn w) - α|
            = |(birkhoffSum f φ n (zfn w) - (n : ℝ) * α) / (n : ℝ)| := by
              congr 1; field_simp [hn_pos.ne']
          _ = |birkhoffSum f φ n (zfn w) - (n : ℝ) * α| / (n : ℝ) := by
              rw [abs_div, abs_of_pos hn_pos]
      rw [hdiv_eq, div_lt_iff₀ hn_pos]
      have hblk := birkhoffSum_blocks_sub_le hφ hB hqn
        (fun j ↦ hE_sub (hW_mem w hwW j)) (hzfn w)
      have hqm_le : ((q * m : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_left q (Nat.le_add_right m g)).trans hqn)
      have hrem_le : ((n - q * m : ℕ) : ℝ) ≤ ((q * g + (m + g) : ℕ) : ℝ) := by
        have hmod : n < q * (m + g) + (m + g) := by
          have hdiv := Nat.div_add_mod n (m + g)
          rw [Nat.mul_comm] at hdiv
          have hlt_mod := Nat.mod_lt n hmg_pos
          dsimp only [q]
          omega
        have : n - q * m ≤ q * g + (m + g) := by
          have hexp_mul : q * (m + g) = q * m + q * g := Nat.mul_add q m g
          omega
        exact_mod_cast this
      have hqg_le : ((q : ℝ) * (g : ℝ)) * B < (n : ℝ) * (δ / 6) := by
        have hq_le_n : (q : ℝ) * ((m : ℝ) + (g : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hqn
        have h1 := mul_lt_mul_of_pos_left hm_gap_B
          (mul_pos (Nat.cast_pos.mpr hq_pos) (by positivity : (0 : ℝ) < (m : ℝ) + (g : ℝ)))
        have hsimp : (q : ℝ) * ((m : ℝ) + (g : ℝ)) * (((g : ℝ) / ((m : ℝ) + (g : ℝ))) * B) =
            ((q : ℝ) * (g : ℝ)) * B := by
          have hden : (m : ℝ) + (g : ℝ) ≠ 0 := by positivity
          field_simp [hden]
        rw [hsimp] at h1
        exact h1.trans_le (mul_le_mul_of_nonneg_right hq_le_n (by linarith))
      have hmg_B_lt : ((m + g : ℕ) : ℝ) * B < (n : ℝ) * (δ / 6) := by
        have hrem' := hn_rem
        rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos] at hrem'
        linarith
      have hpart1 : ((q * m : ℕ) : ℝ) * (δ / 3 + potentialOsc φ η) < (n : ℝ) * (2 * δ / 3) := by
        have hlt_osc : δ / 3 + potentialOsc φ η < 2 * δ / 3 := by linarith
        calc ((q * m : ℕ) : ℝ) * (δ / 3 + potentialOsc φ η)
            < ((q * m : ℕ) : ℝ) * (2 * δ / 3) :=
              mul_lt_mul_of_pos_left hlt_osc (Nat.cast_pos.mpr (Nat.mul_pos hq_pos hm_ge1))
          _ ≤ (n : ℝ) * (2 * δ / 3) := mul_le_mul_of_nonneg_right hqm_le (by linarith)
      have hpart2 : ((n - q * m : ℕ) : ℝ) * B < (n : ℝ) * (δ / 3) := by
        calc ((n - q * m : ℕ) : ℝ) * B
            ≤ ((q * g + (m + g) : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right hrem_le hB_pos.le
          _ = ((q : ℝ) * (g : ℝ)) * B + ((m + g : ℕ) : ℝ) * B := by
              push_cast; ring
          _ < (n : ℝ) * (δ / 6) + (n : ℝ) * (δ / 6) := add_lt_add hqg_le hmg_B_lt
          _ = (n : ℝ) * (δ / 3) := by ring
      linarith
    · obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz₁)
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz₂)
      have hw_ne : w₁ ≠ w₂ := fun heq ↦ hne (congrArg zfn heq)
      have hex_j : ∃ j : Fin q, w₁ j ≠ w₂ j := by
        by_contra! hall; exact hw_ne (funext hall)
      obtain ⟨j, hj_ne⟩ := hex_j
      have hsep_m := (Dynamics.isMetricSeparated_iff_bowenDist hm_ge1).mp hE_sep |>.2
        (hW_mem w₁ hw₁ j) (hW_mem w₂ hw₂ j) hj_ne
      have hb1 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hm_ge1).mp (hzfn w₁ j)
      have hb2 := (Dynamics.mem_bowenBall_iff_bowenDist_lt hm_ge1).mp (hzfn w₂ j)
      have htri1 := Dynamics.bowenDist_triangle f m (w₁ j) (f^[j.1 * (m + g)] (zfn w₁)) (w₂ j)
      have htri2 := Dynamics.bowenDist_triangle f m (f^[j.1 * (m + g)] (zfn w₁))
        (f^[j.1 * (m + g)] (zfn w₂)) (w₂ j)
      rw [Dynamics.bowenDist_comm f m (w₁ j) (f^[j.1 * (m + g)] (zfn w₁))] at htri1
      have hblock_sep : ε ≤ Dynamics.bowenDist f m
          (f^[j.1 * (m + g)] (zfn w₁)) (f^[j.1 * (m + g)] (zfn w₂)) := by
        linarith [hη_Ioo.2]
      refine hblock_sep.trans ?_
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hm', hn', Dynamics.bowenDist_succ, Dynamics.bowenDist_succ, ← hm']
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hti : i.1 + j.1 * (m + g) < n' + 1 := by
        have hj1 : (j.1 + 1) * (m + g) ≤ q * (m + g) := Nat.mul_le_mul_right (m + g) j.2
        have h1 : (j.1 + 1) * (m + g) = j.1 * (m + g) + (m + g) := by ring
        have hi2 : i.1 < m := hm' ▸ i.2
        omega
      let idx : Fin (n' + 1) := ⟨i.1 + j.1 * (m + g), hti⟩
      have hstep : dist (f^[i.1] (f^[j.1 * (m + g)] (zfn w₁)))
          (f^[i.1] (f^[j.1 * (m + g)] (zfn w₂))) =
          dist (f^[idx.1] (zfn w₁)) (f^[idx.1] (zfn w₂)) := by
        simp only [idx, Function.iterate_add_apply]
      rw [hstep]
      exact Finset.le_sup'
        (f := fun k : Fin (n' + 1) ↦ dist (f^[k.1] (zfn w₁)) (f^[k.1] (zfn w₂)))
        (Finset.mem_univ idx)
  have hsum_ge : ENNReal.ofReal (Real.exp (r * (n : ℝ))) ≤
      ∑ z ∈ W.image zfn, potWeight f ε 0 ψ z n := by
    rw [Finset.sum_image hzfn_inj]
    have hterm : ∀ w ∈ W,
        Real.exp (∑ j : Fin q,
          (birkhoffSum f ψ m (w j) * Real.log (1 / (2 * ε)) -
            (m : ℝ) * γ * Real.log (1 / ε))) ≤
        Real.exp (birkhoffSum f ψ n (zfn w) * Real.log (1 / ε)) := fun w _ ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hb_ge := birkhoffSum_blocks_nonneg_ge hψ hψ_nn hqn (hzfn w)
      have hmul := mul_le_mul_of_nonneg_right hb_ge hlog_ε.le
      rw [Finset.sum_mul] at hmul
      refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hmul
      have hb_nn : 0 ≤ birkhoffSum f ψ m (w j) := Finset.sum_nonneg fun _ _ ↦ hψ_nn _
      have hlog_m := mul_le_mul_of_nonneg_left hlog_le hb_nn
      have hosc_m := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hosc_ψ.le (Nat.cast_nonneg m)) hlog_ε.le
      linarith
    have hprod_id : (∑ w ∈ W, Real.exp (∑ j : Fin q,
          (birkhoffSum f ψ m (w j) * Real.log (1 / (2 * ε)) -
            (m : ℝ) * γ * Real.log (1 / ε)))) =
        (Real.exp (-(m : ℝ) * γ * Real.log (1 / ε)) *
          ∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε)))) ^ q := by
      have hexp_prod : ∀ w : Fin q → X,
          Real.exp (∑ j : Fin q,
            (birkhoffSum f ψ m (w j) * Real.log (1 / (2 * ε)) -
              (m : ℝ) * γ * Real.log (1 / ε))) =
          ∏ j : Fin q, Real.exp
            (birkhoffSum f ψ m (w j) * Real.log (1 / (2 * ε)) -
              (m : ℝ) * γ * Real.log (1 / ε)) := fun w ↦ Real.exp_sum _ _
      simp_rw [hexp_prod]
      dsimp only [W]
      rw [← Finset.prod_univ_sum (fun _ : Fin q ↦ E) (fun _ y ↦
          Real.exp (birkhoffSum f ψ m y * Real.log (1 / (2 * ε)) -
            (m : ℝ) * γ * Real.log (1 / ε))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    have hpow_ge : Real.exp (r * (n : ℝ)) ≤
        (Real.exp (-(m : ℝ) * γ * Real.log (1 / ε)) *
          ∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε)))) ^ q := by
      have hbase_ge : Real.exp c_block ≤
          Real.exp (-(m : ℝ) * γ * Real.log (1 / ε)) *
            ∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε))) := by
        calc Real.exp c_block
            = Real.exp (-(m : ℝ) * γ * Real.log (1 / ε)) * Real.exp (s * (m : ℝ)) := by
              rw [← Real.exp_add]; dsimp only [c_block]; congr 1; ring
          _ ≤ Real.exp (-(m : ℝ) * γ * Real.log (1 / ε)) *
                ∑ x ∈ E, Real.exp (birkhoffSum f ψ m x * Real.log (1 / (2 * ε))) :=
              mul_le_mul_of_nonneg_left hE_real (Real.exp_nonneg _)
      have hqc_gt : r * (n : ℝ) < (q : ℝ) * c_block := (lt_div_iff₀ hn_pos).mp hn_rate
      calc Real.exp (r * (n : ℝ))
          ≤ Real.exp ((q : ℝ) * c_block) := Real.exp_le_exp.mpr hqc_gt.le
        _ = (Real.exp c_block) ^ q := Real.exp_nat_mul c_block q
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) hbase_ge q
    have hreal_le : Real.exp (r * (n : ℝ)) ≤
        ∑ w ∈ W, Real.exp (birkhoffSum f ψ n (zfn w) * Real.log (1 / ε)) :=
      hpow_ge.trans (hprod_id ▸ Finset.sum_le_sum hterm)
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [potWeight_def]
  have hsep_ge : ENNReal.ofReal (Real.exp (r * (n : ℝ))) ≤ levelSepSum f φ α δ n ε ψ :=
    hsum_ge.trans (le_levelSepSum hzfn_sep)
  have hlog_ge : ((r * (n : ℝ) : ℝ) : EReal) ≤ (levelSepSum f φ α δ n ε ψ).log := by
    have hexp_nle : ¬ Real.exp (r * (n : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
    have hlog_lhs : (ENNReal.ofReal (Real.exp (r * (n : ℝ)))).log =
        ((r * (n : ℝ) : ℝ) : EReal) := by
      rw [ENNReal.log_ofReal, ite_eq_right hexp_nle, Real.log_exp]
    exact hlog_lhs ▸ ENNReal.log_monotone hsep_ge
  rw [← @EReal.coe_natCast n]
  exact (le_of_eq (by rw [← EReal.coe_div, mul_div_cancel_right₀ r hn_pos.ne'])).trans
    (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hlog_ge)

private lemma nonneg_gammaScale_of_nonempty {f : X → X}
    {φ : X → ℝ} {α : ℝ} (hK : (birkhoffLevelSet f φ α).Nonempty) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) :
    (0 : EReal) ≤ gammaScale f φ α ε ψ := by
  obtain ⟨x₀, hx₀⟩ := hK
  rw [mem_birkhoffLevelSet, Metric.tendsto_atTop] at hx₀
  rw [gammaScale_def]
  refine le_iInf₂ fun δ hδ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := hx₀ δ hδ
  rw [← liminf_const (f := (atTop : Filter ℕ)) (0 : EReal)]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hx₀_mem : x₀ ∈ approxLevelSet f φ α δ n := by
    simpa [approxLevelSet_def, Real.dist_eq] using hN₀ n (le_of_max_le_left hn)
  have hsep_x₀ : Dynamics.IsMetricSeparated f (approxLevelSet f φ α δ n) n ε ({x₀} : Finset X) := by
    rw [Dynamics.isMetricSeparated_iff]; simp [hx₀_mem]
  have hge1 : (1 : ℝ≥0∞) ≤ levelSepSum f φ α δ n ε ψ := by
    have hw1 : (1 : ℝ≥0∞) ≤ potWeight f ε 0 ψ x₀ n := by
      rw [potWeight_def, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      have hb_nn : 0 ≤ birkhoffSum f ψ n x₀ := Finset.sum_nonneg fun _ _ ↦ hψ_nn _
      have hlog_pos := log_one_div_pos_packLevel h0 h1
      have := mul_nonneg hb_nn hlog_pos.le
      linarith
    exact (by simpa using hw1 : (1 : ℝ≥0∞) ≤ ∑ x ∈ ({x₀} : Finset X), potWeight f ε 0 ψ x n).trans
      (le_levelSepSum hsep_x₀)
  have hlog_nn : (0 : EReal) ≤ (levelSepSum f φ α δ n ε ψ).log := by
    have h1_log : (1 : ℝ≥0∞).log = (0 : EReal) := by
      rw [← ENNReal.ofReal_one, ENNReal.log_ofReal,
        ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 0), Real.log_one, EReal.coe_zero]
    exact h1_log ▸ ENNReal.log_monotone hge1
  exact EReal.div_nonneg hlog_nn (EReal.coe_nonneg.mpr n.cast_nonneg)

/-- **Proposition 3.2, upper version** (`main.tex` lines 450–453): on a compact pseudometric space
with continuous `f : X → X` satisfying `Dynamics.HasSpecification f` and continuous observables
`φ, ψ : X → ℝ`,
`packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
  lambdaUpperMetricMeanDimPot f φ α ψ`. -/
theorem packingUpperMetricMeanDimPot_le_lambdaUpperMetricMeanDimPot [CompactSpace X] {f : X → X}
    (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
      lambdaUpperMetricMeanDimPot f φ α ψ := by
  rcases (birkhoffLevelSet f φ α).eq_empty_or_nonempty with hemp | hK
  · rw [hemp, packingUpperMetricMeanDimPot_def]
    have hbot : limsup (fun ε : ℝ ↦ packingPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
        ⊥ := by
      rw [← limsup_const (f := 𝓝[>] (0 : ℝ)) (⊥ : EReal)]
      refine limsup_congr ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [packingPotCrit_empty,
        EReal.bot_div_of_pos_ne_top
          (EReal.coe_pos.mpr (log_one_div_pos_packLevel hε.1 hε.2)) (EReal.coe_ne_top _)]
    rw [hbot]; exact bot_le
  · have : Nonempty X := hK.nonempty
    obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
      have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
      dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : packingUpperMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ' ≤
        lambdaUpperMetricMeanDimPot f φ α ψ' := by
      rw [packingUpperMetricMeanDimPot_def,
        lambdaUpperMetricMeanDimPot_eq_limsup_gammaScale hf φ hK hψ'_cont]
      exact limsup_div_log_two_mul_le
        (fun ε ↦ packingPotCrit f (birkhoffLevelSet f φ α) ε ψ')
        (fun ε ↦ gammaScale f φ α ε ψ')
        (fun ε hε ↦ nonneg_gammaScale_of_nonempty hK hε.1 (by linarith [hε.2]) hψ'_nn)
        fun ε hε ↦ (packingPotCrit_le_gammaUpperScale hf φ α (by linarith [hε.1]) ψ').trans
          (gammaUpperScale_two_mul_le_gammaScale_of_nonneg hspec hφ α hε.1
            (by linarith [hε.2]) hψ'_cont hψ'_nn)
    rw [hψ_eq, packingUpperMetricMeanDimPot_add_const, lambdaUpperMetricMeanDimPot_add_const]
    exact add_le_add_left hnn_le _

/-- **Proposition 3.2, lower version**: on a compact pseudometric space with continuous `f : X → X`
satisfying `Dynamics.HasSpecification f` and continuous observables `φ, ψ : X → ℝ`,
`packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
  lambdaLowerMetricMeanDimPot f φ α ψ`. -/
theorem packingLowerMetricMeanDimPot_le_lambdaLowerMetricMeanDimPot [CompactSpace X] {f : X → X}
    (hf : Continuous f) (hspec : Dynamics.HasSpecification f)
    {φ : X → ℝ} (hφ : Continuous φ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ ≤
      lambdaLowerMetricMeanDimPot f φ α ψ := by
  rcases (birkhoffLevelSet f φ α).eq_empty_or_nonempty with hemp | hK
  · rw [hemp, packingLowerMetricMeanDimPot_def]
    have hbot : liminf (fun ε : ℝ ↦ packingPotCrit f ∅ ε ψ / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) =
        ⊥ := by
      rw [← liminf_const (f := 𝓝[>] (0 : ℝ)) (⊥ : EReal)]
      refine liminf_congr ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [packingPotCrit_empty,
        EReal.bot_div_of_pos_ne_top
          (EReal.coe_pos.mpr (log_one_div_pos_packLevel hε.1 hε.2)) (EReal.coe_ne_top _)]
    rw [hbot]; exact bot_le
  · have : Nonempty X := hK.nonempty
    obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hψ'_nn : ∀ x : X, 0 ≤ ψ' x := fun x ↦ by
      have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
      dsimp only [ψ']; linarith [neg_abs_le (ψ x)]
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    have hnn_le : packingLowerMetricMeanDimPot f (birkhoffLevelSet f φ α) ψ' ≤
        lambdaLowerMetricMeanDimPot f φ α ψ' := by
      rw [packingLowerMetricMeanDimPot_def,
        lambdaLowerMetricMeanDimPot_eq_liminf_gammaScale hf φ hK hψ'_cont]
      exact liminf_div_log_two_mul_le
        (fun ε ↦ packingPotCrit f (birkhoffLevelSet f φ α) ε ψ')
        (fun ε ↦ gammaScale f φ α ε ψ')
        (fun ε hε ↦ nonneg_gammaScale_of_nonempty hK hε.1 (by linarith [hε.2]) hψ'_nn)
        fun ε hε ↦ (packingPotCrit_le_gammaUpperScale hf φ α (by linarith [hε.1]) ψ').trans
          (gammaUpperScale_two_mul_le_gammaScale_of_nonneg hspec hφ α hε.1
            (by linarith [hε.2]) hψ'_cont hψ'_nn)
    rw [hψ_eq, packingLowerMetricMeanDimPot_add_const, lambdaLowerMetricMeanDimPot_add_const]
    exact add_le_add_left hnn_le _

end Proposition32

end Papers.arxiv_2407_15027
