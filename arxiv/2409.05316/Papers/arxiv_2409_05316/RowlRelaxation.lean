module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v4),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05316.RowlShrinkage
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Extended ROWL Asymptotics, Surjectivity, Convex-Gradient Structure, and Reparameterization

This module formalizes the second half of Section IV-B of Masahiro Yukawa, *"Continuous Relaxation
of Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion"*, `arXiv:2409.05316v4`
(`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal Processing*, 2025), under standard Lean
axioms:

- **Pointwise $\delta \downarrow 0$ limit and diagonal threshold**:
  `erowlZeroLimitPos`, `erowlZeroLimit`, `tendsto_erowlShrinkage`, `erowlZeroLimit_diag_eq`,
  `tendsto_erowlShrinkage_diag_of_ge`, `erowlZeroLimit_diag_eq_sub_weightHalf_iff`,
  `not_tendsto_erowlShrinkage_zero_sub_weightHalf`,
  `not_tendsto_erowlShrinkage_mid_diag_sub_weightHalf`.
- **Selection non-surjectivity, surjectivity of $R_\delta$, convex-gradient structure (Corollary 2),
  diagonal alignment, and $(\eta, \widetilde{\mathbf{w}})$ reparameterization**:
  `convexOn_and_continuous_weaklyConvexEnv_rowlPenalty_add_halfNormSq`, `rowlShrinkageCanonical`,
  `isSelection_rowlShrinkageCanonical`, `isSelection_rowlShrinkageCanonical_rowlRelaxedOp`,
  `range_ne_univ_of_isSelection_rowlRelaxedOp`,
  `range_ne_univ_of_isSelection_proxSet_weaklyConvexEnv`, `range_erowlShrinkage_eq_univ`,
  `lipschitzWith_erowlShrinkage`, `exists_convexOn_hasLipschitzGrad_erowlShrinkage`,
  `erowlShrinkage_diag_displacement`, `erowlEta`, `erowlTildeW`, `erowlSlab_eq_eta`,
  `erowl_reconstruct_from_eta_tildeW`, `erowlFormulaPos_eq_of_eta_tildeW`.

## Main declarations

- `erowlZeroLimitPos`, `erowlZeroLimit`, `tendsto_erowlShrinkage`, `erowlZeroLimit_diag_eq`,
  `erowlZeroLimit_diag_eq_sub_weightHalf_iff`, `tendsto_erowlShrinkage_diag_of_ge`,
  `not_tendsto_erowlShrinkage_zero_sub_weightHalf`,
  `not_tendsto_erowlShrinkage_mid_diag_sub_weightHalf`
- `convexOn_and_continuous_weaklyConvexEnv_rowlPenalty_add_halfNormSq`, `rowlShrinkageCanonical`,
  `isSelection_rowlShrinkageCanonical`, `isSelection_rowlShrinkageCanonical_rowlRelaxedOp`,
  `range_ne_univ_of_isSelection_rowlRelaxedOp`,
  `range_ne_univ_of_isSelection_proxSet_weaklyConvexEnv`, `range_erowlShrinkage_eq_univ`,
  `lipschitzWith_erowlShrinkage`, `exists_convexOn_hasLipschitzGrad_erowlShrinkage`,
  `erowlShrinkage_diag_displacement`, `erowlEta`, `erowlTildeW`, `erowlSlab_eq_eta`,
  `erowl_reconstruct_from_eta_tildeW`, `erowlFormulaPos_eq_of_eta_tildeW`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Section IV-B, lines 2182–2432):
Corollary 2 (lines 2211–2218), Remark 4 (lines 2411–2432), Figure 6, and Figure 7.

## Formalization Notes

- Diagonal $\delta \downarrow 0$ limit (`paper_ojsp_accept.tex`, lines 2182–2189,
  `arXiv:2409.05316v4`): for $0 \le w_1 < w_2$ and $\mathbf{x} = [t, t]^\top \in \mathbb{R}_+^2$,
  $\lim_{\delta \downarrow 0} R_\delta(\mathbf{x}) =
  \frac{1}{2}((\mathbf{x} - \mathbf{w})_+ + (\mathbf{x} - \mathbf{w}_\downarrow)_+) \in
  \mathsf{R}(\mathbf{x})$ (`tendsto_erowlShrinkage`, `erowlZeroLimit_diag_eq`), which equals
  $\mathbf{x} - \mathbf{w}_{1/2}$ iff $t \ge w_2$ (`erowlZeroLimit_diag_eq_sub_weightHalf_iff`);
  for $0 \le t < w_2$ (e.g. $\mathbf{x} = \mathbf{0}$ or $t = (w_1 + w_2)/2 > 0$), the limit
  differs from $\mathbf{x} - \mathbf{w}_{1/2}$ (`not_tendsto_erowlShrinkage_zero_sub_weightHalf`,
  `not_tendsto_erowlShrinkage_mid_diag_sub_weightHalf`).
-/

public section

open Filter Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

private lemma if_true_eq {α : Type*} {p : Prop} {inst : Decidable p} (hp : p) (a b : α) :
    (@ite α p inst a b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private lemma if_false_eq {α : Type*} {p : Prop} {inst : Decidable p} (hp : ¬ p) (a b : α) :
    (@ite α p inst a b) = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

/-! ### 1. Pointwise $\delta \downarrow 0$ limit and diagonal threshold characterization -/

/-- Closed-form $\delta \downarrow 0$ limit of $R_\delta(\mathbf{z})$ on $\mathbb{R}_+^2$. -/
noncomputable def erowlZeroLimitPos (w : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if z 1 < z 0 then vecPosPart (z - weightVec w)
  else if z 0 = z 1 then
    (2⁻¹ : ℝ) • (vecPosPart (z - weightVec w) + vecPosPart (z - weightSwap w))
  else vecPosPart (z - weightSwap w)
theorem erowlZeroLimitPos_def (w : Fin 2 → ℝ) :
    erowlZeroLimitPos w = fun z ↦
      if z 1 < z 0 then vecPosPart (z - weightVec w)
      else if z 0 = z 1 then
        (2⁻¹ : ℝ) • (vecPosPart (z - weightVec w) + vecPosPart (z - weightSwap w))
      else vecPosPart (z - weightSwap w) := by rfl
@[grind =]
theorem erowlZeroLimitPos_apply (w : Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    erowlZeroLimitPos w z =
      if z 1 < z 0 then vecPosPart (z - weightVec w)
      else if z 0 = z 1 then
        (2⁻¹ : ℝ) • (vecPosPart (z - weightVec w) + vecPosPart (z - weightSwap w))
      else vecPosPart (z - weightSwap w) := by rfl

/-- Sign-extended pointwise $\delta \downarrow 0$ limit $\lim_{\delta \downarrow 0} R_\delta$ on
$\mathbb{R}^2$. -/
noncomputable def erowlZeroLimit (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  hadamard (vecSign x) (erowlZeroLimitPos w (vecAbs x))
theorem erowlZeroLimit_def (w : Fin 2 → ℝ) :
    erowlZeroLimit w = fun x ↦ hadamard (vecSign x) (erowlZeroLimitPos w (vecAbs x)) := by rfl
@[grind =]
theorem erowlZeroLimit_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    erowlZeroLimit w x = hadamard (vecSign x) (erowlZeroLimitPos w (vecAbs x)) := by rfl

private lemma tendsto_vec2 {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun t ↦ vec2 (f t) (g t)) l (𝓝 (vec2 a b)) := by
  have hc : Continuous (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) := by
    have hfun : (fun p : ℝ × ℝ ↦ vec2 p.1 p.2) = fun p ↦ p.1 • vec2 1 0 + p.2 • vec2 0 1 :=
      funext fun p ↦ ext_fin2 (by simp) (by simp)
    rw [hfun]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  exact hc.continuousAt.tendsto.comp (hf.prodMk_nhds hg)

private lemma erowlFormulaPos_diag_cases {w : Fin 2 → ℝ} (hw : w 0 < w 1) {δ t : ℝ} (hδ : 0 < δ) :
    (w 1 - δ * (w 0 + w 1) / (2 * (δ + 1)) < t →
      erowlFormulaPos w δ (vec2 t t) = vec2 t t - (δ + 1)⁻¹ • erowlWeightAlpha w (1 / 2)) ∧
    (w 0 / (δ + 1) < t → t ≤ w 1 - δ * (w 0 + w 1) / (2 * (δ + 1)) →
      erowlFormulaPos w δ (vec2 t t) =
        vec2 (((δ + 1) * t - w 0) / (δ + 2)) (((δ + 1) * t - w 0) / (δ + 2))) ∧
    (t ≤ w 0 / (δ + 1) → erowlFormulaPos w δ (vec2 t t) = 0) := by
  have hc1 : 0 < δ + 1 := by linarith
  have hc2 : 0 < δ + 2 := by linarith
  have hdw : 0 < w 1 - w 0 := sub_pos.mpr hw
  have hbound : (w 0 + w 1) / (δ + 1) + w 1 - w 0 =
      2 * (w 1 - δ * (w 0 + w 1) / (2 * (δ + 1))) := by field_simp [hc1.ne']; ring
  have hslab : vec2 t t ∈ erowlSlab w δ := by
    rw [mem_erowlSlab_iff]; simp only [vec2_zero_apply, vec2_one_apply, sub_self, abs_zero]
    positivity
  refine ⟨fun hgt ↦ ?_, fun ha hb ↦ ?_, fun hle ↦ ?_⟩
  · have hc2_mem : vec2 t t ∈ erowlRegionC2 w δ := mem_erowlRegionC2_iff.mpr ⟨by
      rw [mem_erowlHalfspaceBackslashPlus_iff, hbound]
      simp only [vec2_zero_apply, vec2_one_apply]; linarith, hslab⟩
    have hnc1 := Set.disjoint_right.mp (disjoint_erowlRegionC1_erowlRegionC2 w δ) hc2_mem
    rw [erowlFormulaPos_apply, if_false_eq hnc1, if_true_eq hc2_mem,
      show erowlAlpha w δ (vec2 t t) = 1 / 2 by simp [erowlAlpha_apply]]
  · have hmul : δ * w 0 / (δ + 1) < δ * t := by
      simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left ha hδ
    have hc1_mem : vec2 t t ∈ erowlRegionC1 w δ := mem_erowlRegionC1_iff.mpr ⟨⟨by
      rw [mem_erowlHalfspaceBackslashMinus_iff, hbound]
      simp only [vec2_zero_apply, vec2_one_apply]; linarith, by
      rw [mem_erowlHalfspaceSlash1Plus_iff]; simp only [vec2_zero_apply, vec2_one_apply]; linarith⟩,
      by rw [mem_erowlHalfspaceSlash2Plus_iff]
         simp only [vec2_zero_apply, vec2_one_apply]; linarith⟩
    rw [erowlFormulaPos_apply, if_true_eq hc1_mem, erowlParamM_apply]
    refine ext_fin2 ?_ ?_ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply] <;>
      field_simp [hδ.ne', hc2.ne'] <;> ring
  · have hab : w 0 / (δ + 1) < w 1 - δ * (w 0 + w 1) / (2 * (δ + 1)) := by
      have : w 1 - δ * (w 0 + w 1) / (2 * (δ + 1)) - w 0 / (δ + 1) =
          (δ + 2) * (w 1 - w 0) / (2 * (δ + 1)) := by field_simp [hc1.ne']; ring
      linarith [show 0 < (δ + 2) * (w 1 - w 0) / (2 * (δ + 1)) by positivity]
    have hnc1 : vec2 t t ∉ erowlRegionC1 w δ := fun hc ↦ by
      have hs1 := mem_erowlHalfspaceSlash1Plus_iff.mp (mem_erowlRegionC1_iff.mp hc).1.2
      simp only [vec2_zero_apply, vec2_one_apply] at hs1
      have hmul := mul_le_mul_of_nonneg_left hle hδ.le
      rw [← mul_div_assoc] at hmul; linarith
    have hnc2 : vec2 t t ∉ erowlRegionC2 w δ := fun hc ↦ by
      have hbp := mem_erowlHalfspaceBackslashPlus_iff.mp (mem_erowlRegionC2_iff.mp hc).1
      rw [hbound] at hbp; simp only [vec2_zero_apply, vec2_one_apply] at hbp; linarith
    have ht0 : t ≤ (δ + 1)⁻¹ * w 0 := by rwa [← div_eq_inv_mul]
    have ht1 : t ≤ (δ + 1)⁻¹ * w 1 :=
      ht0.trans (mul_le_mul_of_nonneg_left hw.le (inv_nonneg.mpr hc1.le))
    rw [erowlFormulaPos_apply, if_false_eq hnc1, if_false_eq hnc2]
    simp only [vec2_zero_apply, vec2_one_apply, le_rfl, ↓reduceIte]
    exact ext_fin2 (by simp [ht0]) (by simp [ht1])

private lemma tendsto_erowlFormulaPos {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz0 : 0 ≤ z 0) (hz1 : 0 ≤ z 1) :
    Tendsto (fun δ : ℝ ↦ erowlFormulaPos w δ z) (𝓝[>] 0) (𝓝 (erowlZeroLimitPos w z)) := by
  have hw_sum_pos : 0 < w 0 + w 1 := by linarith
  have hdw_pos : 0 < w 1 - w 0 := sub_pos.mpr hw
  have hinv_tendsto : Tendsto (fun δ : ℝ ↦ (δ + 1)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hadd : Tendsto (fun δ : ℝ ↦ δ + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    simpa using hadd.inv₀ (by norm_num)
  have hpos_tendsto (v : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun δ : ℝ ↦ vecPosPart (z - (δ + 1)⁻¹ • v)) (𝓝[>] 0) (𝓝 (vecPosPart (z - v))) := by
    have hcoord (i : Fin 2) : Tendsto (fun δ : ℝ ↦ max (z i - (δ + 1)⁻¹ * v i) 0) (𝓝[>] 0)
        (𝓝 (max (z i - v i) 0)) := by
      simpa using (tendsto_const_nhds.sub (hinv_tendsto.mul tendsto_const_nhds)).max
        tendsto_const_nhds
    have hfun : (fun δ : ℝ ↦ vecPosPart (z - (δ + 1)⁻¹ • v)) =
        fun δ ↦ vec2 (max (z 0 - (δ + 1)⁻¹ * v 0) 0) (max (z 1 - (δ + 1)⁻¹ * v 1) 0) :=
      funext fun _ ↦ ext_fin2 (by simp) (by simp)
    rw [hfun, show vecPosPart (z - v) = vec2 (max (z 0 - v 0) 0) (max (z 1 - v 1) 0) from
      ext_fin2 (by simp) (by simp)]
    exact tendsto_vec2 (hcoord 0) (hcoord 1)
  rw [erowlZeroLimitPos_apply]; split_ifs with hgt heq
  · set gap := z 0 - z 1; have hgap : 0 < gap := sub_pos.mpr hgt
    have hε : 0 < min (gap / (w 1 - w 0)) (gap / (z 1 + 1)) :=
      lt_min (div_pos hgap hdw_pos) (div_pos hgap (by positivity))
    have hev : (fun δ : ℝ ↦ erowlFormulaPos w δ z) =ᶠ[𝓝[>] 0]
        fun δ ↦ vecPosPart (z - (δ + 1)⁻¹ • weightVec w) := by
      filter_upwards [Ioo_mem_nhdsGT hε] with δ ⟨hδ_pos, hδ_lt⟩
      have hc1_pos : 0 < δ + 1 := by linarith
      have hδ1 := (lt_div_iff₀ hdw_pos).mp (hδ_lt.trans_le (min_le_left _ _))
      have hδ2 := (lt_div_iff₀ (by positivity : 0 < z 1 + 1)).mp (hδ_lt.trans_le (min_le_right _ _))
      have hnc2 : z ∉ erowlRegionC2 w δ := fun hc ↦ by
        have hsl := mem_erowlSlab_iff.mp (mem_erowlRegionC2_iff.mp hc).2
        rw [abs_of_pos hgap, lt_div_iff₀ hc1_pos] at hsl; nlinarith
      have hnc1 : z ∉ erowlRegionC1 w δ := fun hc ↦ by
        linarith [mem_erowlHalfspaceSlash1Plus_iff.mp (mem_erowlRegionC1_iff.mp hc).1.2,
          show 0 ≤ δ * w 0 / (δ + 1) by positivity,
          show -z 0 + (δ + 1) * z 1 = -gap + δ * z 1 by dsimp [gap]; ring]
      rw [erowlFormulaPos_apply, if_false_eq hnc1, if_false_eq hnc2, if_true_eq hgt.le]
    exact (hpos_tendsto (weightVec w)).congr' hev.symm
  · set t := z 0
    rw [show z = vec2 t t from ext_fin2 (by simp [t]) (by simp [t, heq.symm])]
    rcases le_or_gt (w 1) t with htw1 | htw1
    · have hev : (fun δ : ℝ ↦ erowlFormulaPos w δ (vec2 t t)) =ᶠ[𝓝[>] 0]
          fun δ ↦ vec2 t t - (δ + 1)⁻¹ • erowlWeightAlpha w (1 / 2) := by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        exact (erowlFormulaPos_diag_cases hw hδ).1
          (by linarith [show 0 < δ * (w 0 + w 1) / (2 * (δ + 1)) by positivity])
      rw [show (2⁻¹ : ℝ) • (vecPosPart (vec2 t t - weightVec w) +
          vecPosPart (vec2 t t - weightSwap w)) = vec2 t t - (1 : ℝ) • erowlWeightAlpha w (1 / 2)
        from ext_fin2 (by simp [show w 0 ≤ t by linarith, htw1]; ring)
          (by simp [show w 0 ≤ t by linarith, htw1]; ring)]
      exact (tendsto_const_nhds.sub (hinv_tendsto.smul tendsto_const_nhds)).congr' hev.symm
    · by_cases hact : w 0 ≤ t ∧ 0 < t
      · rcases hact with ⟨htw0, ht_pos⟩
        have hε : 0 < 2 * (w 1 - t) / (w 0 + w 1) := by positivity
        have hev : (fun δ : ℝ ↦ erowlFormulaPos w δ (vec2 t t)) =ᶠ[𝓝[>] 0]
            fun δ ↦ vec2 (((δ + 1) * t - w 0) / (δ + 2)) (((δ + 1) * t - w 0) / (δ + 2)) := by
          filter_upwards [Ioo_mem_nhdsGT hε] with δ ⟨hδ_pos, hδ_lt⟩
          have ha : w 0 / (δ + 1) < t := by
            rcases eq_or_lt_of_le htw0 with heq_w | hlt
            · rw [heq_w]; exact div_lt_self ht_pos (by linarith)
            · exact (div_le_self hw0 (by linarith)).trans_lt hlt
          have hb : t ≤ w 1 - δ * (w 0 + w 1) / (2 * (δ + 1)) := by
            have hle : δ * (w 0 + w 1) / (2 * (δ + 1)) ≤ δ * (w 0 + w 1) / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
            linarith [(lt_div_iff₀ hw_sum_pos).mp hδ_lt]
          exact (erowlFormulaPos_diag_cases hw hδ_pos).2.1 ha hb
        rw [show (2⁻¹ : ℝ) • (vecPosPart (vec2 t t - weightVec w) +
            vecPosPart (vec2 t t - weightSwap w)) = vec2 ((t - w 0) / 2) ((t - w 0) / 2) from
          ext_fin2 (by simp [htw0, htw1.le]; ring) (by simp [htw0, htw1.le]; ring)]
        have hc : ContinuousAt (fun δ : ℝ ↦ ((δ + 1) * t - w 0) / (δ + 2)) 0 :=
          (((continuous_id.add continuous_const).mul continuous_const).sub
            continuous_const).continuousAt.div
            (continuous_id.add continuous_const).continuousAt (by norm_num)
        have hsc : Tendsto (fun δ : ℝ ↦ ((δ + 1) * t - w 0) / (δ + 2)) (𝓝[>] 0)
            (𝓝 ((t - w 0) / 2)) := by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        exact (tendsto_vec2 hsc hsc).congr' hev.symm
      · have hcase : t < w 0 ∨ t = 0 := (lt_or_ge t (w 0)).imp_right fun hge ↦
          le_antisymm (not_lt.mp fun hp ↦ hact ⟨hge, hp⟩) hz0
        set ε : ℝ := if t < w 0 then (w 0 - t) / (t + 1) else 1
        have hε : 0 < ε := by
          dsimp [ε]; split_ifs with hlt
          · exact div_pos (sub_pos.mpr hlt) (by positivity)
          · norm_num
        have hev : (fun δ : ℝ ↦ erowlFormulaPos w δ (vec2 t t)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhdsGT hε] with δ ⟨hδ_pos, hδ_lt⟩
          refine (erowlFormulaPos_diag_cases hw hδ_pos).2.2 ?_
          rcases hcase with hlt | ht0
          · rw [le_div_iff₀ (by linarith : 0 < δ + 1)]
            dsimp [ε] at hδ_lt; rw [if_true_eq hlt] at hδ_lt
            nlinarith [(lt_div_iff₀ (by positivity : 0 < t + 1)).mp hδ_lt]
          · rw [ht0]; positivity
        have ht_le_w0 : t ≤ w 0 := hcase.elim le_of_lt (fun h0 ↦ h0 ▸ hw0)
        rw [show (2⁻¹ : ℝ) • (vecPosPart (vec2 t t - weightVec w) +
            vecPosPart (vec2 t t - weightSwap w)) = 0 from
          ext_fin2 (by simp [ht_le_w0, htw1.le]) (by simp [ht_le_w0, htw1.le])]
        exact tendsto_const_nhds.congr' hev.symm
  · have hlt : z 0 < z 1 := lt_of_le_of_ne (not_lt.mp hgt) heq
    set gap := z 1 - z 0; have hgap : 0 < gap := sub_pos.mpr hlt
    have hε : 0 < min (gap / (w 1 - w 0)) (gap / (z 0 + 1)) :=
      lt_min (div_pos hgap hdw_pos) (div_pos hgap (by positivity))
    have hev : (fun δ : ℝ ↦ erowlFormulaPos w δ z) =ᶠ[𝓝[>] 0]
        fun δ ↦ vecPosPart (z - (δ + 1)⁻¹ • weightSwap w) := by
      filter_upwards [Ioo_mem_nhdsGT hε] with δ ⟨hδ_pos, hδ_lt⟩
      have hc1_pos : 0 < δ + 1 := by linarith
      have hδ1 := (lt_div_iff₀ hdw_pos).mp (hδ_lt.trans_le (min_le_left _ _))
      have hδ2 := (lt_div_iff₀ (by positivity : 0 < z 0 + 1)).mp (hδ_lt.trans_le (min_le_right _ _))
      have hnc2 : z ∉ erowlRegionC2 w δ := fun hc ↦ by
        have hsl := mem_erowlSlab_iff.mp (mem_erowlRegionC2_iff.mp hc).2
        rw [abs_sub_comm, abs_of_pos hgap, lt_div_iff₀ hc1_pos] at hsl; nlinarith
      have hnc1 : z ∉ erowlRegionC1 w δ := fun hc ↦ by
        linarith [mem_erowlHalfspaceSlash2Plus_iff.mp (mem_erowlRegionC1_iff.mp hc).2,
          show 0 ≤ δ * w 0 / (δ + 1) by positivity,
          show (δ + 1) * z 0 - z 1 = -gap + δ * z 0 by dsimp [gap]; ring]
      rw [erowlFormulaPos_apply, if_false_eq hnc1, if_false_eq hnc2,
        if_false_eq (not_le_of_gt hlt)]
    exact (hpos_tendsto (weightSwap w)).congr' hev.symm

/-- **Pointwise $\delta \downarrow 0$ convergence of eROWL shrinkage**: for $0 \le w_1 < w_2$ and
every $\mathbf{x} \in \mathbb{R}^2$, $\lim_{\delta \downarrow 0} R_\delta(\mathbf{x}) =
\mathrm{erowlZeroLimit}\,\mathbf{w}\,\mathbf{x} \in \mathsf{R}(\mathbf{x})$. -/
theorem tendsto_erowlShrinkage {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun δ : ℝ ↦ erowlShrinkage w δ x) (𝓝[>] 0) (𝓝 (erowlZeroLimit w x)) ∧
      erowlZeroLimit w x ∈ rowlRelaxedOp w x := by
  constructor
  · have hev : (fun δ : ℝ ↦ erowlShrinkage w δ x) =ᶠ[𝓝[>] 0]
        fun δ ↦ vec2 (vecSign x 0 * erowlFormulaPos w δ (vecAbs x) 0)
          (vecSign x 1 * erowlFormulaPos w δ (vecAbs x) 1) := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [erowlShrinkage_eq_formula hw0 hw hδ x, erowlFormula_apply]
      exact ext_fin2 (by simp) (by simp)
    have ht_pos := tendsto_erowlFormulaPos (z := vecAbs x) hw0 hw (by simp) (by simp)
    have hc_coord (i : Fin 2) :
        Tendsto (fun δ : ℝ ↦ vecSign x i * erowlFormulaPos w δ (vecAbs x) i) (𝓝[>] 0)
          (𝓝 (vecSign x i * erowlZeroLimitPos w (vecAbs x) i)) :=
      tendsto_const_nhds.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).continuousAt.tendsto.comp ht_pos)
    rw [show erowlZeroLimit w x = vec2 (vecSign x 0 * erowlZeroLimitPos w (vecAbs x) 0)
        (vecSign x 1 * erowlZeroLimitPos w (vecAbs x) 1) by
      rw [erowlZeroLimit_apply]; exact ext_fin2 (by simp) (by simp)]
    exact (tendsto_vec2 (hc_coord 0) (hc_coord 1)).congr' hev.symm
  · rw [rowlRelaxedOp_apply, erowlZeroLimit_apply]
    refine ⟨erowlZeroLimitPos w (vecAbs x), ?_, rfl⟩
    rw [rowlRelaxedOpPos_apply, erowlZeroLimitPos_apply]; split_ifs with h1 h2
    · exact Set.mem_singleton _
    · rw [closure_convexHull_pair_fin2, segment_eq_image]
      exact ⟨2⁻¹, ⟨by norm_num, by norm_num⟩,
        ext_fin2 (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          (by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)⟩
    · exact Set.mem_singleton _

/-- Explicit midpoint formula for $\mathrm{erowlZeroLimit}$ along the nonnegative diagonal
$\mathbf{x} = [t, t]^\top$ ($t \ge 0$). -/
theorem erowlZeroLimit_diag_eq {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 ≤ w 1) {t : ℝ}
    (ht : 0 ≤ t) :
    erowlZeroLimit w (vec2 t t) =
      (2⁻¹ : ℝ) • (vecPosPart (vec2 t t - weightVec w) + vecPosPart (vec2 t t - weightSwap w)) := by
  have hw1 : 0 ≤ w 1 := hw0.trans hw
  rw [erowlZeroLimit_apply, show vecAbs (vec2 t t) = vec2 t t from
    ext_fin2 (by simp [abs_of_nonneg ht]) (by simp [abs_of_nonneg ht]), erowlZeroLimitPos_apply]
  simp only [vec2_zero_apply, vec2_one_apply, lt_irrefl, ↓reduceIte]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · exact ext_fin2 (by simp [hw0, hw1]) (by simp [hw0, hw1])
  · exact ext_fin2 (by simp [Real.sign_of_pos hpos]) (by simp [Real.sign_of_pos hpos])

/-- Exact characterization of when the diagonal $\delta \downarrow 0$ limit equals
$[t, t]^\top - \mathbf{w}_{1/2}$: for $0 \le w_1 < w_2$ and $t \ge 0$, equality holds iff
$t \ge w_2$. -/
theorem erowlZeroLimit_diag_eq_sub_weightHalf_iff {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {t : ℝ} (ht : 0 ≤ t) :
    erowlZeroLimit w (vec2 t t) = vec2 t t - erowlWeightAlpha w (1 / 2) ↔ w 1 ≤ t := by
  rw [erowlZeroLimit_diag_eq hw0 hw.le ht]
  refine ⟨fun heq ↦ ?_, fun hge ↦ ?_⟩
  · have h0 := congrArg (· 0) heq
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, vecPosPart_apply,
      vec2_zero_apply, weightVec_zero_apply, weightSwap_zero_apply,
      erowlWeightAlpha_zero_apply] at h0
    by_contra hlt; push Not at hlt
    rw [max_eq_right (by linarith : t - w 1 ≤ 0)] at h0; linarith [le_max_left (t - w 0) 0]
  · exact ext_fin2 (by simp [show w 0 ≤ t by linarith, hge]; ring)
      (by simp [show w 0 ≤ t by linarith, hge]; ring)

/-- For $0 \le w_1 < w_2$ and $t \ge w_2$, $\lim_{\delta \downarrow 0} R_\delta([t, t]^\top) =
[t, t]^\top - \mathbf{w}_{1/2}$. -/
theorem tendsto_erowlShrinkage_diag_of_ge {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {t : ℝ} (ht : w 1 ≤ t) :
    Tendsto (fun δ : ℝ ↦ erowlShrinkage w δ (vec2 t t)) (𝓝[>] 0)
      (𝓝 (vec2 t t - erowlWeightAlpha w (1 / 2))) := by
  rw [← (erowlZeroLimit_diag_eq_sub_weightHalf_iff hw0 hw ((hw0.trans hw.le).trans ht)).mpr ht]
  exact (tendsto_erowlShrinkage hw0 hw (vec2 t t)).1

/-- At $\mathbf{0} \in \{\mathbf{x} \in \mathbb{R}_+^2 \mid x_1 = x_2\}$, for $0 \le w_1 < w_2$,
$R_\delta(\mathbf{0}) = \mathbf{0}$ for every $\delta > 0$, whereas
$\mathbf{0} - \mathbf{w}_{1/2} \ne \mathbf{0}$, so $R_\delta(\mathbf{0})$ does not converge to
$\mathbf{0} - \mathbf{w}_{1/2}$ as $\delta \downarrow 0$. -/
theorem not_tendsto_erowlShrinkage_zero_sub_weightHalf {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) :
    (∀ δ : ℝ, 0 < δ → erowlShrinkage w δ 0 = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) - erowlWeightAlpha w (1 / 2) ≠ 0 ∧
      ¬ Tendsto (fun δ : ℝ ↦ erowlShrinkage w δ 0) (𝓝[>] 0)
        (𝓝 (0 - erowlWeightAlpha w (1 / 2))) := by
  have h0_eq : ∀ δ : ℝ, 0 < δ → erowlShrinkage w δ 0 = 0 := fun δ hδ ↦ by
    rw [erowlShrinkage_eq_formula hw0 hw hδ 0, erowlFormula_apply]
    exact ext_fin2 (by simp) (by simp)
  have hne : (0 : EuclideanSpace ℝ (Fin 2)) - erowlWeightAlpha w (1 / 2) ≠ 0 := fun heq ↦ by
    have h0 := congrArg (· 0) heq
    simp only [PiLp.sub_apply, PiLp.zero_apply, erowlWeightAlpha_zero_apply] at h0; linarith
  have hev : (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) =ᶠ[𝓝[>] 0] fun δ ↦ erowlShrinkage w δ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦ (h0_eq δ hδ).symm
  exact ⟨h0_eq, hne, fun htend ↦ hne (tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev))⟩

/-- At the strictly positive diagonal point $\mathbf{x} = [\frac{w_1 + w_2}{2},
\frac{w_1 + w_2}{2}]^\top$, for $0 \le w_1 < w_2$, $\lim_{\delta \downarrow 0} R_\delta(\mathbf{x})
\ne \mathbf{x} - \mathbf{w}_{1/2}$. -/
theorem not_tendsto_erowlShrinkage_mid_diag_sub_weightHalf {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) :
    let x := vec2 ((w 0 + w 1) / 2) ((w 0 + w 1) / 2)
    0 < x 0 ∧ x 0 = x 1 ∧
      ¬ Tendsto (fun δ : ℝ ↦ erowlShrinkage w δ x) (𝓝[>] 0)
        (𝓝 (x - erowlWeightAlpha w (1 / 2))) := by
  dsimp only; set t := (w 0 + w 1) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have ht_lt : t < w 1 := by dsimp [t]; linarith
  refine ⟨by simp [ht_pos], by simp, fun htend ↦ ht_lt.not_ge
    ((erowlZeroLimit_diag_eq_sub_weightHalf_iff hw0 hw ht_pos.le).mp
      (tendsto_nhds_unique (tendsto_erowlShrinkage hw0 hw (vec2 t t)).1 htend))⟩

/-! ### 2. Selection non-surjectivity, surjectivity of $R_\delta$, convex-gradient structure,
diagonal alignment, and reparameterization -/

/-- Global finiteness, convexity, and continuity of
$\widetilde{\Omega}_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2$ on $\mathbb{R}^2$ for
$0 \le w_1 < w_2$. -/
theorem convexOn_and_continuous_weaklyConvexEnv_rowlPenalty_add_halfNormSq {w : Fin 2 → ℝ}
    (hw0 : 0 ≤ w 0) (hw : w 0 < w 1) :
    (∀ x : EuclideanSpace ℝ (Fin 2), weaklyConvexEnv (rowlPenalty w) x + halfNormSq x ≠ ⊤) ∧
      ConvexOn ℝ Set.univ (fun x ↦ (weaklyConvexEnv (rowlPenalty w) x + halfNormSq x).toReal) ∧
      Continuous (fun x ↦ (weaklyConvexEnv (rowlPenalty w) x + halfNormSq x).toReal) := by
  have hg0 := inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le
  have hval (x : EuclideanSpace ℝ (Fin 2)) :
      weaklyConvexEnv (rowlPenalty w) x + halfNormSq x =
        ((rowlEnvExact w x + (2 : ℝ)⁻¹ * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw x, VariationalAnalysis.halfNormSq_apply,
      ← EReal.coe_add]
  have hfin : ∀ x, weaklyConvexEnv (rowlPenalty w) x + halfNormSq x ≠ ⊤ := fun x ↦ by
    rw [hval x]; exact EReal.coe_ne_top _
  have hdom : {x | weaklyConvexEnv (rowlPenalty w) x + halfNormSq x ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall hfin
  refine ⟨hfin, hdom ▸ TauCeti.convexOn_toReal hg0.convex_epigraph hg0.ne_bot, ?_⟩
  rw [show (fun x ↦ (weaklyConvexEnv (rowlPenalty w) x + halfNormSq x).toReal) =
      fun x ↦ rowlEnvExact w x + (2 : ℝ)⁻¹ * ‖x‖ ^ 2 from
    funext fun x ↦ by rw [hval x, EReal.toReal_coe]]
  exact (continuous_rowlEnvExact w).add (continuous_const.mul (continuous_norm.pow 2))

/-- Canonical single-valued ROWL shrinkage selection choosing $(|\mathbf{x}| - \mathbf{w})_+$ when
$|x_2| \le |x_1|$ and $(|\mathbf{x}| - \mathbf{w}_\downarrow)_+$ otherwise. -/
noncomputable def rowlShrinkageCanonical (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  hadamard (vecSign x) (if |x 1| ≤ |x 0| then vecPosPart (vecAbs x - weightVec w)
    else vecPosPart (vecAbs x - weightSwap w))
theorem rowlShrinkageCanonical_def (w : Fin 2 → ℝ) :
    rowlShrinkageCanonical w = fun x ↦ hadamard (vecSign x)
      (if |x 1| ≤ |x 0| then vecPosPart (vecAbs x - weightVec w)
       else vecPosPart (vecAbs x - weightSwap w)) := by rfl
@[grind =] theorem rowlShrinkageCanonical_apply (w : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rowlShrinkageCanonical w x = hadamard (vecSign x)
      (if |x 1| ≤ |x 0| then vecPosPart (vecAbs x - weightVec w)
       else vecPosPart (vecAbs x - weightSwap w)) := by rfl

/-- Selection property `rowlShrinkageCanonical w x ∈ proxSet (rowlPenalty w) x` for
$0 \le w_1 < w_2$. -/
theorem isSelection_rowlShrinkageCanonical {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1) :
    IsSelection (rowlShrinkageCanonical w) (proxSet (rowlPenalty w)) := by
  rw [isSelection_iff]; intro x
  rw [proxSet_rowlPenalty_eq hw0 hw x, rowlProxFormula_apply, rowlShrinkageCanonical_apply]
  refine ⟨_, ?_, rfl⟩
  rw [rowlProxFormulaPos_apply]; simp only [vecAbs_apply]
  by_cases hlt : |x 1| < |x 0|
  · simp [hlt, hlt.le]
  · by_cases heq : |x 0| = |x 1|
    · simp [heq]
    · have hgt : ¬ |x 1| ≤ |x 0| := fun hle ↦ heq (le_antisymm (not_lt.mp hlt) hle)
      simp [hlt, heq, hgt]

/-- Selection property `rowlShrinkageCanonical w x ∈ rowlRelaxedOp w x` for $0 \le w_1 < w_2$. -/
theorem isSelection_rowlShrinkageCanonical_rowlRelaxedOp {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) :
    IsSelection (rowlShrinkageCanonical w) (rowlRelaxedOp w) :=
  (isSelection_proxSet_weaklyConvexEnv_of_isSelection (isProperPotential_rowlPenalty w)
    (isSelection_rowlShrinkageCanonical hw0 hw)).mono fun x ↦ by
      rw [proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw x]

private lemma eq_diag_of_mem_rowlRelaxedOp_of_pos_sum {w : Fin 2 → ℝ} (hw : w 0 < w 1)
    {p x : EuclideanSpace ℝ (Fin 2)} (hp0 : 0 < p 0) (hp1 : 0 < p 1)
    (hsum : p 0 + p 1 = w 1 - w 0 + 2) (hdiff : |p 0 - p 1| ≤ w 1 - w 0)
    (hmem : p ∈ rowlRelaxedOp w x) :
    x = vec2 (w 1 + 1) (w 1 + 1) := by
  rw [rowlRelaxedOp_apply] at hmem; rcases hmem with ⟨y, hy, hpy⟩
  have hy_nn (i : Fin 2) : 0 ≤ y i := by
    rw [rowlRelaxedOpPos_apply] at hy; split_ifs at hy
    · rw [Set.mem_singleton_iff.mp hy, vecPosPart_apply]; exact le_max_right _ _
    · rw [closure_convexHull_pair_fin2, segment_eq_image] at hy
      rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecPosPart_apply]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (le_max_right _ _))
        (mul_nonneg ht0 (le_max_right _ _))
    · rw [Set.mem_singleton_iff.mp hy, vecPosPart_apply]; exact le_max_right _ _
  have hx_pos (i : Fin 2) (hpi : 0 < p i) : 0 < x i := by
    have hi := congrArg (· i) hpy; simp only [hadamard_apply, vecSign_apply] at hi
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · rw [Real.sign_of_neg hneg] at hi; linarith [hy_nn i]
    · rw [hzero, Real.sign_zero, zero_mul] at hi; linarith
  have hx0 := hx_pos 0 hp0; have hx1 := hx_pos 1 hp1
  have hpy_eq : p = y := hpy.symm.trans
    (ext_fin2 (by simp [Real.sign_of_pos hx0]) (by simp [Real.sign_of_pos hx1]))
  rw [← hpy_eq, show vecAbs x = x from
    ext_fin2 (by simp [abs_of_pos hx0]) (by simp [abs_of_pos hx1]), rowlRelaxedOpPos_apply] at hy
  have hmax_pos {a b : ℝ} (ha : 0 < a) (heq : a = max b 0) : a = b := by
    rcases le_total b 0 with h | h <;> [ (rw [max_eq_right h] at heq; linarith);
      rwa [max_eq_left h] at heq ]
  split_ifs at hy with hgt heq
  · rw [Set.mem_singleton_iff] at hy
    linarith [hmax_pos hp0 (by simpa using congrArg (· 0) hy),
      hmax_pos hp1 (by simpa using congrArg (· 1) hy), (abs_le.mp hdiff).2]
  · rw [closure_convexHull_pair_fin2, segment_eq_image] at hy
    rcases hy with ⟨s, _, hs_eq⟩
    have h0 := congrArg (· 0) hs_eq; have h1 := congrArg (· 1) hs_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecPosPart_apply, PiLp.sub_apply,
      weightVec_zero_apply, weightVec_one_apply, weightSwap_zero_apply, weightSwap_one_apply,
      heq] at h0 h1
    have hsum_eq : p 0 + p 1 = max (x 1 - w 0) 0 + max (x 1 - w 1) 0 := by linarith
    have hx1_gt : w 1 < x 1 := by
      by_contra hle; push Not at hle
      rw [max_eq_right (by linarith : x 1 - w 1 ≤ 0)] at hsum_eq
      linarith [show max (x 1 - w 0) 0 ≤ w 1 - w 0 from max_le (by linarith) (by linarith)]
    rw [max_eq_left (by linarith : 0 ≤ x 1 - w 0),
      max_eq_left (by linarith : 0 ≤ x 1 - w 1)] at hsum_eq
    have hx1_val : x 1 = w 1 + 1 := by linarith
    exact ext_fin2 (by simp [heq, hx1_val]) (by simp [hx1_val])
  · rw [Set.mem_singleton_iff] at hy
    have hlt : x 0 < x 1 := lt_of_le_of_ne (not_lt.mp hgt) heq
    linarith [hmax_pos hp0 (by simpa using congrArg (· 0) hy),
      hmax_pos hp1 (by simpa using congrArg (· 1) hy), (abs_le.mp hdiff).1]

/-- **Non-surjectivity of every selection of $\mathsf{R}$**: for $w_1 < w_2$ and every
single-valued selection $U : \mathbb{R}^2 \to \mathbb{R}^2$ of $\mathsf{R}$,
$\mathrm{ran}\,U \ne \mathbb{R}^2$ even though
$\widetilde{\Omega}_{\mathbf{w}} + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(\mathbb{R}^2)$ is globally
finite, convex, and continuous. -/
theorem range_ne_univ_of_isSelection_rowlRelaxedOp {w : Fin 2 → ℝ} (hw : w 0 < w 1)
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hU : IsSelection U (rowlRelaxedOp w)) :
    Set.range U ≠ Set.univ := by
  intro hrange
  let p₁ : EuclideanSpace ℝ (Fin 2) := vec2 (w 1 - w 0 + 1) 1
  let p₂ : EuclideanSpace ℝ (Fin 2) := vec2 1 (w 1 - w 0 + 1)
  obtain ⟨x₁, hx₁⟩ : p₁ ∈ Set.range U := hrange ▸ Set.mem_univ p₁
  obtain ⟨x₂, hx₂⟩ : p₂ ∈ Set.range U := hrange ▸ Set.mem_univ p₂
  have hx₁_eq : x₁ = vec2 (w 1 + 1) (w 1 + 1) :=
    eq_diag_of_mem_rowlRelaxedOp_of_pos_sum (p := p₁) (x := x₁) hw
      (by simp [p₁]; linarith) (by simp [p₁]) (by simp [p₁]; ring)
      (by simp [p₁, abs_of_pos (sub_pos.mpr hw)]) (hx₁ ▸ hU.mem x₁)
  have hx₂_eq : x₂ = vec2 (w 1 + 1) (w 1 + 1) :=
    eq_diag_of_mem_rowlRelaxedOp_of_pos_sum (p := p₂) (x := x₂) hw
      (by simp [p₂]) (by simp [p₂]; linarith) (by simp [p₂]; ring)
      (by simp only [p₂, vec2_zero_apply, vec2_one_apply,
            show 1 - (w 1 - w 0 + 1) = -(w 1 - w 0) by ring, abs_neg,
            abs_of_pos (sub_pos.mpr hw)]; exact le_rfl) (hx₂ ▸ hU.mem x₂)
  have h0 := congrArg (· 0) (hx₁.symm.trans ((congrArg U (hx₁_eq.trans hx₂_eq.symm)).trans hx₂))
  simp only [p₁, p₂, vec2_zero_apply] at h0; linarith

/-- Envelope-proximity formulation of selection non-surjectivity: for $0 \le w_1 < w_2$, no
single-valued selection of $\mathbf{Prox}_{\widetilde{\Omega}_{\mathbf{w}}}$ is surjective onto
$\mathbb{R}^2$. -/
theorem range_ne_univ_of_isSelection_proxSet_weaklyConvexEnv {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 < w 1) {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hU : IsSelection U (proxSet (weaklyConvexEnv (rowlPenalty w)))) :
    Set.range U ≠ Set.univ :=
  range_ne_univ_of_isSelection_rowlRelaxedOp hw
    (hU.mono fun x ↦ by rw [proxSet_weaklyConvexEnv_rowlPenalty_eq hw0 hw x])

/-- **Surjectivity of eROWL shrinkage**: for $0 \le w_1 < w_2$ and $\delta > 0$,
$\mathrm{ran}\,R_\delta = \mathbb{R}^2$. -/
theorem range_erowlShrinkage_eq_univ {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) :
    Set.range (erowlShrinkage w δ) = Set.univ := by
  rw [erowlShrinkage_def, range_sProx_inv_add_one_mul_eq_univ_iff
    (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw.le) hδ]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw x]; exact EReal.coe_ne_top _
  · have htr : (fun x ↦ (weaklyConvexEnv (rowlPenalty w) x).toReal) = rowlEnvExact w :=
      funext fun x ↦ by rw [weaklyConvexEnv_rowlPenalty_eq_exact hw0 hw x, EReal.toReal_coe]
    rw [htr]; exact continuous_rowlEnvExact w

/-- **$(1 + 1 / \delta)$-Lipschitz continuity of eROWL shrinkage**: for $0 \le w_1 \le w_2$ and
$\delta > 0$, $R_\delta$ is $(1 + 1 / \delta)$-Lipschitz on $\mathbb{R}^2$. -/
theorem lipschitzWith_erowlShrinkage {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 ≤ w 1)
    {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith ⟨1 + 1 / δ, by positivity⟩ (erowlShrinkage w δ) := by
  have hc1 : 0 < δ + 1 := by linarith
  have hρ : (δ + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlip := lipschitzWith_sProx_of_inGamma0_add hρ
    (inGamma0_div_add_one_add_inv_halfNormSq
      (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw) hδ)
  have hk : (⟨(1 - (δ + 1)⁻¹)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ : ℝ≥0) =
      ⟨1 + 1 / δ, by positivity⟩ := by
    ext; change (1 - (δ + 1)⁻¹)⁻¹ = 1 + 1 / δ; field_simp [hδ.ne', hc1.ne']; ring
  rwa [hk, ← erowlShrinkage_def] at hlip

/-- **Convex-gradient representation of eROWL shrinkage**: for $0 \le w_1 \le w_2$ and
$\delta > 0$, there exists a Fréchet-differentiable convex potential
$\psi : \mathbb{R}^2 \to \mathbb{R}$ (with $(\psi(\cdot) : \overline{\mathbb{R}}) \in
\Gamma_0(\mathbb{R}^2)$) whose gradient is $R_\delta$ with Lipschitz constant $1 + 1 / \delta$. -/
theorem exists_convexOn_hasLipschitzGrad_erowlShrinkage {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0)
    (hw : w 0 ≤ w 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℝ, ConvexOn ℝ Set.univ ψ ∧
      InGamma0 (fun x ↦ (ψ x : EReal)) ∧
      TauCeti.HasLipschitzGrad (1 + 1 / δ) ψ (erowlShrinkage w δ) := by
  obtain ⟨ψ, hψ_conv, hLip⟩ := exists_convexOn_hasLipschitzGrad_sProx_inv_add_one_mul
    (inGamma0_weaklyConvexEnv_rowlPenalty_add_halfNormSq hw0 hw) hδ
  exact ⟨ψ, hψ_conv, inGamma0_coe_of_hasLipschitzGrad hψ_conv hLip,
    erowlShrinkage_def w δ ▸ hLip⟩

/-- **Diagonal displacement alignment of eROWL shrinkage**: for $0 \le w_1 < w_2$, $\delta > 0$,
and $t \ge 0$, the displacement vector $R_\delta([t, t]^\top) - [t, t]^\top$ on the nonnegative
diagonal is a nonnegative scalar multiple of $[-1, -1]^\top$. -/
theorem erowlShrinkage_diag_displacement {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw : w 0 < w 1)
    {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ c ≥ (0 : ℝ), erowlShrinkage w δ (vec2 t t) - vec2 t t = c • vec2 (-1) (-1) := by
  have hc1_pos : 0 < δ + 1 := by linarith
  have hc2_pos : 0 < δ + 2 := by linarith
  have hw1 : 0 ≤ w 1 := hw0.trans hw.le
  obtain ⟨hd1, hd2, hd3⟩ := erowlFormulaPos_diag_cases hw (t := t) hδ
  rw [erowlShrinkage_eq_formulaPos hw0 hw hδ (by simp [ht]) (by simp [ht])]
  rcases lt_or_ge (w 1 - δ * (w 0 + w 1) / (2 * (δ + 1))) t with hgt | hle
  · rw [hd1 hgt]
    refine ⟨(w 0 + w 1) / (2 * (δ + 1)), by positivity, ext_fin2 ?_ ?_⟩ <;>
      (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply,
         erowlWeightAlpha_zero_apply, erowlWeightAlpha_one_apply];
       field_simp [hc1_pos.ne']; ring)
  · rcases lt_or_ge (w 0 / (δ + 1)) t with ha | ha
    · rw [hd2 ha hle]
      refine ⟨(t + w 0) / (δ + 2), by positivity, ext_fin2 ?_ ?_⟩ <;>
        (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero_apply, vec2_one_apply];
         field_simp [hc2_pos.ne']; ring)
    · rw [hd3 ha]; exact ⟨t, ht, ext_fin2 (by simp) (by simp)⟩

/-- Reparameterized slab half-width $\eta(\mathbf{w}, \delta) =
\frac{(w_2 - w_1)\delta}{\delta + 1}$. -/
noncomputable def erowlEta (w : Fin 2 → ℝ) (δ : ℝ) : ℝ := (w 1 - w 0) * δ / (δ + 1)
theorem erowlEta_def (w : Fin 2 → ℝ) (δ : ℝ) : erowlEta w δ = (w 1 - w 0) * δ / (δ + 1) := by rfl
@[grind =]
theorem erowlEta_apply (w : Fin 2 → ℝ) (δ : ℝ) : erowlEta w δ = (w 1 - w 0) * δ / (δ + 1) := by rfl

/-- Reparameterized scaled weight vector $\widetilde{\mathbf{w}}(\mathbf{w}, \delta) =
\mathbf{w} / (\delta + 1)$. -/
noncomputable def erowlTildeW (w : Fin 2 → ℝ) (δ : ℝ) : Fin 2 → ℝ := fun i ↦ w i / (δ + 1)
theorem erowlTildeW_def (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlTildeW w δ = fun i ↦ w i / (δ + 1) := by rfl
@[simp, grind =]
theorem erowlTildeW_apply (w : Fin 2 → ℝ) (δ : ℝ) (i : Fin 2) :
    erowlTildeW w δ i = w i / (δ + 1) := by rfl

/-- Representation of the hyperslab $\mathcal{S}$ directly in terms of $\eta$:
$\mathcal{S} = \{\mathbf{x} \in \mathbb{R}^2 \mid |x_1 - x_2| < \eta\}$. -/
theorem erowlSlab_eq_eta (w : Fin 2 → ℝ) (δ : ℝ) :
    erowlSlab w δ = {x | |x 0 - x 1| < erowlEta w δ} := by
  ext x; rw [mem_erowlSlab_iff, Set.mem_ofPred_eq, erowlEta_apply, mul_comm]

/-- Bijective reconstruction of $(\mathbf{w}, \delta)$ from
$(\eta, \widetilde{\mathbf{w}})$ for $w_1 < w_2$ and $\delta > 0$:
$\widetilde{w}_2 - \widetilde{w}_1 > 0$, $\delta = \eta / (\widetilde{w}_2 - \widetilde{w}_1)$,
and $w_i = (\delta + 1)\widetilde{w}_i$. -/
theorem erowl_reconstruct_from_eta_tildeW {w : Fin 2 → ℝ} (hw : w 0 < w 1) {δ : ℝ}
    (hδ : 0 < δ) :
    let η := erowlEta w δ
    let wTilde := erowlTildeW w δ
    0 < wTilde 1 - wTilde 0 ∧
      δ = η / (wTilde 1 - wTilde 0) ∧
      w = fun i ↦ (η / (wTilde 1 - wTilde 0) + 1) * wTilde i := by
  have hc1 : 0 < δ + 1 := by linarith
  have hdw : 0 < w 1 - w 0 := sub_pos.mpr hw
  dsimp only
  have hdiff_eq : erowlTildeW w δ 1 - erowlTildeW w δ 0 = (w 1 - w 0) / (δ + 1) := by
    simp only [erowlTildeW_apply]; ring
  have hdiff_pos : 0 < erowlTildeW w δ 1 - erowlTildeW w δ 0 := by rw [hdiff_eq]; positivity
  have hδ_eq : δ = erowlEta w δ / (erowlTildeW w δ 1 - erowlTildeW w δ 0) := by
    rw [hdiff_eq, erowlEta_apply]; field_simp [hc1.ne', hdw.ne']
  refine ⟨hdiff_pos, hδ_eq, ?_⟩
  ext i; rw [← hδ_eq, erowlTildeW_apply]; field_simp [hc1.ne']

/-- **Reparameterization invariance of $R_\delta$ in terms of $(\eta, \widetilde{\mathbf{w}})$**:
if $(w, \delta)$ and $(w', \delta')$ with $w_1 < w_2$, $w'_1 < w'_2$, $\delta > 0$, $\delta' > 0$
induce the same $(\eta, \widetilde{\mathbf{w}})$, then their closed-form positive-orthant
operators and global shrinkage operators $R_\delta$ coincide, and on $\mathcal{C}_2$ and outside
$\mathcal{C}_1 \cup \mathcal{C}_2$ the formula depends directly on $(\eta, \widetilde{\mathbf{w}})$
via $\mathcal{H}_{\backslash}^- = \{x_1 + x_2 \le 2\widetilde{w}_2 + \eta\}$ and
$\alpha(\mathbf{x}) = \frac{1}{2} + \frac{x_1 - x_2}{2\eta}$. -/
theorem erowlFormulaPos_eq_of_eta_tildeW {w w' : Fin 2 → ℝ} (hw : w 0 < w 1)
    (hw' : w' 0 < w' 1) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hη : erowlEta w δ = erowlEta w' δ') (hwT : erowlTildeW w δ = erowlTildeW w' δ') :
    erowlFormulaPos w δ = erowlFormulaPos w' δ' ∧
      erowlShrinkage w δ = erowlShrinkage w' δ' ∧
      erowlHalfspaceBackslashMinus w δ =
        {x | x 0 + x 1 ≤ 2 * erowlTildeW w δ 1 + erowlEta w δ} ∧
      ∀ x, erowlAlpha w δ x = 1 / 2 + (x 0 - x 1) / (2 * erowlEta w δ) := by
  obtain ⟨_, hδ_rec, hw_rec⟩ := erowl_reconstruct_from_eta_tildeW hw hδ
  obtain ⟨_, hδ'_rec, hw'_rec⟩ := erowl_reconstruct_from_eta_tildeW hw' hδ'
  have hδ_eq : δ = δ' := by rw [hδ_rec, hδ'_rec, hη, hwT]
  have hw_eq : w = w' := by rw [hw_rec, hw'_rec, hη, hwT]
  subst hδ_eq hw_eq
  have hc1 : 0 < δ + 1 := by linarith
  have hdw : w 1 - w 0 ≠ 0 := (sub_pos.mpr hw).ne'
  refine ⟨rfl, rfl, ?_, fun x ↦ ?_⟩
  · ext x
    rw [mem_erowlHalfspaceBackslashMinus_iff, Set.mem_ofPred_eq, erowlTildeW_apply, erowlEta_apply]
    have : (w 0 + w 1) / (δ + 1) + w 1 - w 0 =
        2 * (w 1 / (δ + 1)) + (w 1 - w 0) * δ / (δ + 1) := by field_simp [hc1.ne']; ring
    rw [this]
  · rw [erowlAlpha_apply, erowlEta_apply]
    field_simp [hδ.ne', hc1.ne', hdw]

end Papers.arxiv_2409_05316
